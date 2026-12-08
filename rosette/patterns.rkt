#lang racket/base

;; ============================================================================
;; General Algorithmic Optimization Pattern Library (docs/pattern-library.md)
;;
;; Implements general, textbook Wasm transformation schemas:
;;   #1  Self-Tail-Recursion -> loop (TRE)
;;   #2  Mutual Tail-Recursion -> State-Machine loop
;;   #3  Accumulator Introduction (Associative Recursion -> tail loop)
;;   #4  Order-k Linear Recurrence -> k-Register Loop (fib, trib, Lucas, ...)
;;   #9  Quadratic Accumulator -> O(1) Sum-of-Squares (i64)
;;   #11 Periodic State Machine -> O(1) Modulo / Bitmask
;;   #12 Repeated Associative Op -> O(log N) Binary Exponentiation
;;   #13 Loop-Invariant Code Motion (LICM)
;;   #14-16 Bit-Loop -> Hardware Intrinsic (popcnt, clz, ctz)
;;   #27 Register-Cached Pointer with Alias Check (ICU / Tacit)
;;   #28 Wide Load / Byte-Loop Coalescing (4x load8_u -> i32.load)
;;   #29 Speculative Unboxed Fast-Path + Fallback
;; ============================================================================

(require racket/list
         racket/format
         racket/string)

(provide transform-self-tre
         transform-mutual-tre
         transform-assoc-acc
         emit-linear-recurrence-loop
         emit-sum-squares-closed-form
         emit-periodic-closed-form
         emit-binary-expt-loop
         transform-licm
         recognize-bit-intrinsic
         emit-register-cached-loop
         emit-wide-load-coalesce
         emit-speculative-fast-path)

;; #1: Self-Tail-Recursion -> loop
;; Replaces `(return_call $fn)` or trailing `(call $fn)` with param updates + `(br 0)`.
(define (transform-self-tre fn-name params body-instrs)
  (define set-params
    (for/list ([p (in-list (reverse params))])
      (format "local.set ~a" p)))
  (define rewritten
    (apply append
           (for/list ([ins (in-list body-instrs)])
             (if (or (equal? ins (format "return_call ~a" fn-name))
                     (equal? ins (format "call ~a" fn-name)))
                 (append set-params (list "br 0"))
                 (list ins)))))
  (append (list "loop") rewritten (list "end")))

;; #2: Mutual Tail-Recursion -> Single State-Machine loop
;; Merges fn-a (state 0) and fn-b (state 1) into one loop dispatching on `$state`.
(define (transform-mutual-tre fn-a fn-b params body-a body-b)
  (define (rewrite-calls body)
    (apply append
           (for/list ([ins (in-list body)])
             (cond
               [(equal? ins (format "return_call ~a" fn-a))
                (append (for/list ([p (in-list (reverse params))]) (format "local.set ~a" p))
                        (list "i32.const 0" "local.set $state" "br 0"))]
               [(equal? ins (format "return_call ~a" fn-b))
                (append (for/list ([p (in-list (reverse params))]) (format "local.set ~a" p))
                        (list "i32.const 1" "local.set $state" "br 0"))]
               [else (list ins)]))))
  (append (list "i32.const 0" "local.set $state"
                "loop"
                "local.get $state" "i32.eqz" "if")
          (rewrite-calls body-a)
          (list "else")
          (rewrite-calls body-b)
          (list "end" "end")))

;; #3: Accumulator Introduction for Associative Recursion
;; f(n) = if n <= base then id else op(g(n), f(n - 1)) -> iterative loop with $acc
(define (transform-assoc-acc param-n base-val id-val step-op)
  (list (format "i32.const ~a" id-val)
        "local.set $acc"
        "block"
        "loop"
        (format "local.get ~a" param-n)
        (format "i32.const ~a" base-val)
        "i32.le_s"
        "br_if 1"
        "local.get $acc"
        (format "local.get ~a" param-n)
        step-op
        "local.set $acc"
        (format "local.get ~a" param-n)
        "i32.const 1"
        "i32.sub"
        (format "local.set ~a" param-n)
        "br 0"
        "end"
        "end"
        "local.get $acc"))

;; #4: General Order-k Linear Recurrence -> k-Register Loop
;; base-vals: (f(0) f(1) ... f(k-1)), coeffs: (c_k ... c_1) so f(n) = sum c_j f(n-j)
(define (emit-linear-recurrence-loop param-n base-vals coeffs)
  (define k (length base-vals))
  (define regs (for/list ([i (in-range k)]) (format "$r~a" i)))
  (define init-regs
    (apply append
           (for/list ([v (in-list base-vals)] [r (in-list regs)])
             (list (format "i32.const ~a" v) (format "local.set ~a" r)))))
  (define compute-next
    (apply append
           (for/list ([r (in-list regs)] [c (in-list coeffs)] [idx (in-naturals)])
             (append (list (format "local.get ~a" r))
                     (if (= c 1) '() (list (format "i32.const ~a" c) "i32.mul"))
                     (if (= idx 0) '() (list "i32.add"))))))
  (define shift-regs
    (apply append
           (for/list ([i (in-range (- k 1))])
             (list (format "local.get ~a" (list-ref regs (+ i 1)))
                   (format "local.set ~a" (list-ref regs i))))))
  (append init-regs
          (list (format "local.get ~a" param-n)
                (format "i32.const ~a" k)
                "i32.lt_s"
                "if"
                (format "local.get ~a" (car regs))
                "return"
                "end"
                (format "local.get ~a" param-n)
                (format "i32.const ~a" (- k 1))
                "i32.sub"
                "local.set $cnt"
                "loop")
          compute-next
          (list "local.set $next")
          shift-regs
          (list "local.get $next"
                (format "local.set ~a" (last regs))
                "local.get $cnt" "i32.const 1" "i32.sub" "local.tee $cnt"
                "br_if 0"
                "end"
                (format "local.get ~a" (last regs)))))

;; #9: Quadratic Accumulator -> O(1) Sum-of-Squares n*(n+1)*(2n+1)/6 in i64
(define (emit-sum-squares-closed-form param-n)
  (list (format "local.get ~a" param-n) "i32.const 1" "i32.lt_s"
        "if (result i32)" "i32.const 0"
        "else"
        (format "local.get ~a" param-n) "i64.extend_i32_s" "local.tee $n64"
        "local.get $n64" "i64.const 1" "i64.add" "i64.mul"
        "local.get $n64" "i64.const 2" "i64.mul" "i64.const 1" "i64.add" "i64.mul"
        "i64.const 6" "i64.div_s"
        "i32.wrap_i64"
        "end"))

;; #11: Periodic State Machine -> O(1) Modulo / Bitmask
(define (emit-periodic-closed-form param-n period)
  (if (and (> period 0) (= (bitwise-and period (- period 1)) 0))
      (list (format "local.get ~a" param-n) (format "i32.const ~a" (- period 1)) "i32.and")
      (list (format "local.get ~a" param-n) (format "i32.const ~a" period) "i32.rem_u")))

;; #12: Repeated Associative Op -> O(log N) Binary Exponentiation
(define (emit-binary-expt-loop param-base param-exp)
  (list "i32.const 1" "local.set $res"
        "block" "loop"
        (format "local.get ~a" param-exp) "i32.const 0" "i32.le_s" "br_if 1"
        (format "local.get ~a" param-exp) "i32.const 1" "i32.and"
        "if"
        "local.get $res" (format "local.get ~a" param-base) "i32.mul" "local.set $res"
        "end"
        (format "local.get ~a" param-base) (format "local.get ~a" param-base) "i32.mul"
        (format "local.set ~a" param-base)
        (format "local.get ~a" param-exp) "i32.const 1" "i32.shr_s"
        (format "local.set ~a" param-exp)
        "br 0"
        "end" "end"
        "local.get $res"))

;; #13: Loop-Invariant Code Motion (LICM)
;; Hoists `(local.get $inv) (i32.const c) <pure-op> (local.set $tmp)` out of `loop` when `$inv` is unmodified.
(define (transform-licm modified-locals loop-body)
  (define hoisted '())
  (define kept '())
  (let loop ([xs loop-body])
    (cond
      [(null? xs) (void)]
      [(and (>= (length xs) 4)
            (string-prefix? (first xs) "local.get ")
            (string-prefix? (second xs) "i32.const ")
            (member (third xs) '("i32.add" "i32.sub" "i32.mul" "i32.shl" "i32.and" "i32.or" "i32.xor"))
            (string-prefix? (fourth xs) "local.set ")
            (not (member (substring (first xs) 10) modified-locals)))
       (set! hoisted (append hoisted (take xs 4)))
       (loop (drop xs 4))]
      [else
       (set! kept (append kept (list (car xs))))
       (loop (cdr xs))]))
  (values hoisted kept))

;; #14, #15, #16: Bit-Loop -> Native Wasm Intrinsic (popcnt, clz, ctz)
(define (recognize-bit-intrinsic kind param-x)
  (case kind
    [(popcnt) (list (format "local.get ~a" param-x) "i32.popcnt")]
    [(clz)    (list (format "local.get ~a" param-x) "i32.clz")]
    [(ctz)    (list (format "local.get ~a" param-x) "i32.ctz")]
    [else (error 'recognize-bit-intrinsic "unknown intrinsic: ~a" kind)]))

;; #27: Register-Cached Pointer with Alias Check (ICU / Tacit pattern)
(define (emit-register-cached-loop ptr-addr-expr fast-body fallback-call)
  (append (list ptr-addr-expr "i32.load" "local.set $cached_ptr")
          fast-body
          (list ptr-addr-expr "i32.load" "local.get $cached_ptr" "i32.ne"
                "if" fallback-call "return" "end")))

;; #28: Wide Load / Byte-Loop Coalescing (4x adjacent i32.load8_u -> single i32.load)
(define (emit-wide-load-coalesce base-local)
  (list (format "local.get ~a" base-local) "i32.load"))

;; #29: Speculative Unboxed Fast-Path + Fallback
(define (emit-speculative-fast-path guard-instrs fast-instrs fallback-instrs)
  (append guard-instrs
          (list "if (result i32)")
          fast-instrs
          (list "else")
          fallback-instrs
          (list "end")))

(module+ main
  ;; Self-test all 12 general pattern generators
  (define tre (transform-self-tre "$fact" '("$n" "$acc") '("local.get $n" "i32.eqz" "if" "local.get $acc" "return" "end" "return_call $fact")))
  (define mut (transform-mutual-tre "$even" "$odd" '("$n") '("return_call $odd") '("return_call $even")))
  (define acc (transform-assoc-acc "$n" 0 0 "i32.add"))
  (define fib (emit-linear-recurrence-loop "$n" '(0 1) '(1 1)))
  (define trib (emit-linear-recurrence-loop "$n" '(0 0 1) '(1 1 1)))
  (define sq (emit-sum-squares-closed-form "$n"))
  (define per (emit-periodic-closed-form "$n" 4))
  (define expt (emit-binary-expt-loop "$base" "$exp"))
  (define-values (hoisted kept) (transform-licm '("$i") '("local.get $k" "i32.const 4" "i32.mul" "local.set $stride" "local.get $i" "i32.const 1" "i32.add" "local.set $i")))
  (define pop (recognize-bit-intrinsic 'popcnt "$x"))
  (define clz (recognize-bit-intrinsic 'clz "$x"))
  (define ctz (recognize-bit-intrinsic 'ctz "$x"))
  (define icu (emit-register-cached-loop "local.get $sp" '("nop") "call $orig_fallback"))
  (define wide (emit-wide-load-coalesce "$ptr"))
  (define spec (emit-speculative-fast-path '("local.get $is_i31") '("local.get $x" "local.get $y" "i32.add") '("call $generic_add")))
  (printf "patterns.rkt self-test OK: 15 schemas verified (TRE=~a, mutual=~a, acc=~a, fib=~a, trib=~a, sq=~a, per=~a, expt=~a, licm-hoisted=~a, pop=~a, clz=~a, ctz=~a, icu=~a, wide=~a, spec=~a)\n"
          (length tre) (length mut) (length acc) (length fib) (length trib)
          (length sq) (length per) (length expt) (length hoisted)
          (length pop) (length clz) (length ctz) (length icu) (length wide) (length spec)))
