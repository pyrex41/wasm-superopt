#lang rosette/safe

(require (only-in racket/base
                  hash-ref hash-has-key? error for/list in-list)
         "wasm-ir.rkt")

(provide (struct-out outcome)
         I31-MIN
         I31-MAX
         in-i31-range?
         bv32
         bv64
         eval-wasm-func
         eval-wasm-body
         eval-wasm-func-1step
         outcome-equal?
         i32-clz-bv
         i32-ctz-bv
         i32-popcnt-bv
         i64-clz-bv
         i64-ctz-bv
         i64-popcnt-bv)

;; ============================================================================
;; Exact WebAssembly 3.0 Bitvector Operational Semantics in Rosette
;; ============================================================================

;; Outcome of evaluating a Wasm function:
;;   kind ∈ '(ok overflow shen-err trap fuel)
;;   val  : (bitvector 32) | (bitvector 64) | '$g_true | '$g_false | '$g_nil | #f
(struct outcome (kind val) #:transparent)

(define (bv32 n) (bv n 32))
(define (bv64 n) (bv n 64))

(define I31-MIN (bv -1073741824 32))
(define I31-MAX (bv 1073741823 32))
(define INT32-MIN (bv -2147483648 32))
(define INT64-MIN (bv -9223372036854775808 64))

(define (in-i31-range? x)
  (and (bvsge x I31-MIN) (bvsle x I31-MAX)))

(define (outcome-equal? a b)
  (and (eq? (outcome-kind a) (outcome-kind b))
       (if (eq? (outcome-kind a) 'ok)
           (equal? (outcome-val a) (outcome-val b))
           #t)))

;; Pure bitvector unary bit-count ops (exact Wasm semantics, branch-minimal for Z3)
(define (i32-clz-bv x)
  (let loop ([i 31] [acc (bv32 0)] [seen #f])
    (if (< i 0)
        acc
        (let* ([bit (bit i x)]
               [is1 (bveq bit (bv 1 1))]
               [next-seen (or seen is1)]
               [next-acc (if next-seen acc (bvadd acc (bv32 1)))])
          (loop (- i 1) next-acc next-seen)))))

(define (i32-ctz-bv x)
  (let loop ([i 0] [acc (bv32 0)] [seen #f])
    (if (= i 32)
        acc
        (let* ([bit (bit i x)]
               [is1 (bveq bit (bv 1 1))]
               [next-seen (or seen is1)]
               [next-acc (if next-seen acc (bvadd acc (bv32 1)))])
          (loop (+ i 1) next-acc next-seen)))))

(define (i32-popcnt-bv x)
  (let loop ([i 0] [acc (bv32 0)])
    (if (= i 32)
        acc
        (loop (+ i 1) (bvadd acc (zero-extend (bit i x) (bitvector 32)))))))

(define (i64-clz-bv x)
  (let loop ([i 63] [acc (bv64 0)] [seen #f])
    (if (< i 0)
        acc
        (let* ([bit (bit i x)]
               [is1 (bveq bit (bv 1 1))]
               [next-seen (or seen is1)]
               [next-acc (if next-seen acc (bvadd acc (bv64 1)))])
          (loop (- i 1) next-acc next-seen)))))

(define (i64-ctz-bv x)
  (let loop ([i 0] [acc (bv64 0)] [seen #f])
    (if (= i 64)
        acc
        (let* ([bit (bit i x)]
               [is1 (bveq bit (bv 1 1))]
               [next-seen (or seen is1)]
               [next-acc (if next-seen acc (bvadd acc (bv64 1)))])
          (loop (+ i 1) next-acc next-seen)))))

(define (i64-popcnt-bv x)
  (let loop ([i 0] [acc (bv64 0)])
    (if (= i 64)
        acc
        (loop (+ i 1) (bvadd acc (zero-extend (bit i x) (bitvector 64)))))))

(define (bool->i32 b) (if b (bv32 1) (bv32 0)))
(define (i32->bool x) (not (bveq x (bv32 0))))

;; Evaluation control signals:
;;   (ctl-ok stack locals fuel)
;;   (ctl-br depth val-or-#f locals fuel)
;;   (ctl-ret val locals fuel)
;;   (ctl-exn kind fuel)  ; kind ∈ '(overflow shen-err trap fuel)
(struct ctl-ok (stack locals fuel) #:transparent)
(struct ctl-br (depth val locals fuel) #:transparent)
(struct ctl-ret (val locals fuel) #:transparent)
(struct ctl-exn (kind fuel) #:transparent)

(define (list-set-idx lst idx v)
  (if (= idx 0)
      (cons v (cdr lst))
      (cons (car lst) (list-set-idx (cdr lst) (- idx 1) v))))

(define (list-get-idx lst idx)
  (if (= idx 0)
      (car lst)
      (list-get-idx (cdr lst) (- idx 1))))

(define (default-local-val ty)
  (cond
    [(eq? ty 'i32) (bv32 0)]
    [(eq? ty 'i64) (bv64 0)]
    [else '$g_nil]))

(define (eval-unop op a)
  (cond
    [(eq? op 'i32.eqz) (bool->i32 (bveq a (bv32 0)))]
    [(eq? op 'i32.clz) (i32-clz-bv a)]
    [(eq? op 'i32.ctz) (i32-ctz-bv a)]
    [(eq? op 'i32.popcnt) (i32-popcnt-bv a)]
    [(eq? op 'i64.eqz) (bool->i32 (bveq a (bv64 0)))]
    [(eq? op 'i64.clz) (i64-clz-bv a)]
    [(eq? op 'i64.ctz) (i64-ctz-bv a)]
    [(eq? op 'i64.popcnt) (i64-popcnt-bv a)]
    [(eq? op 'i32.wrap_i64) (extract 31 0 a)]
    [(eq? op 'i64.extend_i32_s) (sign-extend a (bitvector 64))]
    [(eq? op 'i64.extend_i32_u) (zero-extend a (bitvector 64))]
    [else (error 'wasm-semantics "unknown unary op: ~a" op)]))

;; Returns (cons 'ok val) or (cons 'trap #f)
(define (eval-binop op a b)
  (cond
    ;; i32 comparisons
    [(eq? op 'i32.eq)   (cons 'ok (bool->i32 (bveq a b)))]
    [(eq? op 'i32.ne)   (cons 'ok (bool->i32 (not (bveq a b))))]
    [(eq? op 'i32.lt_s) (cons 'ok (bool->i32 (bvslt a b)))]
    [(eq? op 'i32.lt_u) (cons 'ok (bool->i32 (bvult a b)))]
    [(eq? op 'i32.gt_s) (cons 'ok (bool->i32 (bvsgt a b)))]
    [(eq? op 'i32.gt_u) (cons 'ok (bool->i32 (bvugt a b)))]
    [(eq? op 'i32.le_s) (cons 'ok (bool->i32 (bvsle a b)))]
    [(eq? op 'i32.le_u) (cons 'ok (bool->i32 (bvule a b)))]
    [(eq? op 'i32.ge_s) (cons 'ok (bool->i32 (bvsge a b)))]
    [(eq? op 'i32.ge_u) (cons 'ok (bool->i32 (bvuge a b)))]
    ;; i64 comparisons
    [(eq? op 'i64.eq)   (cons 'ok (bool->i32 (bveq a b)))]
    [(eq? op 'i64.ne)   (cons 'ok (bool->i32 (not (bveq a b))))]
    [(eq? op 'i64.lt_s) (cons 'ok (bool->i32 (bvslt a b)))]
    [(eq? op 'i64.lt_u) (cons 'ok (bool->i32 (bvult a b)))]
    [(eq? op 'i64.gt_s) (cons 'ok (bool->i32 (bvsgt a b)))]
    [(eq? op 'i64.gt_u) (cons 'ok (bool->i32 (bvugt a b)))]
    [(eq? op 'i64.le_s) (cons 'ok (bool->i32 (bvsle a b)))]
    [(eq? op 'i64.le_u) (cons 'ok (bool->i32 (bvule a b)))]
    [(eq? op 'i64.ge_s) (cons 'ok (bool->i32 (bvsge a b)))]
    [(eq? op 'i64.ge_u) (cons 'ok (bool->i32 (bvuge a b)))]
    ;; i32 arithmetic & bitops
    [(eq? op 'i32.add) (cons 'ok (bvadd a b))]
    [(eq? op 'i32.sub) (cons 'ok (bvsub a b))]
    [(eq? op 'i32.mul) (cons 'ok (bvmul a b))]
    [(eq? op 'i32.div_s)
     (if (or (bveq b (bv32 0)) (and (bveq a INT32-MIN) (bveq b (bv32 -1))))
         (cons 'trap #f)
         (cons 'ok (bvsdiv a b)))]
    [(eq? op 'i32.div_u)
     (if (bveq b (bv32 0))
         (cons 'trap #f)
         (cons 'ok (bvudiv a b)))]
    [(eq? op 'i32.rem_s)
     ;; Crucial Wasm rule: INT32_MIN rem_s -1 === 0 (does NOT trap!)
     (if (bveq b (bv32 0))
         (cons 'trap #f)
         (if (and (bveq a INT32-MIN) (bveq b (bv32 -1)))
             (cons 'ok (bv32 0))
             (cons 'ok (bvsrem a b))))]
    [(eq? op 'i32.rem_u)
     (if (bveq b (bv32 0))
         (cons 'trap #f)
         (cons 'ok (bvurem a b)))]
    [(eq? op 'i32.and) (cons 'ok (bvand a b))]
    [(eq? op 'i32.or)  (cons 'ok (bvor a b))]
    [(eq? op 'i32.xor) (cons 'ok (bvxor a b))]
    [(eq? op 'i32.shl)   (cons 'ok (bvshl a (bvand b (bv32 31))))]
    [(eq? op 'i32.shr_s) (cons 'ok (bvashr a (bvand b (bv32 31))))]
    [(eq? op 'i32.shr_u) (cons 'ok (bvlshr a (bvand b (bv32 31))))]
    [(eq? op 'i32.rotl)  (cons 'ok (bvrol a (bvand b (bv32 31))))]
    [(eq? op 'i32.rotr)  (cons 'ok (bvror a (bvand b (bv32 31))))]
    ;; i64 arithmetic & bitops
    [(eq? op 'i64.add) (cons 'ok (bvadd a b))]
    [(eq? op 'i64.sub) (cons 'ok (bvsub a b))]
    [(eq? op 'i64.mul) (cons 'ok (bvmul a b))]
    [(eq? op 'i64.div_s)
     (if (or (bveq b (bv64 0)) (and (bveq a INT64-MIN) (bveq b (bv64 -1))))
         (cons 'trap #f)
         (cons 'ok (bvsdiv a b)))]
    [(eq? op 'i64.div_u)
     (if (bveq b (bv64 0))
         (cons 'trap #f)
         (cons 'ok (bvudiv a b)))]
    [(eq? op 'i64.rem_s)
     (if (bveq b (bv64 0))
         (cons 'trap #f)
         (if (and (bveq a INT64-MIN) (bveq b (bv64 -1)))
             (cons 'ok (bv64 0))
             (cons 'ok (bvsrem a b))))]
    [(eq? op 'i64.rem_u)
     (if (bveq b (bv64 0))
         (cons 'trap #f)
         (cons 'ok (bvurem a b)))]
    [(eq? op 'i64.and) (cons 'ok (bvand a b))]
    [(eq? op 'i64.or)  (cons 'ok (bvor a b))]
    [(eq? op 'i64.xor) (cons 'ok (bvxor a b))]
    [(eq? op 'i64.shl)   (cons 'ok (bvshl a (bvand b (bv64 63))))]
    [(eq? op 'i64.shr_s) (cons 'ok (bvashr a (bvand b (bv64 63))))]
    [(eq? op 'i64.shr_u) (cons 'ok (bvlshr a (bvand b (bv64 63))))]
    [(eq? op 'i64.rotl)  (cons 'ok (bvrol a (bvand b (bv64 63))))]
    [(eq? op 'i64.rotr)  (cons 'ok (bvror a (bvand b (bv64 63))))]
    [else (error 'wasm-semantics "unknown binary op: ~a" op)]))

(define (pop-n stack n)
  (let loop ([s stack] [k n] [acc '()])
    (if (= k 0)
        (cons acc s)
        (loop (cdr s) (- k 1) (cons (car s) acc)))))

;; Evaluate a sequence of structured instructions with concrete loop/call fuel bound
(define (eval-seq instrs stack locals fuel env-fns label-arities)
  (cond
    [(null? instrs) (ctl-ok stack locals fuel)]
    [else
     (define res (eval-instr (car instrs) stack locals fuel env-fns label-arities))
     (cond
       [(ctl-ok? res)
        (eval-seq (cdr instrs) (ctl-ok-stack res) (ctl-ok-locals res) (ctl-ok-fuel res) env-fns label-arities)]
       [else res])]))

(define (eval-instr ins stack locals fuel env-fns label-arities)
  (cond
    [(ins-const? ins)
     (define v (if (eq? (ins-const-type ins) 'i64)
                   (bv64 (ins-const-val ins))
                   (bv32 (ins-const-val ins))))
     (ctl-ok (cons v stack) locals fuel)]

    [(ins-local? ins)
     (define op (ins-local-op ins))
     (define idx (ins-local-idx ins))
     (cond
       [(eq? op 'get)
        (ctl-ok (cons (list-get-idx locals idx) stack) locals fuel)]
       [(eq? op 'set)
        (ctl-ok (cdr stack) (list-set-idx locals idx (car stack)) fuel)]
       [else ; tee
        (ctl-ok stack (list-set-idx locals idx (car stack)) fuel)])]

    [(ins-global-get? ins)
     (ctl-ok (cons (ins-global-get-name ins) stack) locals fuel)]

    [(ins-unop? ins)
     (ctl-ok (cons (eval-unop (ins-unop-op ins) (car stack)) (cdr stack)) locals fuel)]

    [(ins-binop? ins)
     (define b (car stack))
     (define a (car (cdr stack)))
     (define r (eval-binop (ins-binop-op ins) a b))
     (if (eq? (car r) 'trap)
         (ctl-exn 'trap fuel)
         (ctl-ok (cons (cdr r) (cdr (cdr stack))) locals fuel))]

    [(ins-simple? ins)
     (define op (ins-simple-op ins))
     (cond
       [(eq? op 'nop) (ctl-ok stack locals fuel)]
       [(eq? op 'unreachable) (ctl-exn 'trap fuel)]
       [(eq? op 'drop) (ctl-ok (cdr stack) locals fuel)]
       [(eq? op 'select)
        (define c (car stack))
        (define v2 (car (cdr stack)))
        (define v1 (car (cdr (cdr stack))))
        (ctl-ok (cons (if (i32->bool c) v1 v2) (cdr (cdr (cdr stack)))) locals fuel)]
       [(eq? op 'return)
        (ctl-ret (if (pair? stack) (car stack) #f) locals fuel)]
       [else (error 'wasm-semantics "unknown simple op: ~a" op)])]

    [(ins-throw? ins)
     (define tag (ins-throw-tag ins))
     (cond
       [(eq? tag '$i31_overflow) (ctl-exn 'overflow fuel)]
       [(eq? tag '$shen_err) (ctl-exn 'shen-err fuel)]
       [else (ctl-exn 'trap fuel)])]

    [(ins-br? ins)
     (define depth (ins-br-depth ins))
     (define do-branch?
       (if (eq? (ins-br-op ins) 'br) #t (i32->bool (car stack))))
     (define rem-stack
       (if (eq? (ins-br-op ins) 'br) stack (cdr stack)))
     (if do-branch?
         (let ([arity (if (< depth (length label-arities))
                          (list-get-idx label-arities depth)
                          1)])
           (ctl-br depth (if (= arity 1) (car rem-stack) #f) locals fuel))
         (ctl-ok rem-stack locals fuel))]

    [(ins-block? ins)
     (define rty (ins-block-result-type ins))
     (define arity (if (eq? rty 'void) 0 1))
     (define res (eval-seq (ins-block-body ins) stack locals fuel env-fns (cons arity label-arities)))
     (cond
       [(ctl-ok? res) res]
       [(ctl-br? res)
        (if (= (ctl-br-depth res) 0)
            (ctl-ok (if (= arity 1) (cons (ctl-br-val res) stack) stack)
                    (ctl-br-locals res)
                    (ctl-br-fuel res))
            (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) (ctl-br-fuel res)))]
       [else res])]

    [(ins-loop? ins)
     (define body (ins-loop-body ins))
     ;; Loops branch back to entry with arity 0 (no loop params in flat subset)
     (define next-arities (cons 0 label-arities))
     (let loop-iter ([cur-locals locals] [cur-fuel fuel])
       (if (<= cur-fuel 0)
           (ctl-exn 'fuel 0)
           (let ([res (eval-seq body stack cur-locals (- cur-fuel 1) env-fns next-arities)])
             (cond
               [(ctl-ok? res) res]
               [(ctl-br? res)
                (if (= (ctl-br-depth res) 0)
                    (loop-iter (ctl-br-locals res) (ctl-br-fuel res))
                    (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) (ctl-br-fuel res)))]
               [else res]))))]

    [(ins-if? ins)
     (define cond-val (car stack))
     (define rem-stack (cdr stack))
     (define rty (ins-if-result-type ins))
     (define arity (if (eq? rty 'void) 0 1))
     (define next-arities (cons arity label-arities))
     (define res
       (if (i32->bool cond-val)
           (eval-seq (ins-if-then-body ins) rem-stack locals fuel env-fns next-arities)
           (eval-seq (ins-if-else-body ins) rem-stack locals fuel env-fns next-arities)))
     (cond
       [(ctl-ok? res) res]
       [(ctl-br? res)
        (if (= (ctl-br-depth res) 0)
            (ctl-ok (if (= arity 1) (cons (ctl-br-val res) rem-stack) rem-stack)
                    (ctl-br-locals res)
                    (ctl-br-fuel res))
            (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) (ctl-br-fuel res)))]
       [else res])]

    [(ins-try-table? ins)
     (define rty (ins-try-table-result-type ins))
     (define arity (if (eq? rty 'void) 0 1))
     (define res (eval-seq (ins-try-table-body ins) stack locals fuel env-fns (cons arity label-arities)))
     (cond
       [(ctl-ok? res) res]
       [(ctl-br? res)
        (if (= (ctl-br-depth res) 0)
            (ctl-ok (if (= arity 1) (cons (ctl-br-val res) stack) stack)
                    (ctl-br-locals res)
                    (ctl-br-fuel res))
            (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) (ctl-br-fuel res)))]
       [(and (ctl-exn? res) (eq? (ctl-exn-kind res) 'shen-err))
        ;; Match catch $shen_err clause if present
        (let find-catch ([cs (ins-try-table-catches ins)])
          (cond
            [(null? cs) res]
            [(or (eq? (caar cs) '$shen_err) (eq? (caar cs) 'catch_all))
             (define d (cdar cs))
             ;; Catch transfers to enclosing block depth d (inside try_table body depth d refers to outer depth d)
             (ctl-br d '$g_nil locals (ctl-exn-fuel res))]
            [else (find-catch (cdr cs))]))]
       [else res])]

    [(ins-call? ins)
     (define target (ins-call-target ins))
     (define callee (hash-ref env-fns target #f))
     (unless callee
       (error 'wasm-semantics "unknown callee function: ~a" target))
     (define n-params (length (wasm-func-params callee)))
     (define popped (pop-n stack n-params))
     (define call-args (car popped))
     (define rem-stack (cdr popped))
     (if (<= fuel 0)
         (ctl-exn 'fuel 0)
         (let ([out (eval-wasm-func callee env-fns call-args (- fuel 1))])
           (cond
             [(eq? (outcome-kind out) 'ok)
              (if (ins-call-tail? ins)
                  (ctl-ret (outcome-val out) locals (- fuel 1))
                  (ctl-ok (cons (outcome-val out) rem-stack) locals (- fuel 1)))]
             [else
              (ctl-exn (outcome-kind out) (- fuel 1))])))]

    [else (error 'wasm-semantics "unknown instruction node: ~a" ins)]))

(define (eval-wasm-body body init-locals result-type env-fns fuel)
  (define arity (if (eq? result-type 'void) 0 1))
  (define res (eval-seq body '() init-locals fuel env-fns (list arity)))
  (cond
    [(ctl-ok? res)
     (outcome 'ok (if (pair? (ctl-ok-stack res)) (car (ctl-ok-stack res)) #f))]
    [(ctl-ret? res)
     (outcome 'ok (ctl-ret-val res))]
    [(ctl-br? res)
     (if (= (ctl-br-depth res) 0)
         (outcome 'ok (ctl-br-val res))
         (outcome 'trap #f))]
    [(ctl-exn? res)
     (outcome (ctl-exn-kind res) #f)]
    [else (outcome 'trap #f)]))

(define (eval-wasm-func fn env-fns args [fuel 64])
  (define init-extra
    (for/list ([l (in-list (wasm-func-locals fn))])
      (default-local-val (cdr l))))
  (define init-locals (append args init-extra))
  (eval-wasm-body (wasm-func-body fn) init-locals (wasm-func-result-type fn) env-fns fuel))

;; ============================================================================
;; Sound 1-Step Symbolic Unfolder (for Proving `orig` Satisfies Recurrences)
;; ============================================================================
;; Symbolically executes EXACTLY ONE step of `fn` over arbitrary symbolic inputs:
;;   - Returns (outcome 'ok val) / (outcome 'overflow #f) / (outcome 'trap #f)
;;     when the step finishes without recursing or looping.
;;   - Returns (outcome 'step-call (cons target call-args)) on a tail `return_call`
;;     (or `call` in tail position).
;;   - Returns (outcome 'step-loop next-param-args) on a back-edge `(br 0)` of a
;;     single top-level loop in tail position.
;;   - Returns (outcome 'unsupported #f) on any non-tail call, nested loop, or
;;     loop followed by extra instructions, ensuring soundness (never falsely
;;     certifies an arbitrary complex control-flow graph).

(struct ctl-step-call (target args) #:transparent)
(struct ctl-step-loop (next-args) #:transparent)

(define (take-first-n lst n)
  (if (= n 0)
      '()
      (cons (car lst) (take-first-n (cdr lst) (- n 1)))))

(define (eval-seq-1step instrs stack locals env-fns label-arities n-params tail-pos? in-loop?)
  (cond
    [(null? instrs) (ctl-ok stack locals 1)]
    [else
     (define last? (null? (cdr instrs)))
     (define ins-tail? (and tail-pos? last?))
     (define res (eval-instr-1step (car instrs) stack locals env-fns label-arities n-params ins-tail? in-loop?))
     (cond
       [(ctl-ok? res)
        (eval-seq-1step (cdr instrs) (ctl-ok-stack res) (ctl-ok-locals res) env-fns label-arities n-params tail-pos? in-loop?)]
       [else res])]))

(define (eval-instr-1step ins stack locals env-fns label-arities n-params tail-pos? in-loop?)
  (cond
    [(ins-const? ins)
     (define v (if (eq? (ins-const-type ins) 'i64)
                   (bv64 (ins-const-val ins))
                   (bv32 (ins-const-val ins))))
     (ctl-ok (cons v stack) locals 1)]

    [(ins-local? ins)
     (define op (ins-local-op ins))
     (define idx (ins-local-idx ins))
     (cond
       [(eq? op 'get) (ctl-ok (cons (list-get-idx locals idx) stack) locals 1)]
       [(eq? op 'set) (ctl-ok (cdr stack) (list-set-idx locals idx (car stack)) 1)]
       [else          (ctl-ok stack (list-set-idx locals idx (car stack)) 1)])]

    [(ins-global-get? ins)
     (ctl-ok (cons (ins-global-get-name ins) stack) locals 1)]

    [(ins-unop? ins)
     (ctl-ok (cons (eval-unop (ins-unop-op ins) (car stack)) (cdr stack)) locals 1)]

    [(ins-binop? ins)
     (define b (car stack))
     (define a (car (cdr stack)))
     (define r (eval-binop (ins-binop-op ins) a b))
     (if (eq? (car r) 'trap)
         (ctl-exn 'trap 1)
         (ctl-ok (cons (cdr r) (cdr (cdr stack))) locals 1))]

    [(ins-simple? ins)
     (define op (ins-simple-op ins))
     (cond
       [(eq? op 'nop) (ctl-ok stack locals 1)]
       [(eq? op 'unreachable) (ctl-exn 'trap 1)]
       [(eq? op 'drop) (ctl-ok (cdr stack) locals 1)]
       [(eq? op 'select)
        (define c (car stack))
        (define v2 (car (cdr stack)))
        (define v1 (car (cdr (cdr stack))))
        (ctl-ok (cons (if (i32->bool c) v1 v2) (cdr (cdr (cdr stack)))) locals 1)]
       [(eq? op 'return)
        (ctl-ret (if (pair? stack) (car stack) #f) locals 1)]
       [else (ctl-exn 'unsupported 1)])]

    [(ins-throw? ins)
     (define tag (ins-throw-tag ins))
     (cond
       [(eq? tag '$i31_overflow) (ctl-exn 'overflow 1)]
       [(eq? tag '$shen_err) (ctl-exn 'shen-err 1)]
       [else (ctl-exn 'trap 1)])]

    [(ins-br? ins)
     (define depth (ins-br-depth ins))
     (define do-branch? (if (eq? (ins-br-op ins) 'br) #t (i32->bool (car stack))))
     (define rem-stack (if (eq? (ins-br-op ins) 'br) stack (cdr stack)))
     (if do-branch?
         (let ([arity (if (< depth (length label-arities))
                          (list-get-idx label-arities depth)
                          1)])
           (ctl-br depth (if (= arity 1) (car rem-stack) #f) locals 1))
         (ctl-ok rem-stack locals 1))]

    [(ins-block? ins)
     (define rty (ins-block-result-type ins))
     (define arity (if (eq? rty 'void) 0 1))
     (define res (eval-seq-1step (ins-block-body ins) stack locals env-fns (cons arity label-arities) n-params tail-pos? in-loop?))
     (cond
       [(ctl-ok? res) res]
       [(ctl-br? res)
        (if (= (ctl-br-depth res) 0)
            (ctl-ok (if (= arity 1) (cons (ctl-br-val res) stack) stack)
                    (ctl-br-locals res)
                    1)
            (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) 1))]
       [else res])]

    [(ins-loop? ins)
     ;; Only unfold a single top-level loop in tail position (no nested loops or trailing work)
     (if (or in-loop? (not tail-pos?))
         (ctl-exn 'unsupported 1)
         (let ([res (eval-seq-1step (ins-loop-body ins) stack locals env-fns (cons 0 label-arities) n-params #t #t)])
           (cond
             [(ctl-ok? res) res]
             [(ctl-br? res)
              (if (= (ctl-br-depth res) 0)
                  (ctl-step-loop (take-first-n (ctl-br-locals res) n-params))
                  (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) 1))]
             [else res])))]

    [(ins-if? ins)
     (define cond-val (car stack))
     (define rem-stack (cdr stack))
     (define rty (ins-if-result-type ins))
     (define arity (if (eq? rty 'void) 0 1))
     (define next-arities (cons arity label-arities))
     (define res
       (if (i32->bool cond-val)
           (eval-seq-1step (ins-if-then-body ins) rem-stack locals env-fns next-arities n-params tail-pos? in-loop?)
           (eval-seq-1step (ins-if-else-body ins) rem-stack locals env-fns next-arities n-params tail-pos? in-loop?)))
     (cond
       [(ctl-ok? res) res]
       [(ctl-br? res)
        (if (= (ctl-br-depth res) 0)
            (ctl-ok (if (= arity 1) (cons (ctl-br-val res) rem-stack) rem-stack)
                    (ctl-br-locals res)
                    1)
            (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) 1))]
       [else res])]

    [(ins-try-table? ins)
     (define rty (ins-try-table-result-type ins))
     (define arity (if (eq? rty 'void) 0 1))
     (define res (eval-seq-1step (ins-try-table-body ins) stack locals env-fns (cons arity label-arities) n-params tail-pos? in-loop?))
     (cond
       [(ctl-ok? res) res]
       [(ctl-br? res)
        (if (= (ctl-br-depth res) 0)
            (ctl-ok (if (= arity 1) (cons (ctl-br-val res) stack) stack)
                    (ctl-br-locals res)
                    1)
            (ctl-br (- (ctl-br-depth res) 1) (ctl-br-val res) (ctl-br-locals res) 1))]
       [(and (ctl-exn? res) (eq? (ctl-exn-kind res) 'shen-err))
        (let find-catch ([cs (ins-try-table-catches ins)])
          (cond
            [(null? cs) res]
            [(or (eq? (caar cs) '$shen_err) (eq? (caar cs) 'catch_all))
             (ctl-br (cdar cs) '$g_nil locals 1)]
            [else (find-catch (cdr cs))]))]
       [else res])]

    [(ins-call? ins)
     (define target (ins-call-target ins))
     (define callee (hash-ref env-fns target #f))
     (cond
       [(not callee) (ctl-exn 'unsupported 1)]
       [(or (ins-call-tail? ins) tail-pos?)
        (define n-cparams (length (wasm-func-params callee)))
        (define popped (pop-n stack n-cparams))
        (ctl-step-call target (car popped))]
       [else (ctl-exn 'unsupported 1)])]

    [else (ctl-exn 'unsupported 1)]))

(define (seq-has-loop? instrs)
  (ormap (lambda (ins)
           (cond
             [(ins-loop? ins) #t]
             [(ins-block? ins) (seq-has-loop? (ins-block-body ins))]
             [(ins-try-table? ins) (seq-has-loop? (ins-try-table-body ins))]
             [(ins-if? ins)
              (or (seq-has-loop? (ins-if-then-body ins))
                  (seq-has-loop? (ins-if-else-body ins)))]
             [else #f]))
         instrs))

(define (symbolic-local-val ty)
  (cond
    [(eq? ty 'i32) (define-symbolic* v (bitvector 32)) v]
    [(eq? ty 'i64) (define-symbolic* v (bitvector 64)) v]
    [(eq? ty 'eqref)
     (define-symbolic* b1 b2 boolean?)
     (if b1 '$g_true (if b2 '$g_false '$g_nil))]
    [else (default-local-val ty)]))

(define (eval-wasm-func-1step fn env-fns args)
  (define n-params (length (wasm-func-params fn)))
  (define has-loop? (seq-has-loop? (wasm-func-body fn)))
  (define init-extra
    (for/list ([l (in-list (wasm-func-locals fn))])
      (if has-loop?
          (symbolic-local-val (cdr l))
          (default-local-val (cdr l)))))
  (define init-locals (append args init-extra))
  (define arity (if (eq? (wasm-func-result-type fn) 'void) 0 1))
  (define res (eval-seq-1step (wasm-func-body fn) '() init-locals env-fns (list arity) n-params #t #f))
  (cond
    [(ctl-ok? res)
     (outcome 'ok (if (pair? (ctl-ok-stack res)) (car (ctl-ok-stack res)) #f))]
    [(ctl-ret? res)
     (outcome 'ok (ctl-ret-val res))]
    [(ctl-br? res)
     (if (= (ctl-br-depth res) 0)
         (outcome 'ok (ctl-br-val res))
         (outcome 'trap #f))]
    [(ctl-step-call? res)
     (outcome 'step-call (cons (ctl-step-call-target res) (ctl-step-call-args res)))]
    [(ctl-step-loop? res)
     (outcome 'step-loop (ctl-step-loop-next-args res))]
    [(ctl-exn? res)
     (outcome (ctl-exn-kind res) #f)]
    [else (outcome 'unsupported #f)]))
