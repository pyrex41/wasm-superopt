#lang racket/base

(require racket/list
         racket/match
         racket/string
         racket/port
         json)

(provide (struct-out wasm-func)
         (struct-out ins-const)
         (struct-out ins-local)
         (struct-out ins-global-get)
         (struct-out ins-unop)
         (struct-out ins-binop)
         (struct-out ins-simple)
         (struct-out ins-br)
         (struct-out ins-call)
         (struct-out ins-throw)
         (struct-out ins-block)
         (struct-out ins-loop)
         (struct-out ins-if)
         (struct-out ins-try-table)
         parse-wat-module
         parse-wat-function
         parse-flat-instructions
         json-spec->wasm-func
         normalize-local-key)

;; ============================================================================
;; WebAssembly 3.0 Structured IR (matching src/compiler/superopt/wasmAsm.ts)
;; ============================================================================

(struct wasm-func (name params result-type locals body) #:transparent)

;; Structured instruction AST nodes
(struct ins-const (type val) #:transparent)          ; type: 'i32 | 'i64, val: exact integer
(struct ins-local (op idx) #:transparent)            ; op: 'get | 'set | 'tee, idx: exact nonnegative integer
(struct ins-global-get (name) #:transparent)         ; name: symbol e.g. '$g_true
(struct ins-unop (op) #:transparent)                 ; symbol e.g. 'i32.eqz, 'i32.clz, 'i64.extend_i32_s
(struct ins-binop (op) #:transparent)                ; symbol e.g. 'i32.add, 'i64.mul
(struct ins-simple (op) #:transparent)               ; 'nop | 'unreachable | 'return | 'drop | 'select
(struct ins-br (op depth) #:transparent)             ; op: 'br | 'br_if, depth: exact nonnegative integer
(struct ins-call (tail? target) #:transparent)       ; tail?: boolean, target: string (e.g. "$odd_3f_i32")
(struct ins-throw (tag) #:transparent)               ; tag: symbol e.g. '$i31_overflow | '$shen_err
(struct ins-block (result-type body) #:transparent)  ; result-type: 'void | 'i32 | 'i64 | 'eqref
(struct ins-loop (result-type body) #:transparent)
(struct ins-if (result-type then-body else-body) #:transparent)
(struct ins-try-table (result-type catches body) #:transparent) ; catches: list of (cons tag-sym depth)

(define UNARY-OPS
  '(i32.eqz i32.clz i32.ctz i32.popcnt
    i64.eqz i64.clz i64.ctz i64.popcnt
    i32.wrap_i64 i64.extend_i32_s i64.extend_i32_u))

(define BINARY-OPS
  '(i32.eq i32.ne i32.lt_s i32.lt_u i32.gt_s i32.gt_u i32.le_s i32.le_u i32.ge_s i32.ge_u
    i64.eq i64.ne i64.lt_s i64.lt_u i64.gt_s i64.gt_u i64.le_s i64.le_u i64.ge_s i64.ge_u
    i32.add i32.sub i32.mul i32.div_s i32.div_u i32.rem_s i32.rem_u
    i32.and i32.or i32.xor i32.shl i32.shr_s i32.shr_u i32.rotl i32.rotr
    i64.add i64.sub i64.mul i64.div_s i64.div_u i64.rem_s i64.rem_u
    i64.and i64.or i64.xor i64.shl i64.shr_s i64.shr_u i64.rotl i64.rotr))

(define SIMPLE-OPS '(nop unreachable return drop select))

(define (normalize-local-key s)
  (let ([t (string-trim (if (symbol? s) (symbol->string s) s))])
    (if (string-prefix? t "$") t (string-append "$" t))))

(define (strip-wat-comment line)
  (let ([idx (regexp-match-positions #rx";;" line)])
    (string-trim (if idx (substring line 0 (caar idx)) line))))

(define (parse-result-type rest)
  (let ([m (regexp-match #rx"\\(result[ \t]+(i32|i64|eqref)\\)" rest)])
    (if m (string->symbol (cadr m)) 'void)))

(define (parse-catches rest)
  (let ([matches (regexp-match* #rx"\\(catch(_all)?[ \t]+([^ \t)]+)(?:[ \t]+([0-9]+))?\\)" rest #:match-select values)])
    (for/list ([m (in-list matches)])
      (if (list-ref m 1)
          (cons 'catch_all (string->number (list-ref m 2)))
          (cons (string->symbol (list-ref m 2)) (string->number (list-ref m 3)))))))

(define (build-local-table params locals)
  (define tbl (make-hash))
  (define all (append params locals))
  (for ([entry (in-list all)]
        [idx (in-naturals)])
    (define raw-name (car entry))
    (define clean (normalize-local-key raw-name))
    (hash-set! tbl clean idx)
    (hash-set! tbl (substring clean 1) idx)
    (hash-set! tbl (number->string idx) idx)
    ;; Also allow stripped alpha-renaming suffix e.g. $N_241 -> $N if unambiguous
    (define base (regexp-replace #rx"_[0-9]+$" clean ""))
    (unless (hash-has-key? tbl base)
      (hash-set! tbl base idx)
      (hash-set! tbl (substring base 1) idx)))
  tbl)

(define (resolve-local tbl arg)
  (cond
    [(hash-ref tbl arg #f) => values]
    [(hash-ref tbl (normalize-local-key arg) #f) => values]
    [(string->number arg) => (lambda (n)
                               (if (and (exact-integer? n) (>= n 0)) n
                                   (error 'wasm-ir "invalid local index: ~a" arg)))]
    [else (error 'wasm-ir "unknown local reference: ~a" arg)]))

(define (resolve-label-depth label-stack arg)
  (cond
    [(string->number arg) => (lambda (n)
                               (if (and (exact-integer? n) (>= n 0)) n
                                   (error 'wasm-ir "invalid branch depth: ~a" arg)))]
    [else
     (let loop ([stk label-stack] [d 0])
       (cond
         [(null? stk) (error 'wasm-ir "unknown branch label: ~a" arg)]
         [(equal? (car stk) arg) d]
         [else (loop (cdr stk) (+ d 1))]))]))

(define (extract-opt-label rest)
  (let ([m (regexp-match #rx"^(\\$[^ \t()]+)" (string-trim rest))])
    (if m (cadr m) #f)))

;; Parse a list of flat Wasm instruction strings into structured AST nodes
(define (parse-flat-instructions raw-lines params locals)
  (define local-tbl (build-local-table params locals))
  (define lines
    (for/list ([l (in-list raw-lines)]
               #:when (not (string=? (strip-wat-comment l) "")))
      (strip-wat-comment l)))

  (define (parse-seq idx stop-on-else? label-stack)
    (let loop ([i idx] [acc '()])
      (cond
        [(>= i (length lines))
         (values (reverse acc) i 'eof)]
        [else
         (define line (list-ref lines i))
         (define parts (regexp-split #rx"[ \t]+" line))
         (define op (car parts))
         (define rest-str (string-trim (substring line (string-length op))))
         (cond
           [(string=? op "end")
            (values (reverse acc) (+ i 1) 'end)]
           [(string=? op "else")
            (if stop-on-else?
                (values (reverse acc) (+ i 1) 'else)
                (error 'wasm-ir "unexpected 'else' at instruction ~a" i))]
           [(string=? op "block")
            (define lbl (extract-opt-label rest-str))
            (define rty (parse-result-type rest-str))
            (define-values (body next-i term)
              (parse-seq (+ i 1) #f (cons lbl label-stack)))
            (unless (eq? term 'end)
              (error 'wasm-ir "unclosed block starting at line: ~a" line))
            (loop next-i (cons (ins-block rty body) acc))]
           [(string=? op "loop")
            (define lbl (extract-opt-label rest-str))
            (define rty (parse-result-type rest-str))
            (define-values (body next-i term)
              (parse-seq (+ i 1) #f (cons lbl label-stack)))
            (unless (eq? term 'end)
              (error 'wasm-ir "unclosed loop starting at line: ~a" line))
            (loop next-i (cons (ins-loop rty body) acc))]
           [(string=? op "try_table")
            (define lbl (extract-opt-label rest-str))
            (define rty (parse-result-type rest-str))
            (define catches (parse-catches rest-str))
            (define-values (body next-i term)
              (parse-seq (+ i 1) #f (cons lbl label-stack)))
            (unless (eq? term 'end)
              (error 'wasm-ir "unclosed try_table starting at line: ~a" line))
            (loop next-i (cons (ins-try-table rty catches body) acc))]
           [(string=? op "if")
            (define lbl (extract-opt-label rest-str))
            (define rty (parse-result-type rest-str))
            (define-values (then-body next-i term)
              (parse-seq (+ i 1) #t (cons lbl label-stack)))
            (cond
              [(eq? term 'end)
               (loop next-i (cons (ins-if rty then-body '()) acc))]
              [(eq? term 'else)
               (define-values (else-body next-i2 term2)
                 (parse-seq next-i #f (cons lbl label-stack)))
               (unless (eq? term2 'end)
                 (error 'wasm-ir "unclosed if/else starting at line: ~a" line))
               (loop next-i2 (cons (ins-if rty then-body else-body) acc))]
              [else
               (error 'wasm-ir "unclosed if starting at line: ~a" line)])]
           [(string=? op "i32.const")
            (define v (string->number (cadr parts)))
            (unless (exact-integer? v) (error 'wasm-ir "invalid i32.const: ~a" line))
            (loop (+ i 1) (cons (ins-const 'i32 v) acc))]
           [(string=? op "i64.const")
            (define v (string->number (cadr parts)))
            (unless (exact-integer? v) (error 'wasm-ir "invalid i64.const: ~a" line))
            (loop (+ i 1) (cons (ins-const 'i64 v) acc))]
           [(or (string=? op "local.get") (string=? op "local.set") (string=? op "local.tee"))
            (define sub-op (cond [(string=? op "local.get") 'get]
                                 [(string=? op "local.set") 'set]
                                 [else 'tee]))
            (define lidx (resolve-local local-tbl (cadr parts)))
            (loop (+ i 1) (cons (ins-local sub-op lidx) acc))]
           [(string=? op "global.get")
            (loop (+ i 1) (cons (ins-global-get (string->symbol (cadr parts))) acc))]
           [(or (string=? op "br") (string=? op "br_if"))
            (define d (resolve-label-depth label-stack (cadr parts)))
            (loop (+ i 1) (cons (ins-br (string->symbol op) d) acc))]
           [(or (string=? op "call") (string=? op "return_call"))
            (loop (+ i 1) (cons (ins-call (string=? op "return_call") (cadr parts)) acc))]
           [(string=? op "throw")
            (loop (+ i 1) (cons (ins-throw (string->symbol (cadr parts))) acc))]
           [else
            (define sym (string->symbol op))
            (cond
              [(memq sym UNARY-OPS)
               (loop (+ i 1) (cons (ins-unop sym) acc))]
              [(memq sym BINARY-OPS)
               (loop (+ i 1) (cons (ins-binop sym) acc))]
              [(memq sym SIMPLE-OPS)
               (loop (+ i 1) (cons (ins-simple sym) acc))]
              [else
               (error 'wasm-ir "unsupported Wasm instruction: ~a" line)])])])))

  (define-values (ast end-i term) (parse-seq 0 #f '()))
  (unless (eq? term 'eof)
    (error 'wasm-ir "unexpected extra 'end' at instruction ~a" (- end-i 1)))
  ast)

;; Parse a single (func $name (param ...) (result ...) (local ...) ... ) WAT string
(define (parse-wat-function wat-str)
  (define raw-lines (string-split wat-str "\n"))
  (define clean-lines
    (for/list ([l (in-list raw-lines)]
               #:when (not (string=? (strip-wat-comment l) "")))
      (strip-wat-comment l)))
  (when (null? clean-lines)
    (error 'wasm-ir "empty WAT function"))
  (define header (car clean-lines))
  (define name-m (regexp-match #rx"\\(func[ \t]+(\\$[^ \t()]+)" header))
  (define fn-name (if name-m (cadr name-m) "$fn"))
  (define param-matches
    (regexp-match* #rx"\\(param[ \t]+(\\$[^ \t()]+)[ \t]+(i32|i64|eqref)\\)" header #:match-select values))
  (define params
    (for/list ([m (in-list param-matches)])
      (cons (list-ref m 1) (string->symbol (list-ref m 2)))))
  (define res-m (regexp-match #rx"\\(result[ \t]+(i32|i64|eqref)\\)" header))
  (define result-type (if res-m (string->symbol (cadr res-m)) 'i32))

  ;; Drop trailing ")" line if present
  (define body-and-locals
    (let ([rest (cdr clean-lines)])
      (if (and (pair? rest) (string=? (last rest) ")"))
          (drop-right rest 1)
          rest)))

  (define locals '())
  (define instr-lines '())
  (for ([line (in-list body-and-locals)])
    (define lm (regexp-match #rx"^\\(local[ \t]+(\\$[^ \t()]+)[ \t]+(i32|i64|eqref)\\)$" line))
    (if lm
        (set! locals (append locals (list (cons (cadr lm) (string->symbol (caddr lm))))))
        (set! instr-lines (append instr-lines (list line)))))

  (define body (parse-flat-instructions instr-lines params locals))
  (wasm-func fn-name params result-type locals body))

;; Parse a WAT text containing one or more (func ...) definitions
(define (parse-wat-module wat-str)
  (define lines (string-split wat-str "\n"))
  (define chunks '())
  (define cur '())
  (for ([l (in-list lines)])
    (define t (strip-wat-comment l))
    (cond
      [(regexp-match? #rx"^\\(func[ \t]" t)
       (when (pair? cur)
         (set! chunks (cons (string-join (reverse cur) "\n") chunks)))
       (set! cur (list l))]
      [(pair? cur)
       (set! cur (cons l cur))]))
  (when (pair? cur)
    (set! chunks (cons (string-join (reverse cur) "\n") chunks)))
  (map parse-wat-function (reverse chunks)))

;; Convert JSON spec { name, watName, params, resultType, extraLocals, instructions } OR { originalWat }
(define (json-spec->wasm-func j)
  (cond
    [(and (hash-has-key? j 'wat) (string? (hash-ref j 'wat)))
     (parse-wat-function (hash-ref j 'wat))]
    [(and (hash-has-key? j 'originalWat) (not (hash-has-key? j 'instructions)))
     (parse-wat-function (hash-ref j 'originalWat))]
    [else
     (define name (hash-ref j 'watName (lambda () (hash-ref j 'name "$fn"))))
     (define params
       (for/list ([p (in-list (hash-ref j 'params '()))])
         (cons (hash-ref p 'name) (string->symbol (hash-ref p 'type)))))
     (define result-type (string->symbol (hash-ref j 'resultType "i32")))
     (define locals
       (for/list ([l (in-list (hash-ref j 'extraLocals '()))])
         (cons (hash-ref l 'name) (string->symbol (hash-ref l 'type)))))
     (define instrs (hash-ref j 'instructions '()))
     (define body (parse-flat-instructions instrs params locals))
     (wasm-func name params result-type locals body)]))
