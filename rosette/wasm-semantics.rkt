#lang rosette/safe

(require (only-in racket/base hash-ref error symbol? list-ref)
         (only-in "shen-wasm/wasm-semantics.rkt"
                  i32-clz-bv i32-ctz-bv i32-popcnt-bv
                  i64-clz-bv i64-ctz-bv i64-popcnt-bv))

(provide (struct-out outcome)
         bv32 bv64 outcome-equal?
         eval-expr)

(struct outcome (kind val) #:transparent) ; kind ∈ '(ok trap)

(define (bv32 n) (bv n 32))
(define (bv64 n) (bv n 64))
(define INT32-MIN (bv -2147483648 32))
(define INT64-MIN (bv -9223372036854775808 64))

(define (outcome-equal? a b)
  (and (eq? (outcome-kind a) (outcome-kind b))
       (if (eq? (outcome-kind a) 'ok)
           (equal? (outcome-val a) (outcome-val b))
           #t)))

(define (b->i32 c) (if c (bv32 1) (bv32 0)))

;; Unary operators never trap.
(define (eval-unop op a)
  (cond
    [(eq? op 'i32-eqz)          (b->i32 (bveq a (bv32 0)))]
    [(eq? op 'i64-eqz)          (b->i32 (bveq a (bv64 0)))]
    [(eq? op 'i32-clz)          (i32-clz-bv a)]
    [(eq? op 'i32-ctz)          (i32-ctz-bv a)]
    [(eq? op 'i32-popcnt)       (i32-popcnt-bv a)]
    [(eq? op 'i64-clz)          (i64-clz-bv a)]
    [(eq? op 'i64-ctz)          (i64-ctz-bv a)]
    [(eq? op 'i64-popcnt)       (i64-popcnt-bv a)]
    [(eq? op 'i32-wrap-i64)     (extract 31 0 a)]
    [(eq? op 'i64-extend-i32-s) (sign-extend a (bitvector 64))]
    [(eq? op 'i64-extend-i32-u) (zero-extend a (bitvector 64))]
    [(eq? op 'i32-extend8-s)    (sign-extend (extract 7 0 a) (bitvector 32))]
    [(eq? op 'i32-extend16-s)   (sign-extend (extract 15 0 a) (bitvector 32))]
    [(eq? op 'i64-extend8-s)    (sign-extend (extract 7 0 a) (bitvector 64))]
    [(eq? op 'i64-extend16-s)   (sign-extend (extract 15 0 a) (bitvector 64))]
    [(eq? op 'i64-extend32-s)   (sign-extend (extract 31 0 a) (bitvector 64))]
    [else (error 'wasm-semantics "unknown unary op: ~a" op)]))

(define (eval-binop op a b)
  (cond
    ;; Comparisons (either width; the result is always i32)
    [(or (eq? op 'i32-eq) (eq? op 'i64-eq))     (outcome 'ok (b->i32 (bveq a b)))]
    [(or (eq? op 'i32-ne) (eq? op 'i64-ne))     (outcome 'ok (b->i32 (not (bveq a b))))]
    [(or (eq? op 'i32-lt-s) (eq? op 'i64-lt-s)) (outcome 'ok (b->i32 (bvslt a b)))]
    [(or (eq? op 'i32-lt-u) (eq? op 'i64-lt-u)) (outcome 'ok (b->i32 (bvult a b)))]
    [(or (eq? op 'i32-gt-s) (eq? op 'i64-gt-s)) (outcome 'ok (b->i32 (bvsgt a b)))]
    [(or (eq? op 'i32-gt-u) (eq? op 'i64-gt-u)) (outcome 'ok (b->i32 (bvugt a b)))]
    [(or (eq? op 'i32-le-s) (eq? op 'i64-le-s)) (outcome 'ok (b->i32 (bvsle a b)))]
    [(or (eq? op 'i32-le-u) (eq? op 'i64-le-u)) (outcome 'ok (b->i32 (bvule a b)))]
    [(or (eq? op 'i32-ge-s) (eq? op 'i64-ge-s)) (outcome 'ok (b->i32 (bvsge a b)))]
    [(or (eq? op 'i32-ge-u) (eq? op 'i64-ge-u)) (outcome 'ok (b->i32 (bvuge a b)))]
    [(eq? op 'i32-rotl)  (outcome 'ok (bvrol a (bvand b (bv32 31))))]
    [(eq? op 'i32-rotr)  (outcome 'ok (bvror a (bvand b (bv32 31))))]
    [(eq? op 'i64-rotl)  (outcome 'ok (bvrol a (bvand b (bv64 63))))]
    [(eq? op 'i64-rotr)  (outcome 'ok (bvror a (bvand b (bv64 63))))]
    [(eq? op 'i64-div-s) (if (or (bveq b (bv64 0)) (and (bveq a INT64-MIN) (bveq b (bv64 -1))))
                             (outcome 'trap #f)
                             (outcome 'ok (bvsdiv a b)))]
    [(eq? op 'i64-div-u) (if (bveq b (bv64 0)) (outcome 'trap #f) (outcome 'ok (bvudiv a b)))]
    [(eq? op 'i64-rem-s) (if (bveq b (bv64 0))
                             (outcome 'trap #f)
                             (if (and (bveq a INT64-MIN) (bveq b (bv64 -1)))
                                 (outcome 'ok (bv64 0))
                                 (outcome 'ok (bvsrem a b))))]
    [(eq? op 'i64-rem-u) (if (bveq b (bv64 0)) (outcome 'trap #f) (outcome 'ok (bvurem a b)))]
    [(eq? op 'i32-add)   (outcome 'ok (bvadd a b))]
    [(eq? op 'i32-sub)   (outcome 'ok (bvsub a b))]
    [(eq? op 'i32-mul)   (outcome 'ok (bvmul a b))]
    [(eq? op 'i32-div-s) (if (or (bveq b (bv32 0)) (and (bveq a INT32-MIN) (bveq b (bv32 -1))))
                             (outcome 'trap #f)
                             (outcome 'ok (bvsdiv a b)))]
    [(eq? op 'i32-div-u) (if (bveq b (bv32 0)) (outcome 'trap #f) (outcome 'ok (bvudiv a b)))]
    [(eq? op 'i32-rem-s) (if (bveq b (bv32 0))
                             (outcome 'trap #f)
                             (if (and (bveq a INT32-MIN) (bveq b (bv32 -1)))
                                 (outcome 'ok (bv32 0))
                                 (outcome 'ok (bvsrem a b))))]
    [(eq? op 'i32-rem-u) (if (bveq b (bv32 0)) (outcome 'trap #f) (outcome 'ok (bvurem a b)))]
    [(eq? op 'i32-and)   (outcome 'ok (bvand a b))]
    [(eq? op 'i32-or)    (outcome 'ok (bvor a b))]
    [(eq? op 'i32-xor)   (outcome 'ok (bvxor a b))]
    [(eq? op 'i32-shl)   (outcome 'ok (bvshl a (bvand b (bv32 31))))]
    [(eq? op 'i32-shr-s) (outcome 'ok (bvashr a (bvand b (bv32 31))))]
    [(eq? op 'i32-shr-u) (outcome 'ok (bvlshr a (bvand b (bv32 31))))]
    [(eq? op 'i64-add)   (outcome 'ok (bvadd a b))]
    [(eq? op 'i64-sub)   (outcome 'ok (bvsub a b))]
    [(eq? op 'i64-mul)   (outcome 'ok (bvmul a b))]
    [(eq? op 'i64-and)   (outcome 'ok (bvand a b))]
    [(eq? op 'i64-or)    (outcome 'ok (bvor a b))]
    [(eq? op 'i64-xor)   (outcome 'ok (bvxor a b))]
    [(eq? op 'i64-shl)   (outcome 'ok (bvshl a (bvand b (bv64 63))))]
    [(eq? op 'i64-shr-s) (outcome 'ok (bvashr a (bvand b (bv64 63))))]
    [(eq? op 'i64-shr-u) (outcome 'ok (bvlshr a (bvand b (bv64 63))))]
    [else (error 'wasm-semantics "unknown op: ~a" op)]))

(define (eval-expr expr env)
  (cond
    [(symbol? expr)
     (outcome 'ok (hash-ref env expr))]
    [(and (pair? expr) (eq? (car expr) 'i32-const))
     (outcome 'ok (bv32 (cadr expr)))]
    [(and (pair? expr) (eq? (car expr) 'i64-const))
     (outcome 'ok (bv64 (cadr expr)))]
    [(and (pair? expr) (eq? (car expr) 'select))
     ;; (select a b c): a if c != 0 else b; all three operands are evaluated.
     (define oa (eval-expr (cadr expr) env))
     (define ob (eval-expr (caddr expr) env))
     (define oc (eval-expr (list-ref expr 3) env))
     (cond
       [(eq? (outcome-kind oa) 'trap) oa]
       [(eq? (outcome-kind ob) 'trap) ob]
       [(eq? (outcome-kind oc) 'trap) oc]
       [else (outcome 'ok (if (bveq (outcome-val oc) (bv32 0)) (outcome-val ob) (outcome-val oa)))])]
    [(and (pair? expr) (= (length expr) 2))
     (define o1 (eval-expr (cadr expr) env))
     (if (eq? (outcome-kind o1) 'trap)
         o1
         (outcome 'ok (eval-unop (car expr) (outcome-val o1))))]
    [(and (pair? expr) (= (length expr) 3))
     (define o1 (eval-expr (cadr expr) env))
     (define o2 (eval-expr (caddr expr) env))
     (cond
       [(eq? (outcome-kind o1) 'trap) o1]
       [(eq? (outcome-kind o2) 'trap) o2]
       [else (eval-binop (car expr) (outcome-val o1) (outcome-val o2))])]
    [else (error 'wasm-semantics "unsupported expr: ~a" expr)]))
