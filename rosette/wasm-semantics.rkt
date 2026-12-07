#lang rosette/safe

(require (only-in racket/base hash-ref error symbol?))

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

(define (eval-binop op a b)
  (cond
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
    [(and (pair? expr) (= (length expr) 3))
     (define o1 (eval-expr (cadr expr) env))
     (define o2 (eval-expr (caddr expr) env))
     (cond
       [(eq? (outcome-kind o1) 'trap) o1]
       [(eq? (outcome-kind o2) 'trap) o2]
       [else (eval-binop (car expr) (outcome-val o1) (outcome-val o2))])]
    [else (error 'wasm-semantics "unsupported expr: ~a" expr)]))
