#lang rosette

(require (only-in racket/base printf list-ref)
         "wasm-semantics.rkt")

(provide synthesize-1op-i32)

(define (synthesize-1op-i32 orig-expr)
  (clear-vc!)
  (define-symbolic* op-id (bitvector 3))
  (define-symbolic* use-const? boolean?)
  (define-symbolic* cval (bitvector 32))
  (define-symbolic* x (bitvector 32))

  (define (eval-sketch arg)
    (define rhs (if use-const? cval arg))
    (define res
      (cond
        [(bveq op-id (bv 0 3)) (bvadd arg rhs)]
        [(bveq op-id (bv 1 3)) (bvsub arg rhs)]
        [(bveq op-id (bv 2 3)) (bvand arg rhs)]
        [(bveq op-id (bv 3 3)) (bvor arg rhs)]
        [(bveq op-id (bv 4 3)) (bvxor arg rhs)]
        [(bveq op-id (bv 5 3)) (bvshl arg (bvand rhs (bv32 31)))]
        [(bveq op-id (bv 6 3)) (bvashr arg (bvand rhs (bv32 31)))]
        [else                  (bvlshr arg (bvand rhs (bv32 31)))]))
    (outcome 'ok res))

  (define orig-out (eval-expr orig-expr (hash 'x x)))
  (define sol
    (synthesize
     #:forall (list x)
     #:guarantee (assert (outcome-equal? (eval-sketch x) orig-out))))

  (unless (sat? sol)
    (error 'superopt "no 1-op i32 equivalent found"))

  (define op-name
    (list-ref '(i32-add i32-sub i32-and i32-or i32-xor i32-shl i32-shr-s i32-shr-u)
              (bitvector->natural (evaluate op-id sol))))
  (define rhs-ast
    (if (evaluate use-const? sol)
        `(i32-const ,(bitvector->integer (evaluate cval sol)))
        'x))
  `(,op-name x ,rhs-ast))

(module+ main
  (printf "Synthesized: ~a\n" (synthesize-1op-i32 '(i32-mul x (i32-const 8)))))
