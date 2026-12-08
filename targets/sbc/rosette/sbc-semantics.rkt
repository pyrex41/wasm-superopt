#lang rosette

;; Exact 62-bit signed fixnum semantics for shen-jit .sbc instructions.
;; Range: [-2^61, 2^61 - 1], represented in 64-bit signed bitvectors so
;; intermediate arithmetic can detect 62-bit overflow without wrapping.

(provide (struct-out outcome)
         outcome-equal?
         bv64
         in-fx62-range?
         eval-expr)

(struct outcome (tag val) #:transparent)
;; tag: 'ok | 'overflow | 'err

(define (outcome-equal? o1 o2)
  (and (eq? (outcome-tag o1) (outcome-tag o2))
       (if (eq? (outcome-tag o1) 'ok)
           (bveq (outcome-val o1) (outcome-val o2))
           #t)))

(define (bv64 n) (bv n 64))

(define FX62-MIN (bv64 (- (expt 2 61))))
(define FX62-MAX (bv64 (- (expt 2 61) 1)))

(define (in-fx62-range? v)
  (and (bvsge v FX62-MIN) (bvsle v FX62-MAX)))

(define (fx62-result v)
  (if (in-fx62-range? v)
      (outcome 'ok v)
      (outcome 'overflow #f)))

(define (eval-binop op a b)
  (cond
    [(not (eq? (outcome-tag a) 'ok)) a]
    [(not (eq? (outcome-tag b) 'ok)) b]
    [else
     (define va (outcome-val a))
     (define vb (outcome-val b))
     (case op
       [(fx+) (fx62-result (bvadd va vb))]
       [(fx-) (fx62-result (bvsub va vb))]
       [(fx*)
        ;; Use 128-bit sign-extended multiply to detect any 62-bit overflow
        (define p (bvmul (sign-extend va (bitvector 128))
                         (sign-extend vb (bitvector 128))))
        (define lo (sign-extend FX62-MIN (bitvector 128)))
        (define hi (sign-extend FX62-MAX (bitvector 128)))
        (if (and (bvsge p lo) (bvsle p hi))
            (outcome 'ok (extract 63 0 p))
            (outcome 'overflow #f))]
       [(fxand) (outcome 'ok (bvand va vb))]
       [(fxior) (outcome 'ok (bvor va vb))]
       [(fxxor) (outcome 'ok (bvxor va vb))]
       [(fxash)
        (cond
          [(bvslt vb (bv64 0)) (outcome 'ok (bvashr va (bvneg vb)))]
          [(bvsgt vb (bv64 61)) (if (bveq va (bv64 0)) (outcome 'ok (bv64 0)) (outcome 'overflow #f))]
          [else
           (define s (bvshl (sign-extend va (bitvector 128))
                            (sign-extend vb (bitvector 128))))
           (define lo (sign-extend FX62-MIN (bitvector 128)))
           (define hi (sign-extend FX62-MAX (bitvector 128)))
           (if (and (bvsge s lo) (bvsle s hi))
               (outcome 'ok (extract 63 0 s))
               (outcome 'overflow #f))])]
       [else (outcome 'err #f)])]))

(define (eval-expr expr env)
  (cond
    [(symbol? expr)
     (outcome 'ok (hash-ref env expr))]
    [(and (list? expr) (eq? (car expr) 'const))
     (fx62-result (bv64 (cadr expr)))]
    [(and (list? expr) (= (length expr) 3))
     (eval-binop (car expr)
                 (eval-expr (cadr expr) env)
                 (eval-expr (caddr expr) env))]
    [else (outcome 'err #f)]))
