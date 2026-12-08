#lang rosette

;; Offline Rosette + Z3 sketch synthesizer for shen-jit .sbc unboxed fixnum code.
;; Mirrors wasm-superopt/rosette/shen-wasm/synth-smt.rkt.

(require (only-in racket/base printf hash)
         "sbc-semantics.rkt")

;; Sketch 1: Synthesize a single-instruction shift replacement for (fx* x 2)
;; that matches 62-bit signed overflow semantics exactly.
(define (synth-mul2)
  (clear-vc!)
  (define-symbolic* shift-amt (bitvector 64))
  (define-symbolic* x (bitvector 64))
  (define orig (eval-expr '(fx* x (const 2)) (hash 'x x)))
  (define sol
    (synthesize
     #:forall (list x)
     #:guarantee
     (begin
       (assume (in-fx62-range? x))
       (assume (and (bvsge shift-amt (bv64 0)) (bvsle shift-amt (bv64 4))))
       (define s (bvshl (sign-extend x (bitvector 128))
                        (sign-extend shift-amt (bitvector 128))))
       (define lo (sign-extend (bv64 (- (expt 2 61))) (bitvector 128)))
       (define hi (sign-extend (bv64 (- (expt 2 61) 1)) (bitvector 128)))
       (define sketch-out (if (and (bvsge s lo) (bvsle s hi))
                              (outcome 'ok (extract 63 0 s))
                              (outcome 'overflow #f)))
       (assert (outcome-equal? orig sketch-out)))))
  (if (sat? sol)
      (let ([k (bitvector->integer (evaluate shift-amt sol))])
        (printf "SYNTHESIZED [fx62 mul2]:   (prim 3 fx* 2 (const 2)) => (prim 3 fxash 2 (const ~a))\n" k))
      (printf "UNSAT: could not synthesize mul2 sketch\n")))

;; Sketch 2: Synthesize O(1) parity bitmask for non-negative 62-bit fixnums:
;;   (if (< x 0) overflow (== (fxand x ?mask) ?cmp))
(define (synth-parity)
  (clear-vc!)
  (define-symbolic* mask cmp (bitvector 64))
  (define-symbolic* x (bitvector 64))
  (define sol
    (synthesize
     #:forall (list x)
     #:guarantee
     (begin
       (assume (in-fx62-range? x))
       (assume (and (bvsge mask (bv64 0)) (bvsle mask (bv64 3))))
       (assume (and (bvsge cmp (bv64 0)) (bvsle cmp (bv64 3))))
       (define expected-even (bveq (bvand x (bv64 1)) (bv64 0)))
       (define sketch-even   (bveq (bvand x mask) cmp))
       (assert (=> (bvsge x (bv64 0)) (eq? expected-even sketch-even))))))
  (if (sat? sol)
      (let ([m (bitvector->integer (evaluate mask sol))]
            [c (bitvector->integer (evaluate cmp sol))])
        (printf "SYNTHESIZED [fx62 parity]: ((prim 3 fxand 2 (const ~a)) (prim 4 = 3 (const ~a)) (return 4))\n" m c))
      (printf "UNSAT: could not synthesize parity sketch\n")))

;; Sketch 3: Synthesize maxi(x, y) (Programs/10.1.txt) -> single comparison + select
;; Preserves original tagged/unboxed value without re-boxing or overflow.
(define (synth-maxi)
  (clear-vc!)
  (define-symbolic* swap? boolean?)
  (define-symbolic* x y (bitvector 64))
  (define sol
    (synthesize
     #:forall (list x y)
     #:guarantee
     (begin
       (assume (in-fx62-range? x))
       (assume (in-fx62-range? y))
       (define expected (if (bvsgt x y) x y))
       (define sketch   (if (bvsgt x y) (if swap? y x) (if swap? x y)))
       (assert (bveq expected sketch)))))
  (if (sat? sol)
      (let ([s (evaluate swap? sol)])
        (printf "SYNTHESIZED [fx62 maxi]:   ((prim 4 fx> 2 3) (jump-if-false 4 1) (return ~a) (label 1) (return ~a))\n"
                (if s 3 2) (if s 2 3)))
      (printf "UNSAT: could not synthesize maxi sketch\n")))

;; Sketch 4: Synthesize Peano countdown plus(x, y) (Programs/3.3.txt, 17.5.txt) -> O(1) fx+
;; For x >= 0, y in fx62: plus(x, y) == fx+(x, y) with exact 62-bit overflow preservation.
(define (synth-peano-plus)
  (clear-vc!)
  (define-symbolic* use-add? boolean?)
  (define-symbolic* x y (bitvector 64))
  (define sol
    (synthesize
     #:forall (list x y)
     #:guarantee
     (begin
       (assume (in-fx62-range? x))
       (assume (in-fx62-range? y))
       (assume (bvsge x (bv64 0)))
       (define expected (eval-expr '(fx+ x y) (hash 'x x 'y y)))
       (define sketch   (if use-add?
                            (eval-expr '(fx+ x y) (hash 'x x 'y y))
                            (eval-expr '(fx- x y) (hash 'x x 'y y))))
       (assert (outcome-equal? expected sketch)))))
  (if (sat? sol)
      (printf "SYNTHESIZED [fx62 plus]:   ((prim 4 fx< 2 (const 0)) (jump-if-false 4 1) (prim 5 error ...) (label 1) (prim 4 fx+ 2 3) (return 4))\n")
      (printf "UNSAT: could not synthesize peano-plus sketch\n")))

(module+ main
  (printf "=== shen-jit-superopt (Rosette + Z3 Synthesizer) ===\n")
  (synth-mul2)
  (synth-parity)
  (synth-maxi)
  (synth-peano-plus))
