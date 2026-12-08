; Z3 Simulation / Invariant Proof for Programs/3.5.txt (count-change)
; Proves that 1D bottom-up DP over coins [1, 2, 5, 10, 20, 50, 100, 200]
; is semantically equivalent to the 2D tree-recursive count-change-h for ALL Amount >= 0.
;
; Run with: z3 rosette/sim-count-change.smt2

(set-logic QF_UFLIA)

; Uninterpreted 2D specification CC(amount, k) = count-change-h(amount, coin_k)
(declare-fun CC (Int Int) Int)
(declare-fun DP_prev (Int) Int)
(declare-fun DP_cur (Int) Int)

; ============================================================================
; VC 1 (Base, k = 0): Initial vector DP_0[0] = 1, DP_0[a] = 0 for a > 0
;                     matches CC(a, 0) for all a >= 0.
; ============================================================================
(push)
(declare-const a Int)
(assert (>= a 0))
; Spec axioms for k = 0:
(assert (= (CC 0 0) 1))
(assert (=> (> a 0) (= (CC a 0) 0)))
; Initial DP vector:
(define-fun dp0 ((i Int)) Int (ite (= i 0) 1 0))
(assert (not (= (dp0 a) (CC a 0))))
(echo "3.5.txt count-change VC 1 [Base k=0] (expect unsat):")
(check-sat)
(pop)

; ============================================================================
; VC 2 (Inner-loop Step, a < d): When a < d, DP_cur[a] is untouched (= DP_prev[a]),
;                                and CC(a - d, k) = 0, so CC(a, k) = CC(a, k - 1).
; ============================================================================
(push)
(declare-const a Int)
(declare-const d Int)
(declare-const k Int)
(assert (and (>= a 0) (> d 0) (< a d) (>= k 1)))
; Outer invariant: DP_prev[a] = CC(a, k - 1)
(assert (= (DP_prev a) (CC a (- k 1))))
; Spec recurrence for count-change-h when a < d:
;   CC(a, k) = CC(a - d, k) + CC(a, k - 1), and CC(a - d, k) = 0 since a - d < 0
(assert (= (CC (- a d) k) 0))
(assert (= (CC a k) (+ (CC (- a d) k) (CC a (- k 1)))))
; Rewrite leaves DP_cur[a] = DP_prev[a]:
(assert (= (DP_cur a) (DP_prev a)))
(assert (not (= (DP_cur a) (CC a k))))
(echo "3.5.txt count-change VC 2 [Step a < d] (expect unsat):")
(check-sat)
(pop)

; ============================================================================
; VC 3 (Inner-loop Step, a >= d): Ascending update DP_cur[a] := DP_cur[a - d] + DP_prev[a]
;   Since a - d < a, inner invariant gives DP_cur[a - d] = CC(a - d, k).
;   Outer invariant gives DP_prev[a] = CC(a, k - 1).
;   Therefore DP_cur[a] = CC(a, k).
; ============================================================================
(push)
(declare-const a Int)
(declare-const d Int)
(declare-const k Int)
(assert (and (>= a d) (> d 0) (>= k 1)))
; Inner invariant (a - d already updated):
(assert (= (DP_cur (- a d)) (CC (- a d) k)))
; Outer invariant (a not yet updated):
(assert (= (DP_prev a) (CC a (- k 1))))
; Spec recurrence for count-change-h:
(assert (= (CC a k) (+ (CC (- a d) k) (CC a (- k 1)))))
; Rewrite assignment:
(define-fun dp_new () Int (+ (DP_cur (- a d)) (DP_prev a)))
(assert (not (= dp_new (CC a k))))
(echo "3.5.txt count-change VC 3 [Step a >= d] (expect unsat):")
(check-sat)
(pop)
