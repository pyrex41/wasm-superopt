; Standalone Z3 SMT-LIB2 bitvector rule certifier for generic 32-bit Wasm
; Zero Racket/Rosette dependency — run directly with: z3 rosette/certify-z3.smt2

(set-logic QF_BV)

(declare-const x (_ BitVec 32))

(push)
(assert (not (= (bvmul x #x00000002) (bvshl x #x00000001))))
(echo "Rule [i32-mul-by-2] (expect unsat):")
(check-sat)
(pop)

(push)
(assert (not (= (bvmul x #x00000008) (bvshl x #x00000003))))
(echo "Rule [i32-mul-by-8] (expect unsat):")
(check-sat)
(pop)

(push)
(assert (not (= (bvadd x #x00000000) x)))
(echo "Rule [i32-add-zero] (expect unsat):")
(check-sat)
(pop)

(push)
(assert (not (= (bvsub x x) #x00000000)))
(echo "Rule [i32-sub-self] (expect unsat):")
(check-sat)
(pop)

(push)
(assert (not (= (bvxor x x) #x00000000)))
(echo "Rule [i32-xor-self] (expect unsat):")
(check-sat)
(pop)
