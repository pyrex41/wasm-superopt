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

; Pattern #28: Wide Load Coalescing (4x adjacent load8_u == single i32.load)
(push)
(declare-const w (_ BitVec 32))
(define-fun b0 () (_ BitVec 32) (bvand w #x000000ff))
(define-fun b1 () (_ BitVec 32) (bvand (bvlshr w #x00000008) #x000000ff))
(define-fun b2 () (_ BitVec 32) (bvand (bvlshr w #x00000010) #x000000ff))
(define-fun b3 () (_ BitVec 32) (bvand (bvlshr w #x00000018) #x000000ff))
(define-fun reassembled () (_ BitVec 32)
  (bvor b0 (bvor (bvshl b1 #x00000008) (bvor (bvshl b2 #x00000010) (bvshl b3 #x00000018)))))
(assert (not (= w reassembled)))
(echo "Rule [#28 wide i32.load == 4x load8_u] (expect unsat):")
(check-sat)
(pop)
