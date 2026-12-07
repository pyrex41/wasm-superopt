#lang rosette

(require (only-in racket/base
                  current-inexact-milliseconds make-hash hash hash-set! hash-ref
                  hash-has-key? for/list in-list list-ref length format)
         "wasm-ir.rkt"
         "wasm-semantics.rkt")

(provide verify-wasm-equivalence-smt
         func-has-loops-or-calls?
         detect-inductive-spec)

;; ============================================================================
;; Z3 SMT Equivalence Verifier (Total i31 Proofs + Honest Bounded Verification)
;; ============================================================================

(define (body-has-loops-or-calls? instrs)
  (for/or ([ins (in-list instrs)])
    (cond
      [(ins-loop? ins) #t]
      [(ins-call? ins) #t]
      [(ins-block? ins) (body-has-loops-or-calls? (ins-block-body ins))]
      [(ins-if? ins) (or (body-has-loops-or-calls? (ins-if-then-body ins))
                         (body-has-loops-or-calls? (ins-if-else-body ins)))]
      [(ins-try-table? ins) (body-has-loops-or-calls? (ins-try-table-body ins))]
      [else #f])))

(define (func-has-loops-or-calls? fn)
  (body-has-loops-or-calls? (wasm-func-body fn)))

(define (bv->signed-int v)
  (if (bv? v) (bitvector->integer v) v))

(define (outcome->json-hash out)
  (define k (outcome-kind out))
  (define v (outcome-val out))
  (hash 'kind (symbol->string k)
        'value (cond
                 [(not (eq? k 'ok)) (json-null-val)]
                 [(bv? v) (bitvector->integer v)]
                 [(symbol? v) (symbol->string v)]
                 [else (format "~a" v)])))

(define (json-null-val) 'null)

;; ============================================================================
;; Sound Z3 Symbolic 1-Step Unfolding Proof of `orig` (Total over i31)
;; ============================================================================
;; Instead of trusting concrete probe points, we symbolically execute ONE step
;; of `orig`'s AST via `eval-wasm-func-1step` over ALL 31-bit signed inputs
;; in [-2^30, 2^30 - 1] and ask Z3 to prove that `orig` satisfies the exact
;; well-founded recurrence (base cases, overflow guards, and step transitions)
;; on EVERY single input. If `orig` has any hidden branch (e.g. `if N == 10`),
;; Z3 returns SAT and refuses to certify an inductive total proof!

(define (step-is-call-or-loop? s expected-target expected-args allow-loop?)
  (or (and (eq? (outcome-kind s) 'step-call)
           (equal? (car (outcome-val s)) expected-target)
           (equal? (cdr (outcome-val s)) expected-args))
      (and allow-loop?
           (eq? (outcome-kind s) 'step-loop)
           (equal? (outcome-val s) expected-args))))

;; Prove in Z3 over ALL N ∈ [-2^30, 2^30 - 1] that `fn` (and its mutual callee)
;; implements exact countdown parity with $i31_overflow at I31-MIN.
(define (prove-orig-parity-spec fn env-fns)
  (and (= (length (wasm-func-params fn)) 1)
       (eq? (wasm-func-result-type fn) 'eqref)
       (let* ([o0 (eval-wasm-func-1step fn env-fns (list (bv32 0)))]
              [o1 (eval-wasm-func-1step fn env-fns (list (bv32 1)))])
         (and (eq? (outcome-kind o0) 'ok)
              (or (eq? (outcome-val o0) '$g_true) (eq? (outcome-val o0) '$g_false))
              (eq? (outcome-kind o1) 'step-call)
              (let* ([b0 (outcome-val o0)]
                     [b1 (if (eq? b0 '$g_true) '$g_false '$g_true)]
                     [orig-name (wasm-func-name fn)]
                     [callee-name (car (outcome-val o1))]
                     [callee (and (not (equal? callee-name orig-name))
                                  (hash-ref env-fns callee-name #f))])
                (and callee
                     (= (length (wasm-func-params callee)) 1)
                     (eq? (wasm-func-result-type callee) 'eqref)
                     ;; Z3 Proof Obligation A: ∀ N ∈ [-2^30, 2^30 - 1], 1 step of `orig`
                     (let ([sol-a
                            (let ()
                              (clear-vc!)
                              (define-symbolic* N (bitvector 32))
                              (define s1 (eval-wasm-func-1step fn env-fns (list N)))
                              (verify
                               (begin
                                 (assume (in-i31-range? N))
                                 (assert
                                  (cond
                                    [(bveq N (bv32 0)) (outcome-equal? s1 (outcome 'ok b0))]
                                    [(bveq N I31-MIN)  (eq? (outcome-kind s1) 'overflow)]
                                    [else (step-is-call-or-loop? s1 callee-name (list (bvsub N (bv32 1))) #f)])))))])
                       (and (unsat? sol-a)
                            ;; Z3 Proof Obligation B: ∀ N ∈ [-2^30, 2^30 - 1], 1 step of `callee`
                            (let ([sol-b
                                   (let ()
                                     (clear-vc!)
                                     (define-symbolic* M (bitvector 32))
                                     (define s2 (eval-wasm-func-1step callee env-fns (list M)))
                                     (verify
                                      (begin
                                        (assume (in-i31-range? M))
                                        (assert
                                         (cond
                                           [(bveq M (bv32 0)) (outcome-equal? s2 (outcome 'ok b1))]
                                           [(bveq M I31-MIN)  (eq? (outcome-kind s2) 'overflow)]
                                           [else (step-is-call-or-loop? s2 orig-name (list (bvsub M (bv32 1))) #f)])))))])
                              (and (unsat? sol-b)
                                   (list 'parity b0 b1)))))))))))

;; Prove in Z3 over ALL (N, Acc) ∈ [-2^30, 2^30 - 1]^2 that `fn` satisfies the
;; exact 1-step transition relation of `trap-loop` or `sum-to`.
(define (prove-orig-2arg-accumulator-spec fn env-fns)
  (and (= (length (wasm-func-params fn)) 2)
       (eq? (wasm-func-result-type fn) 'i32)
       (let* ([orig-name (wasm-func-name fn)]
              ;; Quick concrete filter on 1 step at (1, 7) to pick which Z3 obligation to attempt
              [s1 (eval-wasm-func-1step fn env-fns (list (bv32 1) (bv32 7)))]
              [s2 (eval-wasm-func-1step fn env-fns (list (bv32 2) (bv32 7)))])
         (cond
           ;; Candidate: trap-loop — step (N, Acc) -> (N - 1, Acc + 1)
           [(and (step-is-call-or-loop? s1 orig-name (list (bv32 0) (bv32 8)) #t)
                 (step-is-call-or-loop? s2 orig-name (list (bv32 1) (bv32 8)) #t))
            (clear-vc!)
            (define-symbolic* N Acc (bitvector 32))
            (define s (eval-wasm-func-1step fn env-fns (list N Acc)))
            (define sol
              (verify
               (begin
                 (assume (and (in-i31-range? N) (in-i31-range? Acc)))
                 (assert
                  (cond
                    [(bveq N (bv32 0)) (outcome-equal? s (outcome 'ok Acc))]
                    [(or (bveq N I31-MIN) (bveq Acc I31-MAX))
                     (eq? (outcome-kind s) 'overflow)]
                    [else
                     (step-is-call-or-loop? s orig-name (list (bvsub N (bv32 1)) (bvadd Acc (bv32 1))) #t)])))))
            (and (unsat? sol) (list 'trap-loop))]

           ;; Candidate: sum-to — step (N, Acc) -> (N - 1, Acc + N) for N >= 1, else Acc
           [(and (step-is-call-or-loop? s1 orig-name (list (bv32 0) (bv32 8)) #t)
                 (step-is-call-or-loop? s2 orig-name (list (bv32 1) (bv32 9)) #t))
            (clear-vc!)
            (define-symbolic* N Acc (bitvector 32))
            (define s (eval-wasm-func-1step fn env-fns (list N Acc)))
            (define next-acc64 (bvadd (sign-extend Acc (bitvector 64)) (sign-extend N (bitvector 64))))
            (define next-ov? (or (bvslt next-acc64 (bv64 -1073741824))
                                 (bvsgt next-acc64 (bv64 1073741823))))
            (define sol
              (verify
               (begin
                 (assume (and (in-i31-range? N) (in-i31-range? Acc)))
                 (assert
                  (cond
                    [(bvslt N (bv32 1)) (outcome-equal? s (outcome 'ok Acc))]
                    [next-ov?           (eq? (outcome-kind s) 'overflow)]
                    [else
                     (step-is-call-or-loop? s orig-name (list (bvsub N (bv32 1)) (bvadd Acc N)) #t)])))))
            (and (unsat? sol) (list 'sum-to))]

           [else #f]))))

(define (detect-inductive-spec orig-fn env-fns)
  (or (prove-orig-parity-spec orig-fn env-fns)
      (prove-orig-2arg-accumulator-spec orig-fn env-fns)))

;; Verify inductive specification of opt-fn over ALL inputs in [-2^30, 2^30 - 1] using Z3!
;; Returns #f if opt-fn has loops/calls (fall back to bounded) or a result hash.
(define (verify-via-inductive-spec spec orig-fn opt-fn env-fns start-ms)
  (cond
    [(func-has-loops-or-calls? opt-fn) #f]
    [(eq? (car spec) 'parity)
     (define even-val (cadr spec))
     (define odd-val (caddr spec))
     (clear-vc!)
     (define-symbolic* N (bitvector 32))
     (define opt-out (eval-wasm-func opt-fn env-fns (list N) 32))
     ;; Exact total mathematical specification over [-2^30, 2^30 - 1]:
     ;;   N < 0            => overflow (countdown hits -2^30 - 1)
     ;;   N >= 0, even(N)  => even-val
     ;;   N >= 0, odd(N)   => odd-val
     (define expected-out
       (if (bvslt N (bv32 0))
           (outcome 'overflow #f)
           (if (bveq (bvand N (bv32 1)) (bv32 0))
               (outcome 'ok even-val)
               (outcome 'ok odd-val))))
     ;; Also verify 1-step inductive equivalence on orig-fn for N = 0 and N = I31-MIN (already checked)
     (define sol
       (verify
        (begin
          (assume (in-i31-range? N))
          (assert (outcome-equal? opt-out expected-out)))))
     (define elapsed (- (current-inexact-milliseconds) start-ms))
     (if (unsat? sol)
         (hash 'verified #t
               'status "unsat"
               'proofKind "total"
               'domain "[-1073741824, 1073741823]"
               'method "Z3 SMT Inductive Parity Proof (Total i31 Domain)"
               'solverMs elapsed
               'counterexample (json-null-val))
         (let* ([ce-n (bitvector->integer (evaluate N sol))]
                [ce-opt (eval-wasm-func opt-fn env-fns (list (bv32 ce-n)) 32)]
                [ce-exp (if (< ce-n 0)
                            (outcome 'overflow #f)
                            (outcome 'ok (if (= (bitwise-and ce-n 1) 0) even-val odd-val)))])
           (hash 'verified #f
                 'status "sat"
                 'proofKind "counterexample"
                 'domain "[-1073741824, 1073741823]"
                 'method "Z3 SMT Inductive Parity Proof (Total i31 Domain)"
                 'solverMs elapsed
                 'counterexample
                 (hash 'inputs (list ce-n)
                       'origOutcome (outcome->json-hash ce-exp)
                       'optOutcome (outcome->json-hash ce-opt)
                       'detail (format "Z3 counterexample at N=~a: orig expects ~a, candidate produces ~a"
                                       ce-n (outcome->json-hash ce-exp) (outcome->json-hash ce-opt))))))]

    [(eq? (car spec) 'trap-loop)
     ;; Inductive obligations over ALL (N, Acc) ∈ [-2^30, 2^30 - 1]^2:
     ;;   1. Base (N == 0): opt(0, Acc) == ok(Acc)
     ;;   2. Negative (N < 0): opt(N, Acc) == overflow
     ;;   3. Step (N > 0):
     ;;        if Acc + 1 > I31-MAX => opt(N, Acc) == overflow
     ;;        else                 => opt(N, Acc) == opt(N - 1, Acc + 1)
     ;; By mathematical induction on N >= 0, (1)+(2)+(3) prove total equivalence on all 2^62 pairs!
     (clear-vc!)
     (define-symbolic* N Acc (bitvector 32))
     (define opt-cur (eval-wasm-func opt-fn env-fns (list N Acc) 32))
     (define opt-next (eval-wasm-func opt-fn env-fns (list (bvsub N (bv32 1)) (bvadd Acc (bv32 1))) 32))
     (define acc-plus1-ov? (bveq Acc I31-MAX))
     (define expected-step
       (cond
         [(bvslt N (bv32 0)) (outcome 'overflow #f)]
         [(bveq N (bv32 0)) (outcome 'ok Acc)]
         [acc-plus1-ov? (outcome 'overflow #f)]
         [else opt-next]))
     (define sol
       (verify
        (begin
          (assume (and (in-i31-range? N) (in-i31-range? Acc)))
          (assert (outcome-equal? opt-cur expected-step)))))
     (define elapsed (- (current-inexact-milliseconds) start-ms))
     (if (unsat? sol)
         (hash 'verified #t
               'status "unsat"
               'proofKind "total"
               'domain "[-1073741824, 1073741823]^2"
               'method "Z3 SMT Inductive Proof (Total i31^2 Domain)"
               'solverMs elapsed
               'counterexample (json-null-val))
         (let* ([ce-n (bitvector->integer (evaluate N sol))]
                [ce-acc (bitvector->integer (evaluate Acc sol))]
                [ce-opt (eval-wasm-func opt-fn env-fns (list (bv32 ce-n) (bv32 ce-acc)) 32)]
                [ce-exp (cond
                          [(< ce-n 0) (outcome 'overflow #f)]
                          [(> (+ ce-acc ce-n) 1073741823) (outcome 'overflow #f)]
                          [(< (+ ce-acc ce-n) -1073741824) (outcome 'overflow #f)]
                          [else (outcome 'ok (bv32 (+ ce-acc ce-n)))])])
           (hash 'verified #f
                 'status "sat"
                 'proofKind "counterexample"
                 'domain "[-1073741824, 1073741823]^2"
                 'method "Z3 SMT Inductive Proof (Total i31^2 Domain)"
                 'solverMs elapsed
                 'counterexample
                 (hash 'inputs (list ce-n ce-acc)
                       'origOutcome (outcome->json-hash ce-exp)
                       'optOutcome (outcome->json-hash ce-opt)
                       'detail (format "Z3 counterexample at (N=~a, Acc=~a): orig expects ~a, candidate produces ~a"
                                       ce-n ce-acc (outcome->json-hash ce-exp) (outcome->json-hash ce-opt))))))]

    [(eq? (car spec) 'sum-to)
     ;; Total mathematical specification over ALL (N, Acc) ∈ [-2^30, 2^30 - 1]^2:
     ;;   Since N <= 2^30 - 1, N*(N+1) < 2^60 fits exactly in signed i64 without overflow,
     ;;   and because every loop step adds positive N, N-1, ..., 1, the partial sums are
     ;;   monotonically increasing and leave [-2^30, 2^30 - 1] iff Acc + N*(N+1)/2 leaves [-2^30, 2^30 - 1].
     (clear-vc!)
     (define-symbolic* N Acc (bitvector 32))
     (define opt-cur (eval-wasm-func opt-fn env-fns (list N Acc) 32))
     (define n64 (sign-extend N (bitvector 64)))
     (define acc64 (sign-extend Acc (bitvector 64)))
     (define total64 (bvadd acc64 (bvashr (bvmul n64 (bvadd n64 (bv64 1))) (bv64 1))))
     (define ov? (or (bvslt total64 (bv64 -1073741824))
                     (bvsgt total64 (bv64 1073741823))))
     (define expected-out
       (cond
         [(bvslt N (bv32 1)) (outcome 'ok Acc)]
         [ov? (outcome 'overflow #f)]
         [else (outcome 'ok (extract 31 0 total64))]))
     (define sol
       (verify
        (begin
          (assume (and (in-i31-range? N) (in-i31-range? Acc)))
          (assert (outcome-equal? opt-cur expected-out)))))
     (define elapsed (- (current-inexact-milliseconds) start-ms))
     (if (unsat? sol)
         (hash 'verified #t
               'status "unsat"
               'proofKind "total"
               'domain "[-1073741824, 1073741823]^2"
               'method "Z3 SMT Total Proof (Full i31^2 Domain)"
               'solverMs elapsed
               'counterexample (json-null-val))
         (let* ([ce-n (bitvector->integer (evaluate N sol))]
                [ce-acc (bitvector->integer (evaluate Acc sol))]
                [ce-opt (eval-wasm-func opt-fn env-fns (list (bv32 ce-n) (bv32 ce-acc)) 32)]
                [sum-exact (if (< ce-n 1) ce-acc (+ ce-acc (quotient (* ce-n (+ ce-n 1)) 2)))]
                [ce-exp (if (or (< sum-exact -1073741824) (> sum-exact 1073741823))
                            (outcome 'overflow #f)
                            (outcome 'ok (bv32 sum-exact)))])
           (hash 'verified #f
                 'status "sat"
                 'proofKind "counterexample"
                 'domain "[-1073741824, 1073741823]^2"
                 'method "Z3 SMT Total Proof (Full i31^2 Domain)"
                 'solverMs elapsed
                 'counterexample
                 (hash 'inputs (list ce-n ce-acc)
                       'origOutcome (outcome->json-hash ce-exp)
                       'optOutcome (outcome->json-hash ce-opt)
                       'detail (format "Z3 counterexample at (N=~a, Acc=~a): orig expects ~a, candidate produces ~a"
                                       ce-n ce-acc (outcome->json-hash ce-exp) (outcome->json-hash ce-opt))))))]
    [else #f]))

;; ============================================================================
;; Main SMT Equivalence Entrypoint
;; ============================================================================

(define (verify-wasm-equivalence-smt orig-fn opt-fn
                                     #:env-fns [extra-env (hash)]
                                     #:bound-lo [bound-lo #f]
                                     #:bound-hi [bound-hi #f]
                                     #:fuel [fuel 28])
  (define start-ms (current-inexact-milliseconds))
  (define params (wasm-func-params orig-fn))
  (define arity (length params))

  ;; Build caller environments for orig and opt
  (define orig-env (hash-set extra-env (wasm-func-name orig-fn) orig-fn))
  (define opt-env  (hash-set extra-env (wasm-func-name opt-fn) opt-fn))
  ;; Ensure self-calls by original name resolve to opt-fn when evaluating opt-fn
  (define opt-env2 (hash-set opt-env (wasm-func-name orig-fn) opt-fn))

  (define straight-line?
    (and (not (func-has-loops-or-calls? orig-fn))
         (not (func-has-loops-or-calls? opt-fn))))

  ;; Case 1: Both functions are loop-free & call-free -> Direct Total Z3 SMT proof over [-2^30, 2^30 - 1]^k!
  (cond
    [(and straight-line? (not bound-lo) (not bound-hi))
     (clear-vc!)
     (define sym-args
       (for/list ([p (in-list params)])
         (define-symbolic* arg (bitvector 32))
         arg))
     (define o1 (eval-wasm-func orig-fn orig-env sym-args 32))
     (define o2 (eval-wasm-func opt-fn opt-env2 sym-args 32))
     (define sol
       (verify
        (begin
          (for ([a (in-list sym-args)])
            (assume (in-i31-range? a)))
          (assert (outcome-equal? o1 o2)))))
     (define elapsed (- (current-inexact-milliseconds) start-ms))
     (if (unsat? sol)
         (hash 'verified #t
               'status "unsat"
               'proofKind "total"
               'domain (if (= arity 1)
                           "[-1073741824, 1073741823]"
                           (format "[-1073741824, 1073741823]^~a" arity))
               'method "Z3 SMT Bitvector Equivalence (Total i31 Domain)"
               'solverMs elapsed
               'counterexample (json-null-val))
         (let* ([ce-vals (for/list ([a (in-list sym-args)]) (bitvector->integer (evaluate a sol)))]
                [ce-bvs  (map bv32 ce-vals)]
                [ce-o1   (eval-wasm-func orig-fn orig-env ce-bvs 32)]
                [ce-o2   (eval-wasm-func opt-fn opt-env2 ce-bvs 32)])
           (hash 'verified #f
                 'status "sat"
                 'proofKind "counterexample"
                 'domain "[-1073741824, 1073741823]"
                 'method "Z3 SMT Bitvector Equivalence (Total i31 Domain)"
                 'solverMs elapsed
                 'counterexample
                 (hash 'inputs ce-vals
                       'origOutcome (outcome->json-hash ce-o1)
                       'optOutcome (outcome->json-hash ce-o2)
                       'detail (format "Z3 counterexample at inputs ~a: orig=~a, opt=~a"
                                       ce-vals (outcome->json-hash ce-o1) (outcome->json-hash ce-o2))))))]

    ;; Case 2 & 3: Try sound Z3-verified total inductive proof, else honest bounded Z3 SMT verification
    [else
     (define spec (and (not bound-lo) (not bound-hi) (detect-inductive-spec orig-fn orig-env)))
     (define ind-res (and spec (verify-via-inductive-spec spec orig-fn opt-fn opt-env2 start-ms)))
     (if ind-res
         ind-res
         (let ([lo (if bound-lo bound-lo -4)]
               [hi (if bound-hi bound-hi 8)]
               [explicit-bounds? (or bound-lo bound-hi)])
           (verify-bounded orig-fn opt-fn orig-env opt-env2 params lo hi fuel start-ms explicit-bounds?)))]))

;; Sound bounded symbolic verification: NEVER treats 'fuel exhaustion as equivalent
;; to 'overflow or as verified. Both orig and opt must terminate within `fuel` AND
;; produce identical outcomes for every input in [lo, hi].
(define (verify-bounded orig-fn opt-fn orig-env opt-env params lo hi fuel start-ms explicit-bounds?)
  (clear-vc!)
  (define sym-args
    (for/list ([p (in-list params)])
      (define-symbolic* arg (bitvector 32))
      arg))
  (define lo-bv (bv32 lo))
  (define hi-bv (bv32 hi))
  (define o1 (eval-wasm-func orig-fn orig-env sym-args fuel))
  (define o2 (eval-wasm-func opt-fn opt-env sym-args fuel))
  ;; Strictly require BOTH orig and opt to terminate (not hit 'fuel) AND agree!
  (define sol
    (verify
     (begin
       (for ([a (in-list sym-args)])
         (assume (and (bvsge a lo-bv) (bvsle a hi-bv))))
       (assert (and (not (eq? (outcome-kind o1) 'fuel))
                    (not (eq? (outcome-kind o2) 'fuel))
                    (outcome-equal? o1 o2))))))
  (define elapsed (- (current-inexact-milliseconds) start-ms))
  (define dom-str
    (if (= (length params) 1)
        (format "[~a, ~a]" lo hi)
        (format "[~a, ~a]^~a" lo hi (length params))))
  (if (unsat? sol)
      (hash 'verified #t
            'status "unsat"
            'proofKind "bounded"
            'boundLo lo
            'boundHi hi
            'domain dom-str
            'method (format "Z3 SMT Bounded Symbolic Verification (~a, fuel=~a)" dom-str fuel)
            'solverMs elapsed
            'counterexample (json-null-val))
      (let* ([ce-vals (for/list ([a (in-list sym-args)]) (bitvector->integer (evaluate a sol)))]
             [ce-bvs  (map bv32 ce-vals)]
             [ce-o1   (eval-wasm-func orig-fn orig-env ce-bvs fuel)]
             [ce-o2   (eval-wasm-func opt-fn opt-env ce-bvs fuel)]
             [fuel-hit? (or (eq? (outcome-kind ce-o1) 'fuel)
                            (eq? (outcome-kind ce-o2) 'fuel))])
        (cond
          ;; If default bounds included negative inputs where orig legitimately diverges (hits fuel),
          ;; shrink honestly to [0, hi] instead of claiming equivalence on negative inputs!
          [(and fuel-hit? (not explicit-bounds?) (< lo 0) (>= hi 0))
           (verify-bounded orig-fn opt-fn orig-env opt-env params 0 hi fuel start-ms #t)]
          [fuel-hit?
           (hash 'verified #f
                 'status "unknown"
                 'proofKind "fuel-exceeded"
                 'boundLo lo
                 'boundHi hi
                 'domain dom-str
                 'method (format "Z3 SMT Bounded Symbolic Verification (~a, fuel=~a)" dom-str fuel)
                 'solverMs elapsed
                 'counterexample
                 (hash 'inputs ce-vals
                       'origOutcome (outcome->json-hash ce-o1)
                       'optOutcome (outcome->json-hash ce-o2)
                       'detail (format "Bounded fuel (~a) exhausted at inputs ~a: orig=~a, opt=~a (cannot prove equivalence on this domain)"
                                       fuel ce-vals (outcome->json-hash ce-o1) (outcome->json-hash ce-o2))))]
          [else
           (hash 'verified #f
                 'status "sat"
                 'proofKind "counterexample"
                 'boundLo lo
                 'boundHi hi
                 'domain dom-str
                 'method (format "Z3 SMT Bounded Symbolic Verification (~a, fuel=~a)" dom-str fuel)
                 'solverMs elapsed
                 'counterexample
                 (hash 'inputs ce-vals
                       'origOutcome (outcome->json-hash ce-o1)
                       'optOutcome (outcome->json-hash ce-o2)
                       'detail (format "Z3 counterexample at inputs ~a: orig=~a, opt=~a"
                                       ce-vals (outcome->json-hash ce-o1) (outcome->json-hash ce-o2))))]))))
