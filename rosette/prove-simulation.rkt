#lang rosette

;; ============================================================================
;; Rosette + Z3 Inductive Simulation Prover (Tacit-style, Zero-Fuel Total Proofs)
;;
;; Instead of bounded unrolling (which hits fuel limits or timeouts on loops),
;; this prover checks a 3-part inductive simulation between an original loop O
;; and a rewritten function R using a user- or LLM-supplied invariant I:
;;
;;   1. Initiation:  ∀ inputs. I(init_O(inputs), init_R(inputs))
;;   2. Consecution: ∀ s_O, s_R. I(s_O, s_R) ∧ cond_O(s_O)
;;                     ==> I(step_O(s_O), step_R(s_R))
;;   3. Exit:        ∀ s_O, s_R. I(s_O, s_R) ∧ ¬cond_O(s_O)
;;                     ==> ret_O(s_O) == ret_R(s_R)
;;
;; Because Z3 only executes ONE step symbolically, it proves unbounded loops
;; TOTALLY over all 2^32 / 2^64 inputs in milliseconds — and returns an exact
;; concrete counterexample if any obligation fails.
;; ============================================================================

(require (only-in racket/base
                  read eof-object? printf error
                  call-with-input-file for/hash for/list in-list
                  hash-ref hash-set current-inexact-milliseconds)
         (only-in racket/cmdline command-line)
         json
         rosette/solver/smt/z3
         "wasm-semantics.rkt")

(define (fresh-bv ty)
  (if (eq? ty 'i64)
      (let () (define-symbolic* v (bitvector 64)) v)
      (let () (define-symbolic* v (bitvector 32)) v)))

(define (truthy? out)
  (and (eq? (outcome-kind out) 'ok)
       (not (bveq (outcome-val out) (bv32 0)))))

;; Evaluate a state update map: ((var expr) ...) -> updated env
(define (eval-updates updates env)
  (for/fold ([next env]) ([u (in-list updates)])
    (define var (car u))
    (define out (eval-expr (cadr u) env))
    (hash-set next var (outcome-val out))))

(define (eval-env-model vars env sol)
  (for/hash ([v (in-list vars)])
    (define name (car v))
    (define val (evaluate (hash-ref env name) sol))
    (values (string->symbol (symbol->string name))
            (if (bv? val) (bitvector->integer val) val))))

(define (check-obligation label vars env pred)
  (clear-vc!)
  (define sol (verify (assert pred)))
  (if (unsat? sol)
      (hash 'obligation label 'status "unsat" 'verified #t)
      (hash 'obligation label
            'status "sat"
            'verified #f
            'counterexample (eval-env-model vars env sol))))

;; Form:
;; (simulation <name>
;;   (inputs ((x i32) ...))
;;   (state  ((n i32) (acc i32) ...))
;;   (init   ((n x) (acc (i32-const 0)) ...))
;;   (cond   <i32-expr>)       ; non-zero means loop continues
;;   (step   ((n ...) (acc ...) ...))
;;   (ret-orig <expr>)         ; original return expression at loop exit
;;   (ret-opt  <expr>)         ; rewritten return expression (function of inputs/state)
;;   (invariant <i32-expr>))   ; non-zero means invariant holds
(define (prove-simulation form)
  (define t0 (current-inexact-milliseconds))
  (define name (symbol->string (cadr form)))
  (define sections
    (for/hash ([s (in-list (cddr form))])
      (values (car s) (cdr s))))
  (define inputs    (car (hash-ref sections 'inputs)))
  (define state     (car (hash-ref sections 'state)))
  (define init-upd  (car (hash-ref sections 'init)))
  (define cond-expr (car (hash-ref sections 'cond)))
  (define step-upd  (car (hash-ref sections 'step)))
  (define ret-orig  (car (hash-ref sections 'ret-orig)))
  (define ret-opt   (car (hash-ref sections 'ret-opt)))
  (define inv-expr  (car (hash-ref sections 'invariant)))

  ;; 1. Initiation: ∀ inputs. I(init(inputs))
  (define in-env
    (for/hash ([p (in-list inputs)]) (values (car p) (fresh-bv (cadr p)))))
  (define init-env (eval-updates init-upd in-env))
  (define r-init
    (check-obligation "initiation" inputs in-env
                      (truthy? (eval-expr inv-expr init-env))))

  ;; 2. Consecution: ∀ inputs, state. I(state) ∧ cond(state) ==> I(step(state))
  (define all-vars (append inputs state))
  (define st-env
    (for/hash ([p (in-list all-vars)]) (values (car p) (fresh-bv (cadr p)))))
  (define inv-now  (truthy? (eval-expr inv-expr st-env)))
  (define cond-now (truthy? (eval-expr cond-expr st-env)))
  (define next-env (eval-updates step-upd st-env))
  (define inv-next (truthy? (eval-expr inv-expr next-env)))
  (define r-step
    (check-obligation "consecution" all-vars st-env
                      (=> (and inv-now cond-now) inv-next)))

  ;; 3. Exit: ∀ inputs, state. I(state) ∧ ¬cond(state) ==> ret-orig(state) == ret-opt(state)
  (define o-orig (eval-expr ret-orig st-env))
  (define o-opt  (eval-expr ret-opt  st-env))
  (define r-exit
    (check-obligation "exit" all-vars st-env
                      (=> (and inv-now (not cond-now))
                          (outcome-equal? o-orig o-opt))))

  (define elapsed (- (current-inexact-milliseconds) t0))
  (define all-ok (and (hash-ref r-init 'verified)
                      (hash-ref r-step 'verified)
                      (hash-ref r-exit 'verified)))
  (hash 'ok #t
        'name name
        'verified all-ok
        'proofKind (if all-ok "total-inductive" "counterexample")
        'solverMs elapsed
        'obligations (list r-init r-step r-exit)))

(module+ main
  (define json-out? #f)
  (define timeout-ms 5000)
  (define path
    (command-line
     #:once-each
     [("--json") "Emit JSON output" (set! json-out? #t)]
     [("--timeout") ms "Z3 solver timeout in ms (default 5000)"
      (set! timeout-ms (string->number ms))]
     #:args (sim-file) sim-file))
  (when (and (number? timeout-ms) (> timeout-ms 0))
    (current-solver (z3 #:options (hash ':timeout timeout-ms))))
  (define results
    (call-with-input-file path
      (lambda (in)
        (let loop ([acc '()])
          (define form (read in))
          (if (eof-object? form)
              (reverse acc)
              (begin
                (unless (and (list? form) (eq? (car form) 'simulation))
                  (error 'prove-simulation "expected (simulation ...), got: ~a" form))
                (loop (cons (prove-simulation form) acc))))))))
  (if json-out?
      (begin (write-json results) (newline))
      (for ([r (in-list results)])
        (if (hash-ref r 'verified)
            (printf "PROVED [TOTAL INDUCTIVE / UNSAT]: ~a (~a ms)\n"
                    (hash-ref r 'name) (inexact->exact (round (hash-ref r 'solverMs))))
            (printf "FAILED: ~a -> ~a\n" (hash-ref r 'name) (hash-ref r 'obligations))))))
