#lang racket/base

(require rackunit
         rackunit/text-ui
         (only-in rosette bitvector->integer bv)
         "wasm-ir.rkt"
         "wasm-semantics.rkt"
         "verify-smt.rkt"
         "synth-smt.rkt")

;; ============================================================================
;; RackUnit Test Suite for Racket + Rosette (Z3 SMT) Wasm Superoptimizer
;; ============================================================================

(define EVEN-ODD-WAT #<<WAT
(func $even_3f_i32 (param $N_1 i32) (result eqref)
  (local $ov i32)
  local.get $N_1
  i32.eqz
  if (result eqref)
    global.get $g_true
  else
    local.get $N_1
    i32.const 1
    i32.sub
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
    return_call $odd_3f_i32
  end
)
(func $odd_3f_i32 (param $N_2 i32) (result eqref)
  (local $ov i32)
  local.get $N_2
  i32.eqz
  if (result eqref)
    global.get $g_false
  else
    local.get $N_2
    i32.const 1
    i32.sub
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
    return_call $even_3f_i32
  end
)
WAT
)

(define EVEN-OPT-VALID-WAT #<<WAT
(func $even_3f_i32 (param $N_1 i32) (result eqref)
  local.get $N_1
  i32.const 0
  i32.lt_s
  if
    throw $i31_overflow
  end
  local.get $N_1
  i32.const 1
  i32.and
  i32.eqz
  if (result eqref)
    global.get $g_true
  else
    global.get $g_false
  end
)
WAT
)

(define EVEN-OPT-BUGGY-WAT #<<WAT
(func $even_3f_i32 (param $N_1 i32) (result eqref)
  local.get $N_1
  i32.const 1
  i32.and
  i32.eqz
  if (result eqref)
    global.get $g_true
  else
    global.get $g_false
  end
)
WAT
)

(define TRAP-LOOP-WAT #<<WAT
(func $trap_2d_loop_i32 (param $N i32) (param $Acc i32) (result i32)
  (local $ov i32)
  (local $nextAcc i32)
  loop (result i32)
    local.get $N
    i32.eqz
    if (result i32)
      local.get $Acc
    else
      local.get $N
      i32.const 1
      i32.sub
      local.tee $ov
      i32.const 1
      i32.shl
      i32.const 1
      i32.shr_s
      local.get $ov
      i32.ne
      if
        throw $i31_overflow
      end
      local.get $ov
      local.set $N
      local.get $Acc
      i32.const 1
      i32.add
      local.tee $nextAcc
      i32.const 1
      i32.shl
      i32.const 1
      i32.shr_s
      local.get $nextAcc
      i32.ne
      if
        throw $i31_overflow
      end
      local.get $nextAcc
      local.set $Acc
      br 1
    end
  end
)
WAT
)

(define TRAP-LOOP-OPT-BUGGY-WAT #<<WAT
(func $trap_2d_loop_i32 (param $N i32) (param $Acc i32) (result i32)
  local.get $N
  i32.const 0
  i32.lt_s
  if
    throw $i31_overflow
  end
  local.get $Acc
  local.get $N
  i32.add
)
WAT
)

(define SUM-TO-WAT #<<WAT
(func $sum_2d_to_i32 (param $N i32) (param $Acc i32) (result i32)
  (local $ov i32)
  loop (result i32)
    local.get $N
    i32.const 1
    i32.lt_s
    if (result i32)
      local.get $Acc
    else
      local.get $Acc
      local.get $N
      i32.add
      local.tee $ov
      i32.const 1
      i32.shl
      i32.const 1
      i32.shr_s
      local.get $ov
      i32.ne
      if
        throw $i31_overflow
      end
      local.get $ov
      local.set $Acc
      local.get $N
      i32.const 1
      i32.sub
      local.set $N
      br 1
    end
  end
)
WAT
)

(define SUM-TO-OPT-BUGGY-WAT #<<WAT
(func $sum_2d_to_i32 (param $N i32) (param $Acc i32) (result i32)
  local.get $N
  i32.const 1
  i32.lt_s
  if
    local.get $Acc
    return
  end
  local.get $N
  local.get $N
  i32.const 1
  i32.add
  i32.mul
  i32.const 1
  i32.shr_s
  local.get $Acc
  i32.add
)
WAT
)

(define FIB-REC-WAT #<<WAT
(func $fib_i32 (param $N i32) (result i32)
  (local $ov i32)
  local.get $N
  i32.const 2
  i32.lt_s
  if (result i32)
    local.get $N
  else
    local.get $N
    i32.const 1
    i32.sub
    call $fib_i32
    local.get $N
    i32.const 2
    i32.sub
    call $fib_i32
    i32.add
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
  end
)
WAT
)

(define rosette-superopt-tests
  (test-suite
   "Racket + Rosette (Z3 SMT) Wasm Superoptimizer Tests"

   (test-case "Exact Wasm i32/i64 semantics: INT32_MIN / -1 traps while rem_s == 0, shifts masked"
     (define div-fn (parse-wat-function "(func $d (param $a i32) (param $b i32) (result i32)\n  local.get $a\n  local.get $b\n  i32.div_s\n)"))
     (define rem-fn (parse-wat-function "(func $r (param $a i32) (param $b i32) (result i32)\n  local.get $a\n  local.get $b\n  i32.rem_s\n)"))
     (define shl-fn (parse-wat-function "(func $s (param $a i32) (param $b i32) (result i32)\n  local.get $a\n  local.get $b\n  i32.shl\n)"))
     (define pop-fn (parse-wat-function "(func $p (param $a i32) (result i32)\n  local.get $a\n  i32.popcnt\n)"))
     (define ext-fn (parse-wat-function "(func $e (param $a i32) (result i32)\n  local.get $a\n  i64.extend_i32_s\n  i64.const 1\n  i64.add\n  i32.wrap_i64\n)"))
     (check-equal? (outcome-kind (eval-wasm-func div-fn (hash) (list (bv -2147483648 32) (bv -1 32)))) 'trap)
     (check-equal? (outcome-kind (eval-wasm-func div-fn (hash) (list (bv 10 32) (bv 0 32)))) 'trap)
     (define rem-min (eval-wasm-func rem-fn (hash) (list (bv -2147483648 32) (bv -1 32))))
     (check-equal? (outcome-kind rem-min) 'ok)
     (check-equal? (bitvector->integer (outcome-val rem-min)) 0)
     ;; Shift masking: 1 << 33 === 1 << 1 === 2
     (check-equal? (bitvector->integer (outcome-val (eval-wasm-func shl-fn (hash) (list (bv 1 32) (bv 33 32))))) 2)
     ;; popcnt(0b101101) = 4
     (check-equal? (bitvector->integer (outcome-val (eval-wasm-func pop-fn (hash) (list (bv #b101101 32))))) 4)
     ;; extend_i32_s + i64.add + wrap_i64 on -1 -> 0
     (check-equal? (bitvector->integer (outcome-val (eval-wasm-func ext-fn (hash) (list (bv -1 32))))) 0))

   (test-case "Z3 proves even?$i32 <-> O(1) parity with N < 0 -> throw $i31_overflow UNSAT (total over i31)"
     (define fns (parse-wat-module EVEN-ODD-WAT))
     (define env (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))
     (define even-orig (car fns))
     (define even-opt (parse-wat-function EVEN-OPT-VALID-WAT))
     (define res (verify-wasm-equivalence-smt even-orig even-opt #:env-fns env))
     (check-true (hash-ref res 'verified))
     (check-equal? (hash-ref res 'status) "unsat")
     (check-equal? (hash-ref res 'proofKind) "total"))

   (test-case "Z3 catches buggy even? missing negative guard via concrete counterexample"
     (define fns (parse-wat-module EVEN-ODD-WAT))
     (define env (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))
     (define even-orig (car fns))
     (define even-buggy (parse-wat-function EVEN-OPT-BUGGY-WAT))
     (define res (verify-wasm-equivalence-smt even-orig even-buggy #:env-fns env))
     (check-false (hash-ref res 'verified))
     (check-equal? (hash-ref res 'status) "sat")
     (define ce (hash-ref res 'counterexample))
     (check-true (< (car (hash-ref ce 'inputs)) 0)))

   (test-case "Z3 catches buggy trap-loop missing i31 overflow check near 2^30 - 1"
     (define orig (parse-wat-function TRAP-LOOP-WAT))
     (define buggy (parse-wat-function TRAP-LOOP-OPT-BUGGY-WAT))
     (define res (verify-wasm-equivalence-smt orig buggy))
     (check-false (hash-ref res 'verified))
     (check-equal? (hash-ref res 'status) "sat")
     (define ce (hash-ref res 'counterexample))
     (check-equal? (length (hash-ref ce 'inputs)) 2))

   (test-case "Z3 catches buggy sum-to missing i31 overflow check near 2^30 - 1"
     (define orig (parse-wat-function SUM-TO-WAT))
     (define buggy (parse-wat-function SUM-TO-OPT-BUGGY-WAT))
     (define res (verify-wasm-equivalence-smt orig buggy))
     (check-false (hash-ref res 'verified))
     (check-equal? (hash-ref res 'status) "sat"))

   (test-case "Offline Rosette synthesizes & Z3-proves O(1) parity rewrite"
     (define fns (parse-wat-module EVEN-ODD-WAT))
     (define env (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))
     (define syn (synthesize-wasm-smt (car fns) #:env-fns env #:sketch "parity"))
     (check-true (hash-ref syn 'ok))
     (check-true (hash-ref (hash-ref syn 'verification) 'verified))
     (check-equal? (hash-ref (hash-ref syn 'verification) 'proofKind) "total"))

   (test-case "Offline Rosette synthesizes & Z3-proves O(1) closed-form trap-loop and sum-to"
     (define trap-syn (synthesize-wasm-smt (parse-wat-function TRAP-LOOP-WAT) #:sketch "closed-form"))
     (check-true (hash-ref trap-syn 'ok))
     (check-true (hash-ref (hash-ref trap-syn 'verification) 'verified))
     (check-equal? (hash-ref (hash-ref trap-syn 'verification) 'proofKind) "total")

     (define sum-syn (synthesize-wasm-smt (parse-wat-function SUM-TO-WAT) #:sketch "closed-form"))
     (check-true (hash-ref sum-syn 'ok))
     (check-true (hash-ref (hash-ref sum-syn 'verification) 'verified))
     (check-equal? (hash-ref (hash-ref sum-syn 'verification) 'proofKind) "total"))

   (test-case "Offline Rosette peephole superoptimizer synthesizes x*2 -> x<<1 / x+x (total proof)"
     (define mul2 (parse-wat-function "(func $mul2 (param $x i32) (result i32)\n  local.get $x\n  i32.const 2\n  i32.mul\n)"))
     (define syn (synthesize-wasm-smt mul2 #:sketch "peephole"))
     (check-true (hash-ref syn 'ok))
     (check-true (hash-ref (hash-ref syn 'verification) 'verified))
     (check-equal? (hash-ref (hash-ref syn 'verification) 'proofKind) "total"))

    (test-case "Offline Rosette synthesizes iterative fib loop with honest bounded Z3 proof"
      (define fib-orig (parse-wat-function FIB-REC-WAT))
      (define syn (synthesize-wasm-smt fib-orig #:sketch "auto"))
      (check-true (hash-ref syn 'ok))
      (define ver (hash-ref syn 'verification))
      (check-true (hash-ref ver 'verified))
      (check-equal? (hash-ref ver 'proofKind) "bounded"))

    (test-case "Soundness: deceptive even? (breaks at N=10) is refused total proof and caught by Z3"
      (define deceptive-wat #<<WAT
(func $even_3f_i32 (param $N_1 i32) (result eqref)
  (local $ov i32)
  local.get $N_1
  i32.const 10
  i32.eq
  if
    global.get $g_false
    return
  end
  local.get $N_1
  i32.eqz
  if (result eqref)
    global.get $g_true
  else
    local.get $N_1
    i32.const 1
    i32.sub
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
    return_call $odd_3f_i32
  end
)
(func $odd_3f_i32 (param $N_2 i32) (result eqref)
  (local $ov i32)
  local.get $N_2
  i32.eqz
  if (result eqref)
    global.get $g_false
  else
    local.get $N_2
    i32.const 1
    i32.sub
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
    return_call $even_3f_i32
  end
)
WAT
      )
      (define fns (parse-wat-module deceptive-wat))
      (define env (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))
      (define even-bad (car fns))
      (check-false (detect-inductive-spec even-bad env))
      (define even-opt (parse-wat-function EVEN-OPT-VALID-WAT))
      (define res (verify-wasm-equivalence-smt even-bad even-opt #:env-fns env #:bound-lo 0 #:bound-hi 12 #:fuel 20))
      (check-false (hash-ref res 'verified))
      (check-equal? (hash-ref res 'status) "sat")
      (check-equal? (car (hash-ref (hash-ref res 'counterexample) 'inputs)) 10))

    (test-case "Soundness: deceptive mutual callee odd? (breaks at N=10) is refused total proof"
      (define deceptive-callee-wat #<<WAT
(func $even_3f_i32 (param $N_1 i32) (result eqref)
  (local $ov i32)
  local.get $N_1
  i32.eqz
  if (result eqref)
    global.get $g_true
  else
    local.get $N_1
    i32.const 1
    i32.sub
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
    return_call $odd_3f_i32
  end
)
(func $odd_3f_i32 (param $N_2 i32) (result eqref)
  (local $ov i32)
  local.get $N_2
  i32.const 10
  i32.eq
  if
    global.get $g_true
    return
  end
  local.get $N_2
  i32.eqz
  if (result eqref)
    global.get $g_false
  else
    local.get $N_2
    i32.const 1
    i32.sub
    local.tee $ov
    i32.const 1
    i32.shl
    i32.const 1
    i32.shr_s
    local.get $ov
    i32.ne
    if
      throw $i31_overflow
    end
    local.get $ov
    return_call $even_3f_i32
  end
)
WAT
      )
      (define fns (parse-wat-module deceptive-callee-wat))
      (define env (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))
      (check-false (detect-inductive-spec (car fns) env)))

    (test-case "Soundness: deceptive sum-to (breaks at N=10) is refused total proof"
      (define deceptive-sum-wat #<<WAT
(func $sum_2d_to_i32 (param $N i32) (param $Acc i32) (result i32)
  (local $ov i32)
  loop (result i32)
    local.get $N
    i32.const 10
    i32.eq
    if
      i32.const 999
      return
    end
    local.get $N
    i32.const 1
    i32.lt_s
    if (result i32)
      local.get $Acc
    else
      local.get $Acc
      local.get $N
      i32.add
      local.tee $ov
      i32.const 1
      i32.shl
      i32.const 1
      i32.shr_s
      local.get $ov
      i32.ne
      if
        throw $i31_overflow
      end
      local.get $ov
      local.set $Acc
      local.get $N
      i32.const 1
      i32.sub
      local.set $N
      br 1
    end
  end
)
WAT
      )
      (define bad-sum (parse-wat-function deceptive-sum-wat))
      (define env (hash (wasm-func-name bad-sum) bad-sum))
      (check-false (detect-inductive-spec bad-sum env)))

    (test-case "Soundness: bounded verification returns unknown/fuel-exceeded (never unsat) when fuel runs out"
      (define fns (parse-wat-module EVEN-ODD-WAT))
      (define env (for/hash ([f (in-list fns)]) (values (wasm-func-name f) f)))
      (define even-orig (car fns))
      (define even-opt (parse-wat-function EVEN-OPT-VALID-WAT))
      (define res (verify-wasm-equivalence-smt even-orig even-opt #:env-fns env #:bound-lo -2 #:bound-hi 2 #:fuel 4))
      (check-false (hash-ref res 'verified))
      (check-equal? (hash-ref res 'status) "unknown")
      (check-equal? (hash-ref res 'proofKind) "fuel-exceeded"))

    (test-case "Soundness: deceptive loop-carried extra local ($seen) is refused total proof"
      (define deceptive-loop-local-wat #<<WAT
(func $sum_to_seen_i32 (param $N i32) (param $Acc i32) (result i32)
  (local $seen i32)
  (local $ov i32)
  loop $self (result i32)
    local.get $seen
    i32.const 1
    i32.eq
    if
      i32.const 999
      return
    end
    local.get $N
    i32.const 1
    i32.lt_s
    if (result i32)
      local.get $Acc
    else
      i32.const 1
      local.set $seen
      local.get $Acc
      local.get $N
      i32.add
      local.tee $ov
      i32.const 1
      i32.shl
      i32.const 1
      i32.shr_s
      local.get $ov
      i32.ne
      if
        throw $i31_overflow
      end
      local.get $ov
      local.set $Acc
      local.get $N
      i32.const 1
      i32.sub
      local.set $N
      br 1
    end
  end
)
WAT
      )
      (define bad-loop (parse-wat-function deceptive-loop-local-wat))
      (define env (hash (wasm-func-name bad-loop) bad-loop))
      (check-false (detect-inductive-spec bad-loop env)))))

(define failures (run-tests rosette-superopt-tests))
(when (> failures 0)
  (exit 1))
