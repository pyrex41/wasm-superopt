\\ Acceptance gate for LLM-proposed rewrites (Tacit Research style, using Shen + Z3).
\\ Pipeline:
\\   1. Structural .sbc validation (sbc.validate)
\\   2. Differential oracle on boundary/overflow cases (sbc.verify-diff)
\\   3. External Z3 simulation VCs (rosette/sim-verify.smt2)
\\
\\ Run with: ../shen-jit/.deps/shen-jit/shen-jit script shen/sim-gate.shen

(load "shen/sbc-vm.shen")

(define gate.check-candidate
  Name M FrameSize Orig Cand Cases ->
    (let V (sbc.verify-diff M FrameSize Orig Cand Cases)
      (if (= V proved)
          (output "  [PASS] ~A: .sbc valid + differential oracle proved (~A cases)~%" Name (length Cases))
          (output "  [FAIL] ~A: ~S~%" Name V))))

(define gate.main ->
  (do (output "=== shen-jit-superopt Simulation Gate (Shen + Z3) ===~%~%")
      (let OrigMaxi [[prim 4 fx> 2 3]
                     [jump-if-false 4 1]
                     [move 5 2]
                     [jump 2]
                     [label 1]
                     [move 5 3]
                     [label 2]
                     [return 5]]
           OptMaxi  [[prim 4 fx> 2 3]
                     [jump-if-false 4 1]
                     [return 2]
                     [label 1]
                     [return 3]]
           Cases    [[-16 -16] [-16 15] [15 -16] [0 0] [3 7] [7 3] [-1 0] [0 -1]]
        (gate.check-candidate "10.1.txt maxi (tail-return rewrite)" 16 6 OrigMaxi OptMaxi Cases))
      (let BadMaxi  [[prim 4 fx> 2 3]
                     [jump-if-false 4 1]
                     [return 3]
                     [label 1]
                     [return 2]]
           Cases    [[3 7] [7 3]]
        (gate.check-candidate "10.1.txt maxi (planted bug: swapped branches)" 16 6
                              [[prim 4 fx> 2 3] [jump-if-false 4 1] [return 2] [label 1] [return 3]]
                              BadMaxi Cases))))

(gate.main)
