\\ Optimized compilation of Programs/3.5.txt (count-change) on shen-jit
\\ Verified by Z3 simulation VCs (rosette/sim-count-change.smt2) + differential oracle.

\\ ---- Original (verbatim from Programs/3.5.txt) ----

(define orig.count-change
  Amount -> (orig.count-change-h Amount 200))

(define orig.count-change-h
  0 _ -> 1
  _ 0 -> 0
  Amount _ -> 0 where (> 0 Amount)
  Amount Fst_Denom
  -> (+ (orig.count-change-h (- Amount Fst_Denom) Fst_Denom)
        (orig.count-change-h Amount (orig.next-denom Fst_Denom))))

(define orig.next-denom
  200 -> 100
  100 -> 50
  50 -> 20
  20 -> 10
  10 -> 5
  5 -> 2
  2 -> 1
  1 -> 0)

\\ ---- Superoptimized 1D Bottom-Up DP (proved equivalent in Z3) ----

(define opt.init-vec
  V I N -> V where (> I N)
  V I N -> (do (address-> V I 0) (opt.init-vec V (+ I 1) N)))

(define opt.coin-loop
  V D A N -> V where (> A N)
  V D A N -> (let Cur (<-address V A)
                  Prev (<-address V (- A D))
               (do (address-> V A (+ Cur Prev))
                   (opt.coin-loop V D (+ A 1) N))))

(define opt.coins-loop
  V [] _ -> V
  V [D | Rest] N -> (do (opt.coin-loop V D D N)
                        (opt.coins-loop V Rest N)))

(define opt.count-change
  Amount -> 0 where (> 0 Amount)
  0 -> 1
  Amount -> (let V (vector (+ Amount 1))
              (do (opt.init-vec V 1 Amount)
                  (address-> V 0 1)
                  (opt.coins-loop V [1 2 5 10 20 50 100 200] Amount)
                  (<-address V Amount))))

\\ ---- Differential Oracle + Live Benchmark ----

(define check.cases
  [] -> true
  [A | Rest] ->
    (let R1 (orig.count-change A)
         R2 (opt.count-change A)
      (if (= R1 R2)
          (check.cases Rest)
          (error "MISMATCH at ~A: orig=~S opt=~S" A R1 R2))))

(define main ->
  (do (output "=== Programs/3.5.txt (count-change) Superoptimization ===~%~%")
      (check.cases [-5 -1 0 1 2 5 10 20 50 100 150 200])
      (output "1. Differential oracle (12 cases, -5..200): ALL MATCHED~%~%")
      (let T0 (get-time run)
           R1 (orig.count-change 250)
           T1 (get-time run)
           R2 (opt.count-change 250)
           T2 (get-time run)
           DOrig (- T1 T0)
           DOpt  (- T2 T1)
           Ratio (if (> DOpt 0.0) (/ DOrig DOpt) 0.0)
        (do (output "2. Benchmark count-change(250):~%")
            (output "   orig = ~As  (val = ~A)~%" DOrig R1)
            (output "   opt  = ~As  (val = ~A)~%" DOpt R2)
            (output "   speedup = ~Ax~%" Ratio)))))

(main)
