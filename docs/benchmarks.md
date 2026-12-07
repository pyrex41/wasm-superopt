# Benchmarks & Findings *(Experimental)*

> **Status:** Experimental measurements from early tire-kicking on Node.js v26 (V8 TurboFan, Apple Silicon).

## Measured Speedups (Original vs. Superoptimized `.wasm`)

All binaries were validated with `WebAssembly.validate()`, warmed up in V8, and checked for identical outputs:

| Benchmark | Transformation | Z3 SMT Proof | Orig (ms/call) | Superopt (ms/call) | Speedup | Bytes (Orig → Opt) |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| `is_even(2M)` | 2M countdown loop → O(1) bitmask | `UNSAT` (bounded, 241 ms) | `0.629522` | `0.000008` | **74,176.0×** | `72 → 52` (-28%) |
| `fib(24)` | Recursive `fib` → 4-reg iterative loop | `TIMEOUT` (bounded >10 s) | `0.121379` | `0.000011` | **10,650.8×** | `61 → 88` (+44%) |
| `sum_to(45000)` | 45K-iter loop → O(1) `i64` closed form | `UNSAT` (bounded, 400 ms) | `0.016432` | `0.000007` | **2,240.9×** | `72 → 60` (-17%) |
| `popcount(x)` | 32-iter bit loop → single `i32.popcnt` | `UNKNOWN` (fuel-exceeded, 41 ms) | `0.000018` | `0.000009` | **2.1×** | `76 → 38` (-50%) |
| `arith_peephole(x)` | `((x*8)+0)^((x-x)+(x*4))` → `(x<<3)^(x<<2)` | `UNSAT` (total, 20 ms) | `0.000020` | `0.000020` | **1.0×** | `55 → 46` (-16%) |

## Key Takeaways

1. **Algorithmic & loop-collapsing rewrites dominate runtime wins**: V8 TurboFan cannot discover O(1) closed forms (`sum_to`, `is_even`) or recursive-to-iterative register loops (`fib`), yielding **2,200× to 74,000×** speedups.
2. **Hardware instruction recognition (`popcount`)**: Collapsing a 32-iteration bit loop into a single `i32.popcnt` yields a **2.1×** speedup and cuts binary size in half.
3. **Straight-line algebraic peepholes (`arith_peephole`)**: Z3 proves total 32-bit equivalence in ~20 ms and `wasm-sexpr-bridge` shrinks the `.wasm` binary by **16%**, but V8 TurboFan already performs strength reduction and constant folding at JIT time (runtime is `1.0×` on V8, though smaller on the wire and faster on baseline/interpreter runtimes).
4. **Current Z3 proof limitations**: Bounded symbolic execution times out on unmemoized doubly-recursive `fib` beyond small bounds and hits the default loop fuel limit on 32-iteration `popcount`. Inductive/invariant-based proofs and higher-fuel bounded checks are active areas for improvement.
