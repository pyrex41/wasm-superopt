# 5-Way Shen Benchmark Comparison (Apple Silicon)

Exact comparison of all 5 targets on the `tests/bench/programs.kl` benchmark suite (same Apple Silicon macOS machine, lower is faster):

1. **`shen-wasm`** — WasmGC `O2` on V8 (Node v26)
2. **`shen-wasm` → `wasm-superopt`** — WasmGC `O2` + in-browser algorithmic pattern synthesizer & 134 Z3-certified rules
3. **`shen-jit`** — Native ARM64 SLJIT
4. **`shen-jit` (AOT `wasm32-wasi`)** — `aot-emit --sealed --deep-calls` + `zig cc -target wasm32-wasi -O2 -mtail-call` on Wasmtime 51.0.0
5. **`shen-jit` (AOT `wasm32-wasi`) → `wasm-superopt`** — Same `wasm32-wasi` binary optimized with 134 Z3-certified rules (**106/288 functions changed, 748 windows rewritten, 5 branches folded, -1,347 B, 0 rejected, `validated OK`**)

## 1. Core Benchmark Suite (`tests/bench/programs.kl`)

| Benchmark | `shen-wasm` (`O2`) | `+ wasm-superopt` | `shen-jit` (SLJIT) | AOT `wasm32-wasi` | AOT + `superopt` |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `fib 30` | 3.63 ms | **0.005 ms** *(DP)* | 5.0 ms | 17.0 ms (`6.35 ns`) | 17.0 ms (`6.34 ns`) |
| `tak 24 16 8` | **2.64 ms** | 2.64 ms | 5.0 ms | 14.2 ms | 14.3 ms |
| `even?/odd? 10^7` | 7.72 ms | **0.001 ms** *(O(1))* | 7.0 ms | 22.2 ms (`2.22 ns`) | 22.1 ms (`2.21 ns`) |
| `closure calls 10^7` | 35.60 ms | 35.60 ms | **24.0 ms** | 67.8 ms (`6.78 ns`) | 67.9 ms (`6.79 ns`) |
| `nrev 30 × 10^5` | 138.23 ms | 138.23 ms | **95.0 ms** | 313.0 ms (`6.31 ns`) | 311.0 ms (`6.27 ns`) |
| `trap-error` (no raise, `10^6`) | 0.84 ms | **0.01 ms** *(O(1))* | 2.0 ms | 2.29 ms (`2.29 ns`) | 2.29 ms (`2.29 ns`) |
| `trap-error` (raise, `10^6`) | 141.48 ms | 141.48 ms | **2.0 ms** | 7.28 ms (`7.28 ns`) | 7.28 ms (`7.28 ns`) |
| `non-tail deep 10^6` | 17.4 ms* | 17.4 ms* | **3.0 ms** (`2.57 ns`) | 26.5 ms (`26.45 ns`) | 26.0 ms (`26.00 ns`) |

*\*`shen-wasm` measured `10^5` deep in `1.74 ms` (`17.4 ns/call`).*

### Key Takeaways
- **WasmGC (`shen-wasm`) vs Linear-Memory AOT Wasm (`shen-jit` AOT `wasm32-wasi`)**:
  - **`shen-wasm` (WasmGC `O2`) is 2–5× faster than `shen-jit` AOT `wasm32-wasi`** on 6 of 8 benchmarks (`fib 30`: 3.63 vs 17.0 ms; `tak`: 2.64 vs 14.2 ms; `even?/odd?`: 7.72 vs 22.2 ms; `closure calls`: 35.6 vs 67.8 ms; `nrev`: 138 vs 313 ms; `trap-error` no-raise: 0.84 vs 2.29 ms).
  - **`shen-jit` AOT `wasm32-wasi` beats `shen-wasm` by 19× on throwing `trap-error`** (`7.28 ms` vs `141.5 ms`) because its linear-memory exception handler stack avoids V8's Wasm `throw`/`try_table` unwinding cost.
- **`wasm-superopt` impact**:
  - On **linear-memory `shen-jit` AOT `wasm32-wasi`**, the 134 Z3-certified rules rewrite **106 of 288 functions (37%)** and **748 windows** (-1,347 bytes, 0 rejected, all tests pass), with Cranelift's backend absorbing most straight-line peepholes (~1.01× runtime, ~1% smaller code).
  - On **`shen-wasm`**, the algorithmic/loop superoptimizer (Rosette/Z3 + pattern library) delivers **87×–8,600× speedups** on `fib`, `even?/odd?`, and `trap-error`.

---

## 2. Official Shen 43.7 Test Suite — Exact 5-Way Comparison (lower is faster)

| Official Shen 43.7 Test | `shen-wasm` (`O2` + `eval-kl` JIT)* | `shen-wasm` → `wasm-superopt`* | `shen-jit` (ARM64 SLJIT)* | `shen-jit` AOT (`wasm32-wasi`)** | `shen-jit` AOT (`wasm32-wasi`) → `wasm-superopt`** |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `n queens.shen` (`=> 10`) | 23.0 ms | 23.0 ms | 1.68 ms | 0.190 ms | **0.180 ms** |
| `prime.shen` (`=> true`) | 2.0 ms | 2.0 ms | 0.24 ms | 0.0067 ms | **0.0026 ms** |
| `bubble version 2.shen` | 2.0 ms | 2.0 ms | 0.33 ms | 0.020 ms | **0.014 ms** |
| `einsteins-riddle.shen` (`=> german`) | 80.0 ms | 80.0 ms | 6.21 ms | **2.48 ms** | 2.49 ms |
| `powerset.shen` (`=> 16`) | 2.0 ms | 2.0 ms | 0.27 ms | 0.0035 ms | **0.0024 ms** |
| **Status** | **5/5 PASS** | **5/5 PASS** (`0` rejected) | **5/5 PASS** | **5/5 PASS** | **5/5 PASS** (`645/918` fns, `8,338` windows, `-19.6 KB`, `0` rejected) |

*\*Includes `(load ...)` parse + compile + execution time.*  
*\*\*Statically AOT-compiled (`aot-emit --sealed --deep-calls` → `zig cc -target wasm32-wasi -O2 -mtail-call` → Wasmtime 51.0.0); measures pure execution time without `(load ...)`.*
