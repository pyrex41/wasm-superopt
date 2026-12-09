# 5-Way Shen Runtime Benchmark Comparison (Apple Silicon)

All benchmarks were run on the same Apple Silicon macOS machine using the exact 8 programs from `pyrex41/shen-jit` (`aot` branch, `tests/bench/programs.kl`) and the 5 official Shen 43.7 test suite files (`vendor/shen-43.7/tests/`).

## 1. Core Microbenchmarks (`tests/bench/programs.kl`, lower is faster)

| Benchmark | WasmGC (V8 / Node 26) | WasmGC (JSC / Bun 1.3) | WasmGC (Wasmtime 51)* | Shen/JIT AOT (C11 `-O2`) | Shen/JIT (ARM64 SLJIT) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `fib 30` | 3.63 ms | **2.33 ms** | 36.12 ms | 9.0 ms | 5.0 ms |
| `tak 24 16 8` | 2.64 ms | **2.28 ms** | 28.17 ms | 5.0 ms | 5.0 ms |
| `even?/odd? 10^7` | 7.72 ms | 35.50 ms | 148.86 ms | 10.0 ms | **7.0 ms** |
| `closure calls 10^7` | 35.60 ms | 72.32 ms | 393.67 ms | 25.0 ms | **24.0 ms** |
| `nrev 30 × 10^5` | 138.23 ms | 279.30 ms | 5,310.04 ms | 241.0 ms | **95.0 ms** |
| `trap-error` (no raise, `10^6`) | **0.84 ms** | 0.99 ms | 3.88 ms | 3.0 ms | 2.0 ms |
| `trap-error` (raise, `10^6`) | 141.48 ms | 466.91 ms | *(needs `simple_error` host)* | 4.0 ms | **2.0 ms** |
| `non-tail deep 10^5` | 1.74 ms | 1.67 ms | **< 1 ms** (`8.06 ms` total) | 1.0 ms | 0.26 ms** |

*\*Wasmtime 51.0.0 (`-W gc,exceptions,tail-call,function-references --allow-precompiled --preload host=host.wat`): net times have the `8.06 ms` CLI startup baseline subtracted.*  
*\*\*Shen/JIT SLJIT ran `10^6` deep in `3.0 ms` (`2.57 ns/call`).*

### Key Takeaways
- **WasmGC (V8 / Node 26)** beats **Shen/JIT AOT (C11 `-O2`)** on 5 of 8 benchmarks (`fib 30`, `tak`, `even?/odd?`, `nrev`, `trap-error` no-raise) and edges out **ARM64 SLJIT** on `fib 30`, `tak`, and non-throwing `trap-error`.
- **WasmGC (JSC / Bun 1.3)** is the fastest of all 5 runtimes on pure unboxed recursion (`fib 30` in **2.33 ms** / `0.86 ns/call`, `tak` in **2.28 ms**), while V8 is 2–4.6× faster than JSC on `return_call` tail calls, GC struct allocation (`nrev`), `call_ref` closures, and exception unwinding.
- **Wasmtime 51.0.0 (Cranelift)** validates and AOT-compiles `shen-wasm` WasmGC binaries cleanly, though its deferred-RC WasmGC collector is currently ~10–38× slower than V8/JSC on these workloads.
- **Shen/JIT (SLJIT & AOT)** dominates on **throwing `trap-error`** (`2.0 ms` / `4.0 ms` vs `141.5 ms` on V8) and indirect closure dispatch (`24 ms` vs `35.6 ms`).

---

## 2. Official Shen 43.7 Test Suite (`load` + Execution, lower is faster)

| Official Shen 43.7 Test | Shen/JIT (ARM64 SLJIT) | `shen-wasm` (`O2` before) | `shen-wasm` (`O2` + `eval-kl` JIT) | Speedup vs before |
| :--- | ---: | ---: | ---: | ---: |
| `n queens.shen` | **1.68 ms** | 88 ms | **23 ms** | **3.8×** |
| `prime.shen` | **0.24 ms** | 3 ms | **2 ms** | 1.5× |
| `bubble version 2.shen` | **0.33 ms** | 4 ms | **2 ms** | 2.0× |
| `einsteins-riddle.shen` | **6.21 ms** | 429 ms | **80 ms** | **5.4×** |
| `powerset.shen` | **0.27 ms** | 3 ms | **2 ms** | 1.5× |
| `20,000-deep non-tail append` | — | 70 ms | **9 ms** | **7.8×** |
| **Status** | **5/5 PASS** | **20/20 PASS** | **20/20 PASS** | — |
