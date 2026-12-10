# 5-Way Shen Benchmark Comparison (Apple Silicon)

Fresh apples-to-apples comparison of all 5 targets on the `tests/bench/programs.kl` benchmark suite and the Official Shen 43.7 Test Suite (same Apple Silicon macOS machine, Node v26 V8 WasmGC, Wasmtime 51.0.0, lower is faster):

1. **`shen-wasm`** — WasmGC `O2` on V8 (Node v26, with in-place TRMC & zero-throw `trap-error`)
2. **`shen-wasm` → `wasm-superopt`** — WasmGC `O2` + `wasm-sexpr-bridge` (134 Z3-certified rules)
3. **`shen-jit`** — Native ARM64 SLJIT (`perf/trmc-prolog-opt`)
4. **`shen-jit` (AOT `wasm32-wasi`)** — `aot-emit --sealed --deep-calls` + `zig cc -target wasm32-wasi -O2 -mtail-call` on Wasmtime 51.0.0
5. **`shen-jit` (AOT `wasm32-wasi`) → `wasm-superopt`** — Same `wasm32-wasi` binary optimized with 134 Z3-certified rules (**106/288 functions changed, 748 windows rewritten, 5 branches folded, -1,347 B, 0 rejected, `validated OK`**)

## 1. Core Benchmark Suite (`tests/bench/programs.kl`)

| Benchmark | `shen-wasm` (`O2`) | `+ wasm-superopt` (bridge) | `shen-jit` (SLJIT) | AOT `wasm32-wasi` | AOT + `superopt` |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `fib 30` | **4.46 ms** | **4.46 ms** | 7.0 ms (`2.48 ns`) | 22.0 ms (`8.06 ns`) | 22.0 ms (`8.04 ns`) |
| `tak 24 16 8` | **3.36 ms** | **3.35 ms** | 6.0 ms (`6.38 ms`) | 18.0 ms (`17.92 ms`) | 18.0 ms (`17.92 ms`) |
| `even?/odd? 10^7` | **5.62 ms** | 5.64 ms | 10.0 ms (`0.96 ns`) | 28.0 ms (`2.82 ns`) | 28.0 ms (`2.82 ns`) |
| `closure calls 10^7` | 36.92 ms | 36.90 ms | **31.0 ms** (`3.10 ns`) | 86.0 ms (`8.61 ns`) | 86.0 ms (`8.61 ns`) |
| `nrev 30 × 10^5` | **96.09 ms** | **96.01 ms** | 133.0 ms (`2.68 ns`) | 396.0 ms (`7.98 ns`) | 396.0 ms (`7.99 ns`) |
| `trap-error` (no raise, `10^6`) | **1.09 ms** | **1.09 ms** | 2.0 ms (`2.05 ns`) | 3.0 ms (`2.88 ns`) | 3.0 ms (`2.87 ns`) |
| `trap-error` (raise, `10^6`) | 3.99 ms | 4.04 ms | **2.0 ms** (`2.05 ns`) | 9.0 ms (`9.22 ns`) | 9.0 ms (`9.26 ns`) |
| `non-tail deep 10^6` | 21.76 ms\* | 19.82 ms\* | **3.0 ms** (`3.27 ns`) | 33.0 ms (`32.67 ns`) | 32.0 ms (`32.42 ns`) |

*\*`shen-wasm` measured `10^5` deep in `2.176 ms` (`O2`) / `1.982 ms` (`+ wasm-superopt`), scaled ×10 (`21.76 ns/call` / `19.82 ns/call`). Warmed-up 2nd-run timings reported for `shen-jit` SLJIT and AOT `wasm32-wasi`.*

### Key Takeaways
- **`shen-wasm` (WasmGC `O2`) vs `shen-jit` (ARM64 SLJIT)**:
  - `shen-wasm` beats native ARM64 SLJIT on **5 of 8** core benchmarks (`fib 30`: 4.46 vs 7.0 ms; `tak`: 3.36 vs 6.0 ms; `even?/odd?`: 5.62 vs 10.0 ms; `nrev`: 96.1 vs 133.0 ms; `trap-error` no-raise: 1.09 vs 2.0 ms).
  - With lexical zero-throw `trap-error (simple-error ...)` lowering, `shen-wasm` `trap-error` (raise, `10^6`) dropped from `141.5 ms` to **`3.99 ms`** (faster than AOT `wasm32-wasi`'s `9.0 ms`, and within 2× of native SLJIT's `2.0 ms`).
  - `shen-jit` SLJIT remains fastest on `closure calls` (`31.0 ms`), `trap-error` raise (`2.0 ms`), and `non-tail deep` (`3.0 ms`).
- **WasmGC (`shen-wasm`) vs Linear-Memory AOT Wasm (`shen-jit` AOT `wasm32-wasi`)**:
  - `shen-wasm` (`O2`) is **1.5–5.3× faster than `shen-jit` AOT `wasm32-wasi` on all 8 of 8** core benchmarks.
- **`wasm-superopt` impact**:
  - On `shen-jit` AOT `wasm32-wasi`, the 134 Z3-certified rules rewrite **106 of 288 functions (37%)** and **748 windows** (`-1,347 B`, `0` rejected, `validated OK`).

---

## 2. Official Shen 43.7 Selected 5-Program Subset — Exact 5-Way Comparison (lower is faster)

*(5 standalone programs from `vendor/shen-43.7/tests/` compiled ahead-of-time for sealed `wasm32-wasi` AOT comparison.)*

| Official Shen 43.7 Test | `shen-wasm` (`O2` AOT / dynamic `load`) | `shen-wasm` → `wasm-superopt` (`O2` AOT / dynamic `load`) | `shen-jit` (ARM64 SLJIT, `load` + run) | `shen-jit` AOT (`wasm32-wasi`) | `shen-jit` AOT (`wasm32-wasi`) → `wasm-superopt` |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `n queens.shen` (`=> 10`) | 0.489 ms / 116.5 ms | 0.348 ms / 95.5 ms | 2.47 ms | 0.221 ms | **0.220 ms** |
| `prime.shen` (`=> true`) | 0.0186 ms / 7.97 ms | 0.0141 ms / 7.21 ms | 0.276 ms | 0.0032 ms | **0.0031 ms** |
| `bubble version 2.shen` | 0.0062 ms / 10.28 ms | **0.0045 ms** / 9.59 ms | 0.361 ms | 0.0130 ms | 0.0155 ms |
| `einsteins-riddle.shen` (`=> german`) | 8.53 ms / 346.2 ms | 6.37 ms / 275.8 ms | 5.72 ms | **3.02 ms** | **3.02 ms** |
| `powerset.shen` (`=> 16`) | **0.0023 ms** / 7.89 ms | 0.0024 ms / 6.18 ms | 0.267 ms | 0.0024 ms | 0.0032 ms |
| **Status** | **5/5 PASS** | **5/5 PASS** (`9/5,623` AOT fns & `2/26,644` stage2 fns rewritten, `0` rejected, `validated OK`) | **5/5 PASS** | **5/5 PASS** | **5/5 PASS** (`645/918` fns, `8,338` windows, `-19.6 KB`, `0` rejected) |

---

## 3. Full Official Shen 43.7 Kernel Test Suite (`runme.shen` — 154/154 + Regressions)

Runs `vendor/shen-43.7/tests/runme.shen` end-to-end (`harness.shen`, all 154 assertions in `kerneltests.shen`, `regressions/factoriser-cond.shen`, and `regressions/long-forms.shen`). Sealed `wasm32-wasi` AOT binaries do not support dynamic `load` of arbitrary `.shen` files, so this compares the full dynamic runtimes:

| Target | Boot | `runme.shen` Total | Result |
| :--- | ---: | ---: | :--- |
| **`shen-jit` (ARM64 SLJIT)** | — | **0.256 s** | **154/154 PASS (100%) + regressions** |
| **`shen-wasm` (`stage2` WasmGC, optimized)** | 25.3 ms (9.7 ms warm) | **2.01 s** (**1.74 s** warm) | **154/154 PASS (100%) + regressions** *(down from 7.78 s — 3.9–4.5× faster)* |
