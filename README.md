# wasm-superopt *(Experimental)*

> **Experimental:** `wasm-superopt` is an experimental research prototype exploring hybrid WebAssembly superoptimization (Rust `.wasm <-> S-expr` bridge + Shen T* rules on `shen-jit` + Rosette/Z3 SMT verification & synthesis + Gemini LLM CEGIS). Interfaces, supported instruction subsets, and proof bounds are actively evolving.

## Architecture

`wasm-superopt` separates **proposal generation** from **formal soundness verification** across four modular layers:

1. **Rust Binary Bridge & Browser Wasm32 Engine ([`bridge/`](bridge/))**: `.wasm <-> S-expr` extractor, validated binary patcher (`wasmparser` + `wasm-encoder`), and **window optimizer for arbitrary modules** (`windows` / `optimize`) using **134 Z3-certified rewrite rules** ([`rules/generic.sexpr`](rules/generic.sexpr)) alongside hand-written passes backed by differential testing and unit tests (see [Trusted Base & Verification Boundaries](#trusted-base--verification-boundaries)). Compiles both as a native CLI (`wasm-sexpr-bridge`) and as a `wasm32-unknown-unknown` browser package (`--features wasm` + `wasm-bindgen`), powering zero-server in-browser superoptimization on [`pyrex41.github.io/shen-wasm`](https://pyrex41.github.io/shen-wasm/). See [`docs/architecture.md`](docs/architecture.md#window-optimizer-any-module).
2. **Shen T* Stack Invariants & Rule Engine ([`shen/`](shen/))**: Powered by latest [`tizoc/shen-jit`](https://github.com/tizoc/shen-jit) via [`flake.nix`](flake.nix) and [`scripts/run-shen.sh`](scripts/run-shen.sh). Defines static Wasm stack-effect types (`tc +`), declarative rewrite rules, and exporters for Z3 build-time certification and `egglog` equality saturation.
3. **Unified Rosette + Z3 SMT Engine ([`rosette/`](rosette/))**:
   - **Generic 32/64-bit Wasm & 30-Pattern Library**:
     - [`rosette/certify-rules.rkt`](rosette/certify-rules.rkt): Build-time Z3 certifier for `rules/generic.sexpr` (**134/134 `UNSAT`** over full 32/64-bit bitvectors).
     - [`rosette/patterns.rkt`](rosette/patterns.rkt): 15 self-tested general algorithmic synthesis schemas backing the 30-pattern library ([`docs/pattern-library.md`](docs/pattern-library.md)).
     - [`rosette/prove-simulation.rkt`](rosette/prove-simulation.rkt), [`rosette/sim-verify.smt2`](rosette/sim-verify.smt2), [`rosette/certify-z3.smt2`](rosette/certify-z3.smt2): Unbounded inductive simulation proofs (`QF_UFLIA` & `QF_BV`) proving loop/recursive transformations over all inputs.
     - [`rosette/synth-rules.rkt`](rosette/synth-rules.rkt): Solver-backed rule synthesis for expressions mined from real modules (see [`scripts/learn.sh`](scripts/learn.sh)).
   - **`pyrex41/shen-wasm` Profile ([`rosette/shen-wasm/`](rosette/shen-wasm/))**:
     - Full Wasm 3.0 + `i31ref` (`[-2^30, 2^30 - 1]`) + `$i31_overflow` + `$shen_err` + `try_table` semantics.
     - Total & bounded Z3 equivalence verifier (`verify-smt.rkt`) and offline Rosette sketch synthesizer (`synth-smt.rkt`: `auto`, `parity`, `closed-form`, `peephole`, `fib-loop`).
     - Drop-in JSON/WAT CLI (`cli.rkt`) and RackUnit test suite (`tests.rkt`).
4. **Standalone LLM CEGIS Superoptimizer ([`llm/`](llm/))**:
   - Gemini-backed (`gemini-3.5-flash-lite` default) Counterexample-Guided Inductive Synthesis loop & batch harness (`batch.ts`), always gated by authoritative Rosette + Z3 equivalence verification against the actual original/candidate Wasm IR (any LLM-supplied `smt2Proof` or `simulationProof` is recorded as advisory only and never grants `verified: true`).
5. **First-Class `tizoc/shen-jit` SBC Target ([`targets/sbc/`](targets/sbc/))**:
   - Symbolic semantics, Rosette synthesizer, and Z3 `QF_UFLIA` simulation proofs for Shen Bytecode (SBC), consolidated from `shen-jit-superopt`.

See [`docs/architecture.md`](docs/architecture.md), [`docs/pattern-library.md`](docs/pattern-library.md), and [`docs/benchmarks.md`](docs/benchmarks.md) for details.

## Trusted Base & Verification Boundaries

To avoid overclaiming what is formally proved vs. empirically tested:

- **Formally Z3-certified**:
  - The 134 algebraic/bitwise rewrite rules in [`rules/generic.sexpr`](rules/generic.sexpr) (`rosette/certify-rules.rkt`, 134/134 `UNSAT` over full 32/64-bit bitvectors).
  - Rules learned via [`scripts/learn.sh`](scripts/learn.sh) (only appended after Z3 certification).
  - Candidates verified by `rosette/shen-wasm/verify-smt.rkt` (returns explicit `total` vs. `bounded` vs. `unknown`/`sat`).
- **Hand-written & backed by differential simulation / unit tests (NOT formally proved)**:
  - Counted-loop closed-form summarization in `bridge/src/window.rs` (checked on 96 random test vectors capped at 4,096 iterations per loop).
  - Window differential checks (128 test vectors per rewritten window), store-to-load forwarding, and `wasmparser::Validator` re-validation.
  - Acyclic e-graph (`bridge/src/aegraph.rs` CSE, array forwarding, escape analysis/SRA) and WasmGC peephole/dominator pass (`bridge/src/wasmgc.rs`).

## Quick Start

```bash
nix develop

# 1. Build the Rust .wasm <-> S-expr bridge (native CLI + browser wasm32 package)
(cd bridge && cargo build --release)
(cd bridge && cargo build --lib --release --target wasm32-unknown-unknown --features wasm && \
  wasm-bindgen --target web --out-dir pkg target/wasm32-unknown-unknown/release/wasm_sexpr_bridge.wasm)

# 2. Run Shen rules/types with latest shen-jit
./scripts/run-shen.sh

# 3. Certify generic rules in Z3 or run the full shen-wasm Rosette test suite
racket rosette/certify-rules.rkt rules/generic.sexpr
racket rosette/shen-wasm/tests.rkt

# 4. Run offline Rosette synthesis or LLM CEGIS
racket rosette/shen-wasm/cli.rkt synthesize --orig func.wat --sketch auto --json
(cd llm && npm install && npm run cli -- cegis --profile shen-wasm --stdin < request.json)

# 5. Optimize any .wasm module with the certified rules (output is re-validated)
./bridge/target/release/wasm-sexpr-bridge optimize app.wasm app.opt.wasm \
  --rules rules/generic.sexpr --rules rules/learned.sexpr

# 6. Learn new rules from your own code: the bridge mines what the rules leave
#    behind, the bridge and Rosette synthesize cheaper equivalents, Z3 proves
#    them, Shen type-checks and owns the rule base. Then run step 5 again.
./scripts/learn.sh app.wasm
```

## Experimental V8 WebAssembly Benchmarks

Measured on Node.js v26 (V8 TurboFan), warmed up with adaptive batching and exact output verification. Rows are separated by Z3 proof status.

### Z3-Verified Rewrites

| Benchmark | Transformation | Z3 SMT Proof | Orig (ms/call) | Superopt (ms/call) | Speedup | Bytes |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| `is_even(2M)` | 2M countdown loop → O(1) bitmask | `UNSAT` (bounded, 241 ms) | `0.629522` | `0.000008` | **74,176.0×**\* | `72 → 52` |
| `sum_to(45000)` | 45K-iter loop → O(1) `i64` closed form | `UNSAT` (bounded, 400 ms) | `0.016432` | `0.000007` | **2,240.9×**\* | `72 → 60` |
| `arith_peephole(x)` | Algebraic strength reduction (bridge-patched) | `UNSAT` (total, 20 ms) | `0.000020` | `0.000020` | **1.0×** | `55 → 46` |

\* *Note: `is_even(2M)` and `sum_to(45000)` compare an $O(n)$ loop against an $O(1)$ closed form, so the speedup ratio scales linearly with the benchmark input size (`2,000,000` and `45,000`).*

### Unproven / Differential-Only Rewrites (No Z3 Proof)

| Benchmark | Transformation | Z3 SMT Status | Orig (ms/call) | Superopt (ms/call) | Speedup | Bytes |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: |
| `fib(24)` | Recursive `fib` → 4-reg iterative loop | `TIMEOUT` (bounded >10 s; differential-only) | `0.121379` | `0.000011` | **10,650.8×** | `61 → 88` |
| `popcount(x)` | 32-iter bit loop → single `i32.popcnt` | `UNKNOWN` (fuel-exceeded, 41 ms; differential-only) | `0.000018` | `0.000009` | **2.1×** | `76 → 38` |

See [`docs/benchmarks.md`](docs/benchmarks.md) for analysis of why algorithmic/loop rewrites yield massive speedups while straight-line peepholes primarily reduce binary size on V8.
