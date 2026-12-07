# wasm-superopt

Standalone hybrid WebAssembly superoptimizer combining:

1. **Rust Binary Bridge (`bridge/`)**: Single-IR `.wasm <-> S-expr` extractor and validated patcher (`wasmparser` + `wasm-encoder`).
2. **Shen T* Stack Invariants & Rule Engine (`shen/`)**: Powered by latest [`tizoc/shen-jit`](https://github.com/tizoc/shen-jit) via `flake.nix` and `scripts/run-shen.sh`. Defines static Wasm stack-effect types (`tc +`), declarative rewrite rules, and exporters for both Z3 build-time certification and `egglog` equality saturation.
3. **Unified Rosette + Z3 SMT Engine (`rosette/`)**:
   - **Generic 32/64-bit Wasm**:
     - `rosette/certify-rules.rkt`: Build-time Z3 certifier for `shen/rules.shen` over full 32/64-bit bitvectors.
     - `rosette/superopt.rkt`: Generic 32-bit peephole synthesizer.
   - **`pyrex41/shen-wasm` Profile (`rosette/shen-wasm/`)**:
     - Full Wasm 3.0 + `i31ref` (`[-2^30, 2^30 - 1]`) + `$i31_overflow` + `$shen_err` + `try_table` semantics (`wasm-ir.rkt`, `wasm-semantics.rkt`).
     - Total & bounded Z3 equivalence verifier (`verify-smt.rkt`) and offline Rosette sketch synthesizer (`synth-smt.rkt`: `auto`, `parity`, `closed-form`, `peephole`, `fib-loop`).
     - Drop-in JSON/WAT CLI (`cli.rkt`) and RackUnit test suite (`tests.rkt`).
4. **Standalone LLM CEGIS Superoptimizer (`llm/`)**:
   - Gemini-backed Counterexample-Guided Inductive Synthesis loop supporting both `--profile generic` and `--profile shen-wasm`, gated by Z3 SMT verification (`rosette/shen-wasm/cli.rkt`).

## Quick Start

```bash
nix develop

# 1. Build the Rust .wasm <-> S-expr bridge
(cd bridge && cargo build --release)

# 2. Run Shen rules/types with latest shen-jit
./scripts/run-shen.sh

# 3. Certify generic rules in Z3 or run the full shen-wasm Rosette test suite
racket rosette/certify-rules.rkt rules.sexpr
racket rosette/shen-wasm/tests.rkt

# 4. Run offline Rosette synthesis or LLM CEGIS
racket rosette/shen-wasm/cli.rkt synthesize --orig func.wat --sketch auto --json
(cd llm && npm install && npm run cli -- cegis --profile shen-wasm --stdin < request.json)
```
