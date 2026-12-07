# Architecture *(Experimental)*

> **Status:** Experimental research prototype.

`wasm-superopt` is organized as a multi-tier hybrid superoptimizer where every rewrite is gated by formal validation before emission.

## 1. Rust Binary Bridge (`bridge/`)

- **Crate**: `wasm-sexpr-bridge` (`wasmparser` + `wasm-encoder`).
- **Commands**:
  - `extract <in.wasm>`: Parses a `.wasm` binary and emits canonical S-expressions for pure `i32`/`i64` functions.
  - `patch <in.wasm> <func_idx> <body.sexpr> <out.wasm>`: Replaces the target function body, re-encodes the module, and runs `wasmparser::validate()` before writing `<out.wasm>`.
- **Current Limitation**: `extract` and `patch` currently target pure straight-line / `if`-`else` `i32`/`i64` functions without extra local declarations; multi-local loop patching is planned.

## 2. Shen T* Stack Types & Rules (`shen/`)

- Powered by latest [`tizoc/shen-jit`](https://github.com/tizoc/shen-jit) (pinned in `flake.nix` and invoked via `scripts/run-shen.sh`).
- `shen/wasm-types.shen`: Sequent-calculus (`tc +`) operand-stack effect invariants (`stack-effect`).
- `shen/rules.shen`: Declarative rewrite rules + exporters to Rosette S-expressions (for build-time Z3 certification) and `egglog` (for equality saturation).
- `shen/driver.shen`: Fixpoint peephole driver over flat stack-machine instruction lists.

## 3. Rosette + Z3 SMT Engine (`rosette/`)

### Generic 32/64-bit Profile (`rosette/*.rkt`)
- `rosette/wasm-semantics.rkt`: Pure 32/64-bit Wasm bitvector semantics (no `i31ref` restriction, exact `div_s`/`rem_s` trap semantics, masked shift counts).
- `rosette/certify-rules.rkt`: Build-time Z3 certifier proving every exported Shen rule is `UNSAT` over full 32/64-bit bitvectors.
- `rosette/superopt.rkt`: Generic 32-bit 1-op peephole synthesizer.

### `pyrex41/shen-wasm` Profile (`rosette/shen-wasm/*.rkt`)
- Drop-in compatible with `pyrex41/shen-wasm`'s `tools/rosette-superopt/` CLI (`--stdin --json`).
- Models `i31ref` (`[-2^30, 2^30 - 1]`), `$i31_overflow`, `$shen_err`, `try_table`, and `$g_true`/`$g_false`/`$g_nil`.
- Supports `verify`, `synthesize` (`auto`, `parity`, `closed-form`, `peephole`, `fib-loop`), and `cegis` subcommands.

## 4. Standalone LLM CEGIS (`llm/`)

- TypeScript/Node CLI & library (`@google/genai`) implementing Counterexample-Guided Inductive Synthesis:
  1. Proposes a rewritten Wasm body + structured proof obligations (`domain`, `invariant`, `overflowPreservation`, `steps`).
  2. Verifies the proposal via `rosette/shen-wasm/cli.rkt verify --stdin --json`.
  3. Feeds exact Z3 counterexamples back into the next repair round (up to `maxRounds`).
- Supports `--profile generic` and `--profile shen-wasm`.
