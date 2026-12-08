# Architecture *(Experimental)*

> **Status:** Experimental research prototype.

`wasm-superopt` is organized as a multi-tier hybrid superoptimizer where every rewrite is gated by formal validation before emission.

## 1. Rust Binary Bridge (`bridge/`)

- **Crate**: `wasm-sexpr-bridge` (`wasmparser` + `wasm-encoder`).
- **Commands**:
  - `extract <in.wasm>`: Parses a `.wasm` binary and emits canonical S-expressions for pure `i32`/`i64` functions.
  - `patch <in.wasm> <func_idx> <body.sexpr> <out.wasm>`: Replaces the target function body, re-encodes the module, and runs `wasmparser::validate()` before writing `<out.wasm>`.
- **Current Limitation**: `extract` and `patch` (whole-function mode) target pure straight-line / `if`-`else` `i32`/`i64` functions without extra local declarations. The window optimizer below has no such restriction.

### Window optimizer (any module)

`windows <in.wasm>` and `optimize <in.wasm> <out.wasm> [--rules <file>]...` work on every function of any valid module, whatever else it uses. The core (`bridge/src/window.rs`) has no dependencies; `bridge/src/module.rs` only asks `wasmparser` where each operator starts.

1. **Scan.** An operator that is not a pure integer op, `local.get/set/tee` on an `i32`/`i64` local, a constant, `drop`, `select` or `nop` is a *barrier* and its bytes are never touched: memory, calls, globals, floats, SIMD, GC, exceptions, and all control flow. So is an op that needs a stack value produced before the window. The runs in between are *windows*.
2. **Lift.** The stack machine is abstractly interpreted into a hash-consed dataflow DAG. A window means exactly: the values it leaves on the stack, the final value of each local it writes, and whether it traps. Stack shuffling through locals disappears at this point.
3. **Optimize.** Constant folding, then the rules in the `(rule name params lhs rhs)` format that `shen/rules.shen` exports and `rosette/certify-rules.rkt` certifies ([`rules/generic.sexpr`](../rules/generic.sexpr) is the checked-in export). Commutative operators match in either order.
4. **Preserve traps.** Z3 certifies rules over plain variables, so a rule that drops a variable (`x & 0 -> 0`) only fires when the bound subexpression cannot trap, a trapping constant fold is left to trap at run time, and a division whose result is unused is still emitted (then dropped) unless its divisor is a safe constant.
5. **Differential test.** Each rewritten window is run against the original on 128 edge-biased inputs. A mismatch means an uncertified rule (or a bug); the window is left unchanged and a warning is printed.
6. **Lower and splice.** The DAG is stackified, with shared subexpressions held in the destination local where possible and otherwise in appended scratch locals. A window is replaced only if the new bytes are strictly smaller, and the whole module goes through `wasmparser::validate()` before it is written.

`windows` prints each window as expressions over its inputs, in the same expression syntax the rules use, so a window is a ready-made synthesis target for the Rosette and LLM layers:

```
(window (func 3) (bytes 10 20)
  (inputs (l0 i32))
  (stack (i32 l0))
  (locals (1 i32 (i32-xor l0 (i32-const -1))))
  (effects ))
```

The intended loop is offline rule synthesis: dump windows from a corpus, synthesize a cheaper right-hand side for the common ones, add it to `shen/rules.shen`, certify, and every module benefits at `optimize` time in milliseconds.

**Not done yet:** rewriting across barriers (needs alias analysis for memory and effect summaries for calls), liveness (a dead `local.set` is kept), parametric rules (`x * 2^k` needs one rule per `k`), float/SIMD rules, and cost models other than byte size.

## 2. Shen T* Stack Types & Rules (`shen/`)

- Powered by latest [`tizoc/shen-jit`](https://github.com/tizoc/shen-jit) (pinned in `flake.nix` and invoked via `scripts/run-shen.sh`).
- `shen/wasm-types.shen`: Sequent-calculus (`tc +`) operand-stack effect invariants (`stack-effect`).
- `shen/rules.shen`: Declarative rewrite rules + exporters to Rosette S-expressions (for build-time Z3 certification) and `egglog` (for equality saturation).
- `shen/driver.shen`: Fixpoint peephole driver over flat stack-machine instruction lists.

## 3. Rosette + Z3 SMT Engine (`rosette/`)

### Generic 32/64-bit Profile (`rosette/*.rkt`)
- `rosette/wasm-semantics.rkt`: Pure 32/64-bit Wasm bitvector semantics for the whole integer instruction set (arithmetic, comparisons, rotates, bit counts, conversions, sign extension, `select`), with exact `div`/`rem` trap semantics and masked shift counts.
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
