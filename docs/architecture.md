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

`windows <in.wasm>` and `optimize <in.wasm> <out.wasm> [--rules <file>]...` work on every function of any valid module, whatever else it uses. The core (`bridge/src/window.rs`) has no dependencies; `bridge/src/module.rs` only asks `wasmparser` where each operator starts and whether memory 0 is a 32-bit memory.

**What a window is.** A window is a run of code the lifter can turn into a dataflow DAG. Its meaning is exactly: the values it takes from the stack below it, the values it leaves there, the final value of each local it writes, and whether it traps. A window may contain:

- pure integer ops, `local.get/set/tee` on `i32`/`i64` locals, constants, `drop`, `select`, `nop`;
- **values produced by barriers.** A call result, a `global.get`, a float conversion: anything already on the stack when the window starts is an opaque input (`s0` is the top), typed by how the window uses it. So `call $f; i32.const 8; i32.mul` is optimized even though the call is not.
- **integer loads** from memory 0. There are no stores inside a window, so two equal loads are one value, and a load whose result is unused is still emitted because it can trap.
- **short pure `if`s.** If both arms are at most 8 pure ops and cannot trap, the `if` is lifted as `select`s over its results and the locals it writes, and the window continues through it.
- **branch-free `block`s**, whose `block`/`end` are no-ops.
- **counted loops** (below).

Everything else is a *barrier* whose bytes are never touched: stores, calls, globals, floats, SIMD, GC, exceptions, and any other control flow.

**Optimize.** Constant folding, then the rules in the `(rule name params lhs rhs)` format that `shen/rules.shen` exports and `rosette/certify-rules.rkt` certifies ([`rules/generic.sexpr`](../rules/generic.sexpr) is the checked-in export). Commutative operators match in either order. A value that only feeds `if`, `br_if` or `select` as a condition is simplified up to zero/non-zero (`x != 0` and `!!x` become `x`).

**Preserve traps.** Z3 certifies rules over plain variables, so a rule that drops a variable (`x & 0 -> 0`) only fires when the bound subexpression cannot trap, a trapping constant fold is left to trap at run time, and a division or load whose result is unused is still emitted (then dropped) unless it provably cannot trap.

**Differential test.** Each rewritten window is run against the original on 128 edge-biased inputs, with memory replaced by an arbitrary fixed function. A mismatch means an uncertified rule (or a bug); the window is left unchanged and a warning is printed.

**Lower and splice.** The DAG is stackified. Values that were on the stack on entry are consumed where they lie whenever the evaluation order allows it (commutative operands are reordered to help) and are moved to scratch locals otherwise. Shared subexpressions are held in the destination local where possible and otherwise in appended scratch locals. A window is replaced only if the new bytes are strictly smaller or it removed a loop; if converting an `if` did not pay, the window is re-scanned with the control flow kept. The whole module goes through `wasmparser::validate()` before it is written.

**Constant branches.** When the condition of an `if` or `br_if` folds to a constant, the branch goes: `if` becomes a `block` holding the live arm (so labels inside still resolve) and the dead arm is deleted; `br_if` becomes `br` or disappears.

**Memory between windows.** Along straight-line code the optimizer carries facts of the form "loading at `addr + offset` yields `v`", where `addr` and `v` are expressions over the current values of locals. A full-width `i32.store`/`i64.store` creates one; a load whose result is kept in a local creates one. A later load of the same slot is replaced by the value (store-to-load forwarding, redundant-load elimination). A store kills every fact except those with the *same* address expression and a disjoint byte range; a store through an address the optimizer cannot name, a call, any control flow, or anything else it does not recognize kills all of them; changing a local kills the facts that mention it. This is off for memory64 modules, and multi-memory accesses are barriers.

**Counted loops.** `loop body; br_if 0 end` and `block loop test; br_if 1; body; br 0 end end` are replaced by closed forms when:

- the body is pure, cannot trap, and reads no memory;
- one `i32` local steps by exactly +1 or -1 each iteration, and the test compares it (plus a constant) with a loop-invariant bound using `!=`, `<`/`>` in the direction of travel, or `<=`/`>=` against a constant (so the trip count is always finite and has a formula);
- every other local the body writes is one of: `a += g` / `a -= g` with `g` affine in the counter (`i32`) or loop-invariant (`i32`, `i64`); `a ^= g` with `g` invariant; or a temporary that is an affine function of the counter.

The sums are exact modulo 2^32, including a post-test loop that runs 2^32 times (`bridge/src/window_tests.rs` checks the algebra against 128-bit arithmetic at those edges). Before it is used, each summary is also checked by actually running the loop on small inputs. Anything outside this class (geometric or Fibonacci-style recurrences, steps other than 1, `i64` counters, an `i64` sum of a widened `i32` counter, loops with memory or calls) is left alone. This is deliberately narrower than the SMT synthesis in `rosette/shen-wasm/synth-smt.rkt`: it needs no solver and no bounded proof, so it can run on every loop of every module.

`windows` prints each window as expressions over its inputs, in the same expression syntax the rules use, so a window is a ready-made synthesis target for the Rosette and LLM layers:

```
(window (func 3) (bytes 10 20)
  (inputs (l0 i32) (s0 i32))
  (stack (i32 (i32-add s0 (i32-load 8 l0))))
  (locals (1 i32 (i32-xor l0 (i32-const -1))))
  (effects ))
```

### Learning rules: bridge + Rosette + Shen

A fixed rule list only knows what someone thought to write down. `scripts/learn.sh app.wasm ...` grows it from the code actually being compiled, with each layer doing the part it is good at:

| Step | Layer | What it does | Trusted? |
| --- | --- | --- | --- |
| Mine | bridge `targets` | Optimizes the corpus with every rule known so far and lists the expressions that are *still there*, abstracted to patterns over typed variables and ranked by frequency x size. | no |
| Search | bridge `propose` | Bottom-up enumeration of cheaper expressions (up to 2 operators), pruning terms that behave the same on 48 inputs and re-testing hits on 4,096. Fast, and good at algebra (`(x*7 + y) - x*6 -> x + y`). | no |
| Synthesize | `rosette/synth-rules.rkt` | For each shape `(op x ??)`, `(op ?? x)` and optionally `(op2 (op1 x ??) ??)`, asks Z3 for constants that make it equal to the target on all inputs (Rosette's exists-forall CEGIS). Finds constants no search would guess. | no |
| Prove | `rosette/certify-rules.rkt --keep-going` | Proves each candidate over full 32/64-bit bitvectors, traps included. Unsound or undecided candidates are dropped. | **yes** |
| Own | Shen (`shen/learned.shen`, `shen/learn.shen`) | The proven rules join the hand-written ones as one rule base. Shen type-checks every rule (both sides have the same Wasm type under the rule's parameters) and exports the whole base to the certifier and to egglog. | **yes** (types) |
| Apply | bridge `optimize --rules rules/generic.sexpr --rules rules/learned.sexpr` | Rewrites with trap preservation and a differential test per window, as above. | checked per window |

The loop repeats, because each round's rules expose new targets: `((a << 1) + a) * 8` becomes `(a * 3) << 3` after one round and `a * 24` after two. It stops when a round proves nothing new.

Only Z3 decides what is true. The search and the sketches can be as speculative as they like: a wrong candidate costs one solver call and is dropped.

**Testing.** `cargo test` runs the optimizer core against two reference interpreters: random straight-line programs (with values on the stack and loads), and random whole bodies mixing stores, calls, `if`s, blocks, constant branches and loops, each compared with its optimized form on result, memory and traps (`WASM_FUZZ_CASES=20000` for a longer run). `cargo test -- --ignored dump_fuzz_modules` plus `node fuzz/check.mjs` does the same through a real engine, which also validates every rewritten module.

**Not done yet:** rewriting across calls and through general control flow (merges, multi-block loops, `br_table`), stores inside windows, liveness (a dead `local.set` is kept), aliasing beyond "same base, disjoint offsets", parametric rules (`x * 2^k` needs one rule per `k`; learning adds the ones your code uses), float/SIMD rules, cost models other than byte size, and loop recurrences beyond the affine class above.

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
