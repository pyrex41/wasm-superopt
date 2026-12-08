# SBC Target (`tizoc/shen-jit`)

First-class target support for [`tizoc/shen-jit`](https://github.com/tizoc/shen-jit) SBC (Shen Bytecode), folded in from `shen-jit-superopt`.

- `rosette/sbc-semantics.rkt` — Rosette symbolic semantics for SBC instructions.
- `rosette/synth-sbc.rkt` — Rosette superoptimizer / synthesizer for SBC sequences.
- `rosette/sim-count-change.smt2` — Z3 `QF_UFLIA` simulation proof for memoized `count-change`.
- `shen/sbc-vm.shen` — Reference SBC bytecode interpreter in Shen.
- `shen/opt-count-change.shen` — SBC optimization pass for `count-change`.
- `shen/sim-gate.shen` — Shen simulation-gate driver.

Shared verification (`rosette/sim-verify.smt2`, `rosette/certify-z3.smt2`), pattern library (`rosette/patterns.rkt`), and LLM CEGIS (`llm/`) live at the root of `wasm-superopt`.
