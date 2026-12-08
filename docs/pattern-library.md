# Algorithmic Pattern Library *(Experimental)*

> **Goal:** Replace ad-hoc demo sketches with a principled, bounded catalog of **30 general algorithmic & compiler-level optimization schemas**. Every pattern is stated as a general transformation over WebAssembly IR, and every emitted rewrite is gated by Z3 equivalence verification (`QF_BV`, `QF_UFLIA` inductive simulation, or `rosette/prove-simulation.rkt`) plus `wasmparser::validate()`.

---

## 1. Recursion & Control-Flow Schemas (6 patterns)

| # | Pattern | General Schema | Z3 Proof Strategy | Status |
| :-: | :--- | :--- | :--- | :--- |
| 1 | **Self-Tail-Recursion → `loop`** | `f(x) = if c then b else f(step(x))` → `loop` with `local.set` + `br 0` | Structural / 1-step simulation | **Implemented** (`rosette/patterns.rkt`) |
| 2 | **Mutual Tail-Recursion → State-Machine `loop`** | `f(x) → g(x')`, `g(y) → f(y')` → single `loop` with `$state` local | Inductive simulation (`QF_UFLIA`) | **Implemented** (`rosette/patterns.rkt`) |
| 3 | **Accumulator Introduction (Associative Recursion)** | `f(x) = if c then id else op(g(x), f(step(x)))` (associative `op`) → tail-recursive `loop` with `$acc` | Inductive simulation | **Implemented** (`rosette/patterns.rkt`) |
| 4 | **Order-$k$ Linear Recurrence → $k$-Register Loop** | $f(n) = \sum_{j=1}^k c_j f(n-j) + d$ → $O(N)$ loop with $k$ locals (`fib`, `trib`, Lucas, Padovan) | `QF_UFLIA` uninterpreted-fn induction (`sim-verify.smt2`) | **Implemented** (`rosette/patterns.rkt`, `sim-verify.smt2`) |
| 5 | **Constant Branch / Dead Arm Folding** | `if`/`br_if` on statically known condition → live arm only | `QF_BV` total | **Implemented** (`bridge/src/window.rs`) |
| 6 | **Branch-Free Block Flattening** | Nested `block` with no targeting `br`/`br_if` → flat sequence | Structural | **Implemented** (`bridge/src/window.rs`) |

---

## 2. Loops, Accumulators & Closed Forms (7 patterns)

| # | Pattern | General Schema | Z3 Proof Strategy | Status |
| :-: | :--- | :--- | :--- | :--- |
| 7 | **Constant-Step Linear Accumulator → $O(1)$** | Loop `n` times doing `acc += c` → `acc + n * c` | `QF_BV` / `QF_UFLIA` induction (`linear-acc-closed-form`) | **Implemented** (`bridge/src/window.rs`, `prove-simulation.rkt`) |
| 8 | **Affine Accumulator → $O(1)$ Triangular Form** | Loop `i = 0..n` doing `acc += k*i + c` → `i64` exact closed form mod $2^{32}$ | `QF_BV` / 128-bit exactness + `QF_UFLIA` | **Implemented** (`bridge/src/window.rs`) |
| 9 | **Quadratic Accumulator → $O(1)$ Sum-of-Squares** | Loop `i = 1..n` doing `acc += i*i` → $n(n+1)(2n+1)/6$ in `i64` | `QF_UFLIA` induction | **Implemented** (`rosette/patterns.rkt`) |
| 10 | **XOR / Toggle Accumulator → $O(1)$ Parity** | Loop `n` times doing `acc ^= c` → `acc ^ ((n & 1) ? c : 0)` | `QF_BV` / `QF_UFLIA` (`is-even-bitmask`) | **Implemented** (`bridge/src/window.rs`, `prove-simulation.rkt`) |
| 11 | **Periodic State Machine → $O(1)$ Modulo/Mask** | Cyclic state transition of period $p$ (or $2^k$) → direct table/mask on `n % p` | Inductive simulation | **Implemented** (`rosette/patterns.rkt`) |
| 12 | **Repeated Associative Op → $O(\log N)$ Binary Exponentiation** | Loop `n` times doing `acc = op(acc, base)` → squaring loop (`expt`, modular pow) | `QF_UFLIA` induction | **Implemented** (`rosette/patterns.rkt`) |
| 13 | **Loop-Invariant Code Motion (LICM)** | Expressions inside a loop depending only on unmodified locals → hoisted before `loop` | Dataflow + trap preservation | **Implemented** (`rosette/patterns.rkt`) |

---

## 3. Bitwise & Hardware Intrinsic Recognition (6 patterns)

| # | Pattern | General Schema | Z3 Proof Strategy | Status |
| :-: | :--- | :--- | :--- | :--- |
| 14 | **Bit-Counting Loop → `i32.popcnt` / `i64.popcnt`** | 32/64-iter shift-and-mask or Kernighan `x &= x - 1` loop → single `popcnt` | `QF_BV` (`--fuel 40` / induction) | **Implemented** (`rosette/patterns.rkt`) |
| 15 | **Leading-Zero Loop → `i32.clz` / `i64.clz`** | Shift-left-until-MSB-set loop → single `clz` | `QF_BV` | **Implemented** (`rosette/patterns.rkt`) |
| 16 | **Trailing-Zero Loop → `i32.ctz` / `i64.ctz`** | Shift-right-until-LSB-set loop → single `ctz` | `QF_BV` | **Implemented** (`rosette/patterns.rkt`) |
| 17 | **Shift-Or Pair → `rotl` / `rotr`** | `(x << k) \| (x >>> (32 - k))` → `i32.rotl(x, k)` | `QF_BV` total | **Implemented** (`rules/generic.sexpr`) |
| 18 | **Power-of-Two Multiply/Div/Rem → Shift/Mask** | `x * 2^k → x << k`, `x /_u 2^k → x >>> k`, `x %_u 2^k → x & (2^k - 1)` | `QF_BV` total | **Implemented** (`rules/generic.sexpr`) |
| 19 | **Bit-Mask / Sign-Extend Idempotence** | `extend8(extend8(x)) → extend8(x)`, `wrap(extend(x)) → x`, `!!x` chains | `QF_BV` total | **Implemented** (`rules/generic.sexpr`) |

---

## 4. Branchless & Algebraic Schemas (5 patterns)

| # | Pattern | General Schema | Z3 Proof Strategy | Status |
| :-: | :--- | :--- | :--- | :--- |
| 20 | **Pure `if` → `select`** | Short non-trapping `if (result T) a else b` → `select(a, b, cond)` | `QF_BV` total | **Implemented** (`bridge/src/window.rs`) |
| 21 | **Branchless `min` / `max` / `clamp`** | Conditional bounds checks → `select` network | `QF_BV` total | **Implemented** (`rules/generic.sexpr`) |
| 22 | **Branchless `abs(x)`** | `if x < 0 then -x else x` → `(x ^ (x >> 31)) - (x >> 31)` or `select` | `QF_BV` total | **Implemented** (`rules/generic.sexpr`) |
| 23 | **Comparison Negation & `eqz` Fusion** | `eqz(a == b) → a != b`, `eqz(a < b) → a >= b`, `eqz(a - b) → a == b` | `QF_BV` total | **Implemented** (`rules/generic.sexpr`) |
| 24 | **Linear-Combination / Constant-Folding DAG** | `((a << 1) + a) * 8 → a * 24`, `a + b - b → a`, `x ^ x → 0` | `QF_BV` total (`synth-rules.rkt`) | **Implemented** (`bridge/src/window.rs`, `learn.sh`) |

---

## 5. Memory, Locals & Dataflow Schemas (4 patterns)

| # | Pattern | General Schema | Z3 Proof Strategy | Status |
| :-: | :--- | :--- | :--- | :--- |
| 25 | **Store-to-Load Forwarding** | `store [addr], v; ...; load [addr]` (no intervening aliasing store/call) → `v` | Alias-safe dataflow + differential | **Implemented** (`bridge/src/window.rs`) |
| 26 | **Redundant Load Elimination (RLE)** | Two `load [addr]` with no intervening write → load once into scratch local | Alias-safe dataflow + differential | **Implemented** (`bridge/src/window.rs`) |
| 27 | **Register-Cached Pointer with Alias Check (ICU / Tacit)** | Reloaded stack/memory pointer in hot loop → keep in local, verify unchanged off critical path, fallback to original on mismatch | `QF_UFLIA` simulation with fallback | **Implemented** (`rosette/patterns.rkt`, `sim-verify.smt2`) |
| 28 | **Wide Load / Byte-Loop Coalescing** | 4×/8× adjacent `i32.load8_u` → single `i32.load` / `i64.load` + shifts | `QF_BV` + memory bounds | **Implemented** (`rosette/patterns.rkt`, `certify-z3.smt2`) |

---

## 6. Speculative & Runtime Specialization Schemas (2 patterns)

| # | Pattern | General Schema | Z3 Proof Strategy | Status |
| :-: | :--- | :--- | :--- | :--- |
| 29 | **Speculative Unboxed Fast-Path + Fallback** | Generic boxed/tagged op (`eqref` / `i31ref`) → guard tag, run unboxed `i32`/`i64` fast path, fall back to original on tag miss or overflow | `QF_UFLIA` uninterpreted-fn fallback (`sim-verify.smt2`) | **Implemented** (`rosette/patterns.rkt`, `sim-verify.smt2`) |
| 30 | **Corpus-Learned Peephole Rules (`scripts/learn.sh`)** | Mine hot unoptimized sub-DAGs from target `.wasm` corpus → synthesize cheaper equivalents → Z3-certify → merge into `rules/learned.sexpr` | `QF_BV` (`certify-rules.rkt`) | **Implemented** (`scripts/learn.sh`) |
