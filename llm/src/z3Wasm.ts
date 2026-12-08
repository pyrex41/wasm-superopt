/**
 * Browser-side Z3 Wasm (Layer 2.5) Bitvector Equivalence Verifier
 *
 * Lazy-loads z3-solver's Wasm build from `${z3BaseUrl}z3-built.js` on demand
 * and encodes straight-line / branching flat Wasm 3.0 i32/i64 instructions into
 * Z3 bitvector formulas over either the 31-bit signed i31ref domain [-2^30, 2^30 - 1]
 * (shen-wasm profile) or the full 32-bit signed domain (generic profile).
 */

export interface BrowserSmtVerificationResult {
  verified: boolean;
  status: 'unsat' | 'sat' | 'unknown' | 'unavailable' | 'error';
  proofKind: 'total' | 'bounded' | 'counterexample' | 'fuel-exceeded' | 'unavailable';
  domain?: string;
  boundLo?: number;
  boundHi?: number;
  method?: string;
  solverMs?: number;
  counterexample?: {
    inputs: number[];
    origOutcome: { kind: string; value: unknown };
    optOutcome: { kind: string; value: unknown };
    detail: string;
  } | null;
  error?: string;
}

const I31_MIN = -1073741824;
const I31_MAX = 1073741823;

// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Z3Any = any;

let z3InitPromise: Promise<Z3Any> | null = null;

function loadScriptOnce(src: string): Promise<void> {
  return new Promise((resolve, reject) => {
    const existing = document.querySelector(`script[data-z3-src="${src}"]`);
    if (existing) {
      resolve();
      return;
    }
    const script = document.createElement('script');
    script.src = src;
    script.async = true;
    script.dataset.z3Src = src;
    script.onload = () => resolve();
    script.onerror = () => reject(new Error(`Failed to load Z3 Wasm script from ${src}`));
    document.head.appendChild(script);
  });
}

export async function loadZ3Wasm(z3BaseUrl = '/z3/'): Promise<Z3Any> {
  if (typeof window === 'undefined') {
    throw new Error('Z3 Wasm is only available in the browser.');
  }
  if (!window.crossOriginIsolated && typeof SharedArrayBuffer === 'undefined') {
    throw new Error(
      'SharedArrayBuffer is unavailable (reload once after coi-serviceworker activates to enable Z3 Wasm).'
    );
  }
  if (!z3InitPromise) {
    z3InitPromise = (async () => {
      const base = z3BaseUrl.replace(/\/?$/, '/');
      if (typeof (globalThis as Record<string, unknown>).initZ3 !== 'function') {
        await loadScriptOnce(`${base}z3-built.js`);
      }
      // eslint-disable-next-line @typescript-eslint/ban-ts-comment
      // @ts-ignore z3-solver is an optional browser peer dependency
      const mod = await import('z3-solver');
      return mod.init({
        locateFile: (file: string) => `${base}${file}`,
      });
    })().catch((err) => {
      z3InitPromise = null;
      throw err;
    });
  }
  return z3InitPromise;
}

interface SymState {
  stack: Z3Any[];
  locals: Map<string, Z3Any>;
  overflow: Z3Any;
  returned: Z3Any;
  retVal: Z3Any | null;
}

function cloneState(s: SymState): SymState {
  return {
    stack: [...s.stack],
    locals: new Map(s.locals),
    overflow: s.overflow,
    returned: s.returned,
    retVal: s.retVal,
  };
}

function symbolizeInstructions(
  ctx: Z3Any,
  instructions: string[],
  paramNames: string[],
  paramExprs: Z3Any[],
  extraLocals: Array<{ name: string; type: 'i32' | 'i64' }>
): { ok: true; result: Z3Any; overflow: Z3Any } | { ok: false; reason: string } {
  const { BitVec, Bool, If, Or, And, Not } = ctx;
  const bv32 = (n: number) => BitVec.val(n | 0, 32);
  const bv64 = (n: number) => BitVec.val(BigInt(Math.trunc(n)), 64);

  const state: SymState = {
    stack: [],
    locals: new Map(),
    overflow: Bool.val(false),
    returned: Bool.val(false),
    retVal: null,
  };

  for (let i = 0; i < paramNames.length; i++) {
    state.locals.set(paramNames[i], paramExprs[i]);
    state.locals.set(String(i), paramExprs[i]);
  }
  for (let i = 0; i < extraLocals.length; i++) {
    const loc = extraLocals[i];
    const zero = loc.type === 'i64' ? bv64(0) : bv32(0);
    state.locals.set(loc.name, zero);
    state.locals.set(String(paramNames.length + i), zero);
  }

  const execBlock = (
    instrs: string[],
    startIdx: number,
    st: SymState,
    pathCond: Z3Any
  ): { ok: true; nextIdx: number } | { ok: false; reason: string } => {
    let i = startIdx;
    while (i < instrs.length) {
      const raw = instrs[i].replace(/;;.*$/, '').trim();
      i++;
      if (!raw || raw.startsWith('(')) continue;

      if (raw === 'else' || raw === 'end') return { ok: true, nextIdx: i - 1 };
      if (raw === 'nop') continue;
      if (raw === 'drop') { st.stack.pop(); continue; }
      if (raw === 'unreachable' || raw.startsWith('throw ')) {
        st.overflow = Or(st.overflow, And(pathCond, Not(st.returned)));
        continue;
      }
      if (raw === 'return') {
        const v = st.stack.pop();
        if (v) {
          st.retVal = st.retVal ? If(st.returned, st.retVal, v) : v;
          st.returned = Or(st.returned, pathCond);
        }
        continue;
      }
      if (
        raw.startsWith('loop') ||
        raw.startsWith('block') ||
        raw.startsWith('br') ||
        raw.startsWith('call') ||
        raw.startsWith('return_call') ||
        raw.startsWith('try_table')
      ) {
        return { ok: false, reason: `Instruction "${raw}" requires bounded/inductive Rosette solver` };
      }

      if (raw.startsWith('if')) {
        const condBv = st.stack.pop();
        if (!condBv) return { ok: false, reason: 'Stack underflow on if' };
        const condBool = condBv.neq(bv32(0));
        const thenSt = cloneState(st);
        const elseSt = cloneState(st);

        const thenRes = execBlock(instrs, i, thenSt, And(pathCond, condBool));
        if (!thenRes.ok) return thenRes;
        let cur = thenRes.nextIdx;
        const tok = instrs[cur]?.replace(/;;.*$/, '').trim();
        if (tok === 'else') {
          const elseRes = execBlock(instrs, cur + 1, elseSt, And(pathCond, Not(condBool)));
          if (!elseRes.ok) return elseRes;
          cur = elseRes.nextIdx;
        }
        i = cur + 1;

        st.overflow = Or(thenSt.overflow, elseSt.overflow);
        st.returned = If(condBool, thenSt.returned, elseSt.returned);
        st.retVal =
          thenSt.retVal && elseSt.retVal
            ? If(condBool, thenSt.retVal, elseSt.retVal)
            : (thenSt.retVal ?? elseSt.retVal);
        for (const [k, tv] of thenSt.locals.entries()) {
          const ev = elseSt.locals.get(k);
          if (ev !== undefined && tv !== ev) st.locals.set(k, If(condBool, tv, ev));
        }
        if (thenSt.stack.length === elseSt.stack.length) {
          st.stack = thenSt.stack.map((tv, idx) =>
            tv === elseSt.stack[idx] ? tv : If(condBool, tv, elseSt.stack[idx])
          );
        } else {
          return { ok: false, reason: 'Mismatched stack heights across if/else' };
        }
        continue;
      }

      const parts = raw.split(/\s+/);
      const op = parts[0];
      const arg = parts[1];

      if (op === 'i32.const') st.stack.push(bv32(Number(arg)));
      else if (op === 'i64.const') st.stack.push(bv64(Number(arg)));
      else if (op === 'local.get') {
        const v = st.locals.get(arg);
        if (!v) return { ok: false, reason: `Unknown local ${arg}` };
        st.stack.push(v);
      } else if (op === 'local.set') {
        const v = st.stack.pop();
        if (!v) return { ok: false, reason: `Stack underflow on local.set ${arg}` };
        st.locals.set(arg, v);
      } else if (op === 'local.tee') {
        const v = st.stack[st.stack.length - 1];
        if (!v) return { ok: false, reason: `Stack underflow on local.tee ${arg}` };
        st.locals.set(arg, v);
      } else if (op === 'select') {
        const c = st.stack.pop();
        const b = st.stack.pop();
        const a = st.stack.pop();
        if (!a || !b || !c) return { ok: false, reason: 'Stack underflow on select' };
        st.stack.push(If(c.neq(bv32(0)), a, b));
      } else if (op === 'i32.eqz') {
        const a = st.stack.pop();
        st.stack.push(If(a.eq(bv32(0)), bv32(1), bv32(0)));
      } else if (op === 'i64.eqz') {
        const a = st.stack.pop();
        st.stack.push(If(a.eq(bv64(0)), bv32(1), bv32(0)));
      } else if (op === 'i64.extend_i32_s') st.stack.push(st.stack.pop().signExt(32));
      else if (op === 'i64.extend_i32_u') st.stack.push(st.stack.pop().zeroExt(32));
      else if (op === 'i32.wrap_i64') st.stack.push(st.stack.pop().extract(31, 0));
      else {
        const b = st.stack.pop();
        const a = st.stack.pop();
        if (!a || !b) return { ok: false, reason: `Stack underflow on ${op}` };
        const boolToI32 = (cond: Z3Any) => If(cond, bv32(1), bv32(0));
        switch (op) {
          case 'i32.add': case 'i64.add': st.stack.push(a.add(b)); break;
          case 'i32.sub': case 'i64.sub': st.stack.push(a.sub(b)); break;
          case 'i32.mul': case 'i64.mul': st.stack.push(a.mul(b)); break;
          case 'i32.div_s': case 'i64.div_s': st.stack.push(a.sdiv(b)); break;
          case 'i32.div_u': case 'i64.div_u': st.stack.push(a.udiv(b)); break;
          case 'i32.rem_s': case 'i64.rem_s': st.stack.push(a.srem(b)); break;
          case 'i32.rem_u': case 'i64.rem_u': st.stack.push(a.urem(b)); break;
          case 'i32.and': case 'i64.and': st.stack.push(a.and(b)); break;
          case 'i32.or': case 'i64.or': st.stack.push(a.or(b)); break;
          case 'i32.xor': case 'i64.xor': st.stack.push(a.xor(b)); break;
          case 'i32.shl': st.stack.push(a.shl(b.and(bv32(31)))); break;
          case 'i64.shl': st.stack.push(a.shl(b.and(bv64(63)))); break;
          case 'i32.shr_s': st.stack.push(a.shr(b.and(bv32(31)))); break;
          case 'i64.shr_s': st.stack.push(a.shr(b.and(bv64(63)))); break;
          case 'i32.shr_u': st.stack.push(a.lshr(b.and(bv32(31)))); break;
          case 'i64.shr_u': st.stack.push(a.lshr(b.and(bv64(63)))); break;
          case 'i32.eq': case 'i64.eq': st.stack.push(boolToI32(a.eq(b))); break;
          case 'i32.ne': case 'i64.ne': st.stack.push(boolToI32(a.neq(b))); break;
          case 'i32.lt_s': case 'i64.lt_s': st.stack.push(boolToI32(a.slt(b))); break;
          case 'i32.lt_u': case 'i64.lt_u': st.stack.push(boolToI32(a.ult(b))); break;
          case 'i32.gt_s': case 'i64.gt_s': st.stack.push(boolToI32(a.sgt(b))); break;
          case 'i32.gt_u': case 'i64.gt_u': st.stack.push(boolToI32(a.ugt(b))); break;
          case 'i32.le_s': case 'i64.le_s': st.stack.push(boolToI32(a.sle(b))); break;
          case 'i32.le_u': case 'i64.le_u': st.stack.push(boolToI32(a.ule(b))); break;
          case 'i32.ge_s': case 'i64.ge_s': st.stack.push(boolToI32(a.sge(b))); break;
          case 'i32.ge_u': case 'i64.ge_u': st.stack.push(boolToI32(a.uge(b))); break;
          default:
            return { ok: false, reason: `Unsupported Wasm op "${op}" in browser Z3 encoder` };
        }
      }
    }
    return { ok: true, nextIdx: i };
  };

  const res = execBlock(instructions, 0, state, Bool.val(true));
  if (!res.ok) return res;

  const finalVal = state.retVal
    ? state.stack.length > 0
      ? If(state.returned, state.retVal, state.stack[state.stack.length - 1])
      : state.retVal
    : state.stack[state.stack.length - 1];

  if (!finalVal) return { ok: false, reason: 'Empty result stack' };
  return { ok: true, result: finalVal, overflow: state.overflow };
}

function extractBodyLinesFromWat(wat: string): string[] {
  const lines = wat.split('\n');
  return lines
    .slice(1, lines[lines.length - 1]?.trim() === ')' ? -1 : undefined)
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith('(local '));
}

export async function verifyWithZ3Wasm(params: {
  origWat: string;
  optInstructions: string[];
  paramNames: string[];
  extraLocals: Array<{ name: string; type: 'i32' | 'i64' }>;
  profile?: 'shen-wasm' | 'generic';
  z3BaseUrl?: string;
}): Promise<BrowserSmtVerificationResult> {
  const t0 = performance.now();
  const profile = params.profile ?? 'shen-wasm';
  try {
    const z3 = await loadZ3Wasm(params.z3BaseUrl);
    const ctx = new z3.Context('wasm_superopt_smt');
    const { BitVec, Solver, Or, And, Not } = ctx;

    const symParams = params.paramNames.map((name, idx) => BitVec.const(`p${idx}_${name}`, 32));
    const origLines = extractBodyLinesFromWat(params.origWat);

    const origSym = symbolizeInstructions(ctx, origLines, params.paramNames, symParams, []);
    if (!origSym.ok) {
      return {
        verified: false,
        status: 'unavailable',
        proofKind: 'unavailable',
        method: 'Z3 Wasm (Browser)',
        solverMs: performance.now() - t0,
        error: origSym.reason,
      };
    }

    const optSym = symbolizeInstructions(ctx, params.optInstructions, params.paramNames, symParams, params.extraLocals);
    if (!optSym.ok) {
      return {
        verified: false,
        status: 'unavailable',
        proofKind: 'unavailable',
        method: 'Z3 Wasm (Browser)',
        solverMs: performance.now() - t0,
        error: optSym.reason,
      };
    }

    const solver = new Solver();
    if (profile === 'shen-wasm') {
      for (const p of symParams) {
        solver.add(p.sge(BitVec.val(I31_MIN, 32)));
        solver.add(p.sle(BitVec.val(I31_MAX, 32)));
      }
    }

    const overflowDiff = origSym.overflow.neq(optSym.overflow);
    const valDiff = And(Not(origSym.overflow), origSym.result.neq(optSym.result));
    solver.add(Or(overflowDiff, valDiff));

    const checkRes = await solver.check();
    const solverMs = performance.now() - t0;

    if (checkRes === 'unsat') {
      return {
        verified: true,
        status: 'unsat',
        proofKind: 'total',
        domain: profile === 'shen-wasm' ? '∀ x ∈ [-2^30, 2^30 - 1]' : '∀ x ∈ [-2^31, 2^31 - 1]',
        method: 'Z3 Wasm (Browser SMT-BV32)',
        solverMs,
      };
    }

    if (checkRes === 'sat') {
      const model = solver.model();
      const inputs = symParams.map((p) => {
        const val = model.eval(p, true);
        const signed = BigInt(val.value());
        return Number(signed >= 0x80000000n ? signed - 0x100000000n : signed);
      });
      const origVal = Number(BigInt(model.eval(origSym.result, true).value()));
      const optVal = Number(BigInt(model.eval(optSym.result, true).value()));
      const origOv = String(model.eval(origSym.overflow, true)) === 'true';
      const optOv = String(model.eval(optSym.overflow, true)) === 'true';
      return {
        verified: false,
        status: 'sat',
        proofKind: 'counterexample',
        method: 'Z3 Wasm (Browser SMT-BV32)',
        solverMs,
        counterexample: {
          inputs,
          origOutcome: { kind: origOv ? 'overflow' : 'i32', value: origVal },
          optOutcome: { kind: optOv ? 'overflow' : 'i32', value: optVal },
          detail: `Z3 Wasm found counterexample inputs=[${inputs.join(', ')}]: orig=${origOv ? 'overflow' : origVal}, opt=${optOv ? 'overflow' : optVal}`,
        },
      };
    }

    return {
      verified: false,
      status: 'unknown',
      proofKind: 'unavailable',
      method: 'Z3 Wasm (Browser SMT-BV32)',
      solverMs,
      error: `Z3 Wasm returned ${String(checkRes)}`,
    };
  } catch (e) {
    return {
      verified: false,
      status: 'error',
      proofKind: 'unavailable',
      method: 'Z3 Wasm (Browser)',
      solverMs: performance.now() - t0,
      error: e instanceof Error ? e.message : String(e),
    };
  }
}
