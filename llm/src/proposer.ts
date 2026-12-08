import { GoogleGenAI, ThinkingLevel, Type } from '@google/genai';

export type SuperoptProfile = 'generic' | 'shen-wasm';

export interface ExtraLocalSpec {
  name: string;
  type: 'i32' | 'i64';
}

export interface ProofObligations {
  domain: string;
  invariant: string;
  overflowPreservation: string;
  steps: string[];
}

export interface SuperoptProposal {
  strategy: string;
  explanation: string;
  extraLocals: ExtraLocalSpec[];
  instructions: string[];
  proofObligations: ProofObligations;
  simulationProof?: string;
  smt2Proof?: string;
}

export interface PreviousAttempt {
  attempt: number;
  strategy: string;
  failureStage: string;
  failureDetail: string;
  instructions: string[];
}

export interface TargetFuncInput {
  name: string;
  watName?: string;
  kind?: string;
  params: Array<{ name: string; type: string }>;
  resultType: string;
  originalWat: string;
  availableGlobals?: string[];
  availableFunctions?: Array<{ name: string; params: string[]; result: string }>;
}

export interface ProposeOptions {
  profile: SuperoptProfile;
  programName?: string;
  sourceCode?: string;
  targetFn: TargetFuncInput;
  previousAttempts?: PreviousAttempt[];
  model?: string;
  apiKey?: string;
}

const GENERIC_SYSTEM_INSTRUCTION = `You are a formal-methods WebAssembly superoptimizer.
Your goal is to optimize a SINGLE compiled WebAssembly function beyond what a general-purpose O2 compiler can do, while guaranteeing 100% bit-for-bit behavioral equivalence with the original function over full 32-bit / 64-bit WebAssembly semantics (including wraparound, negative integers, zero, INT32_MIN / -1 trap semantics, and masked shift counts).

ALLOWED FLAT WASM INSTRUCTION SET (one instruction per array item in \`instructions\`):
- Constants: \`i32.const <int>\`, \`i64.const <int>\`
- Locals: \`local.get <name>\`, \`local.set <name>\`, \`local.tee <name>\`
- i32 ops: \`i32.add\`, \`i32.sub\`, \`i32.mul\`, \`i32.div_s\`, \`i32.div_u\`, \`i32.rem_s\`, \`i32.rem_u\`, \`i32.and\`, \`i32.or\`, \`i32.xor\`, \`i32.shl\`, \`i32.shr_s\`, \`i32.shr_u\`, \`i32.rotl\`, \`i32.rotr\`, \`i32.eqz\`, \`i32.eq\`, \`i32.ne\`, \`i32.lt_s\`, \`i32.lt_u\`, \`i32.gt_s\`, \`i32.gt_u\`, \`i32.le_s\`, \`i32.le_u\`, \`i32.ge_s\`, \`i32.ge_u\`, \`i32.clz\`, \`i32.ctz\`, \`i32.popcnt\`
- i64 ops: \`i64.extend_i32_s\`, \`i64.extend_i32_u\`, \`i32.wrap_i64\`, \`i64.add\`, \`i64.sub\`, \`i64.mul\`, \`i64.div_s\`, \`i64.rem_s\`, \`i64.and\`, \`i64.or\`, \`i64.xor\`, \`i64.shl\`, \`i64.shr_s\`, \`i64.shr_u\`, \`i64.eqz\`, \`i64.eq\`, \`i64.ne\`, \`i64.lt_s\`, \`i64.gt_s\`, \`i64.le_s\`, \`i64.ge_s\`
- Control flow: \`block\`, \`block (result i32)\`, \`loop\`, \`loop (result i32)\`, \`if\`, \`if (result i32)\`, \`else\`, \`end\`, \`br <depth>\`, \`br_if <depth>\`, \`return\`, \`drop\`, \`select\`, \`nop\`, \`unreachable\`
- Stack discipline: Do NOT include the function's final closing \`end\`. Every \`block\`, \`loop\`, and \`if\` must be closed with a matching \`end\`.

INDUCTIVE SIMULATION PROOF (optional \`simulationProof\` field — strongly recommended for loops & recursion):
When optimizing a loop or recursive function, you MAY also emit a machine-checkable Rosette/Z3 S-expression in \`simulationProof\` so Z3 proves total equivalence in milliseconds without bounded unrolling:
\`\`\`scheme
(simulation <name>
  (inputs ((x i32) ...))
  (state  ((n i32) (acc i32) ...))
  (init   ((n x) (acc (i32-const 0)) ...))
  (cond   <i32-expr>)       ; non-zero means loop/recursion continues
  (step   ((n ...) (acc ...) ...))
  (ret-orig <expr>)         ; original return expression when cond == 0
  (ret-opt  <expr>)         ; rewritten return expression
  (invariant <i32-expr>))   ; non-zero means invariant holds (checked for initiation, consecution, exit)
\`\`\`
Allowed S-expr ops: \`i32-const\`, \`i64-const\`, \`i32-add\`, \`i32-sub\`, \`i32-mul\`, \`i32-and\`, \`i32-or\`, \`i32-xor\`, \`i32-shl\`, \`i32-shr-s\`, \`i32-shr-u\`, \`i32-eqz\`, \`i32-eq\`, \`i32-ne\`, \`i32-lt-s\`, \`i32-le-s\`, \`i32-gt-s\`, \`i32-ge-s\`, \`select\` (note: \`(select val-if-true val-if-false cond)\`).`;

const SHEN_WASM_SYSTEM_INSTRUCTION = `You are a formal-methods WebAssembly superoptimizer targeting pyrex41/shen-wasm.
Your goal is to optimize a SINGLE compiled WebAssembly function beyond what a general-purpose O2 compiler can do, while guaranteeing 100% bit-for-bit behavioral equivalence with the original function on ALL valid inputs (including negative integers, zero, and 31-bit signed integer overflow boundaries [-1073741824, 1073741823]).

CRITICAL SEMANTIC RULES FOR SHEN WASMGC i32 WORKERS:
1. Input parameters of type i32 are in the 31-bit signed integer range [-1073741824, 1073741823] (i31ref range).
2. If the original function throws \`throw $i31_overflow\` when an intermediate or final result leaves [-1073741824, 1073741823], your rewritten Wasm MUST ALSO execute \`throw $i31_overflow\` on the exact same inputs.
3. Preserve exact negative-input divergence or overflow bailout behavior.
4. NEVER introduce undefined behavior (no division by zero, no unguarded INT32_MIN / -1).

ALLOWED FLAT WASM INSTRUCTION SET:
- Constants: \`i32.const <int>\`, \`i64.const <int>\`
- Locals: \`local.get <name>\`, \`local.set <name>\`, \`local.tee <name>\`
- Globals (only those listed in availableGlobals): \`global.get $g_true\`, \`global.get $g_false\`, \`global.get $g_nil\`
- i32/i64 arithmetic, bitwise, comparison, conversion ops
- Control flow: \`block\`, \`loop\`, \`if\`, \`else\`, \`end\`, \`br\`, \`br_if\`, \`return\`, \`drop\`, \`select\`, \`nop\`, \`unreachable\`
- Calls & Exceptions: \`call <fnName>\`, \`return_call <fnName>\`, \`throw $i31_overflow\`
- Do NOT include the function's final closing \`end\`.`;

const RESPONSE_SCHEMA = {
  type: Type.OBJECT,
  properties: {
    strategy: { type: Type.STRING },
    explanation: { type: Type.STRING },
    extraLocals: {
      type: Type.ARRAY,
      items: {
        type: Type.OBJECT,
        properties: {
          name: { type: Type.STRING },
          type: { type: Type.STRING },
        },
        required: ['name', 'type'],
      },
    },
    instructions: {
      type: Type.ARRAY,
      items: { type: Type.STRING },
    },
    proofObligations: {
      type: Type.OBJECT,
      properties: {
        domain: { type: Type.STRING },
        invariant: { type: Type.STRING },
        overflowPreservation: { type: Type.STRING },
        steps: {
          type: Type.ARRAY,
          items: { type: Type.STRING },
        },
      },
      required: ['domain', 'invariant', 'overflowPreservation', 'steps'],
    },
    simulationProof: {
      type: Type.STRING,
      description: 'Optional machine-checkable (simulation ...) S-expression for Rosette/Z3 total inductive proof of loops/recursion.',
    },
    smt2Proof: {
      type: Type.STRING,
      description: 'Optional standalone Z3 SMT-LIB2 script (QF_UFLIA or QF_BV) whose (check-sat) VCs must all return unsat.',
    },
  },
  required: ['strategy', 'explanation', 'extraLocals', 'instructions', 'proofObligations'],
};

function supportsMediumThinking(model: string): boolean {
  return /gemini-2\.5|gemini-3|gemini-4/i.test(model);
}

export async function proposeRewrite(opts: ProposeOptions): Promise<{
  model: string;
  proposal: SuperoptProposal;
  llmMs: number;
}> {
  const apiKey = opts.apiKey ?? process.env.GEMINI_API_KEY;
  if (!apiKey) {
    throw new Error('GEMINI_API_KEY is not set.');
  }
  const model = opts.model?.trim() || process.env.GEMINI_MODEL || 'gemini-3.5-flash-lite';
  const ai = new GoogleGenAI({ apiKey });

  const prev = opts.previousAttempts ?? [];
  const feedbackBlock =
    prev.length > 0
      ? `\n\nPREVIOUS REJECTED ATTEMPTS (CEGIS COUNTEREXAMPLE FEEDBACK — FIX EVERY ISSUE):\n${prev
          .map(
            (a) =>
              `Attempt #${a.attempt} (${a.strategy}):\n  Failed at: ${a.failureStage}\n  Counterexample / error: ${a.failureDetail}\n  Rejected Wasm:\n    ${a.instructions.slice(0, 60).join('\n    ')}`
          )
          .join('\n\n')}`
      : '';

  const tf = opts.targetFn;
  const userPrompt = [
    opts.programName ? `Program: ${opts.programName}` : '',
    opts.sourceCode ? `Original Source:\n${opts.sourceCode}\n` : '',
    `Target Wasm Function (${opts.profile} profile):`,
    `- Name: ${tf.name}${tf.watName ? ` (${tf.watName})` : ''}`,
    `- Parameters: ${tf.params.map((p) => `${p.name}: ${p.type}`).join(', ')}`,
    `- Return Type: ${tf.resultType}`,
    tf.availableGlobals?.length ? `- Available Globals: ${tf.availableGlobals.join(', ')}` : '',
    tf.availableFunctions?.length
      ? `- Available Callable Functions: ${tf.availableFunctions.map((f) => `${f.name}(${f.params.join(', ')}) -> ${f.result}`).join(', ')}`
      : '',
    ``,
    `Current Wasm Body:`,
    tf.originalWat,
    feedbackBlock,
    ``,
    `Propose a faster, provably equivalent Wasm instruction body.`,
  ]
    .filter(Boolean)
    .join('\n');

  const systemInstruction =
    opts.profile === 'shen-wasm' ? SHEN_WASM_SYSTEM_INSTRUCTION : GENERIC_SYSTEM_INSTRUCTION;

  const t0 = performance.now();
  const backoffsMs = [1000, 2000];
  let response;
  for (let attempt = 0; ; attempt++) {
    try {
      response = await ai.models.generateContent({
        model,
        contents: userPrompt,
        config: {
          systemInstruction,
          responseMimeType: 'application/json',
          responseSchema: RESPONSE_SCHEMA,
          ...(supportsMediumThinking(model)
            ? { thinkingConfig: { thinkingLevel: ThinkingLevel.MEDIUM } }
            : {}),
        },
      });
      break;
    } catch (err: unknown) {
      const errMsg = err instanceof Error ? err.message : String(err);
      if (attempt < backoffsMs.length && /\b503\b|UNAVAILABLE/i.test(errMsg)) {
        await new Promise((r) => setTimeout(r, backoffsMs[attempt]));
        continue;
      }
      throw err;
    }
  }
  const llmMs = Math.round(performance.now() - t0);

  const rawText = (response.text ?? '').trim();
  const cleanedJson = rawText.replace(/^```(?:json)?\s*/i, '').replace(/\s*```$/i, '').trim();
  const proposal = JSON.parse(cleanedJson) as SuperoptProposal;
  return { model, proposal, llmMs };
}
