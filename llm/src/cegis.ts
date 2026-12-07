import { spawn } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  proposeRewrite,
  type ExtraLocalSpec,
  type PreviousAttempt,
  type ProofObligations,
  type SuperoptProfile,
  type TargetFuncInput,
} from './proposer.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROSETTE_CLI_PATH = path.resolve(__dirname, '..', '..', 'rosette', 'shen-wasm', 'cli.rkt');

export interface SmtVerificationResult {
  ok?: boolean;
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

export interface CegisAttemptRecord {
  attempt: number;
  status: 'passed' | 'rejected';
  strategy: string;
  explanation: string;
  instructions: string[];
  extraLocals: ExtraLocalSpec[];
  failureStage?: string;
  failureDetail?: string;
  smtVerification?: SmtVerificationResult;
  proofObligations: ProofObligations;
  llmMs: number;
}

export interface CegisSessionResult {
  ok: boolean;
  verified: boolean;
  profile: SuperoptProfile;
  model?: string;
  attempts: CegisAttemptRecord[];
  winningAttempt?: CegisAttemptRecord;
  error?: string;
}

export async function runRosetteCli(
  subcommand: 'verify' | 'synthesize' | 'cegis',
  payload: Record<string, unknown>,
  timeoutMs = 20000
): Promise<Record<string, unknown>> {
  const racketBin = process.env.RACKET_BIN || 'racket';
  return new Promise((resolve, reject) => {
    const child = spawn(racketBin, [ROSETTE_CLI_PATH, subcommand, '--stdin', '--json'], {
      stdio: ['pipe', 'pipe', 'pipe'],
      shell: false,
    });

    let stdout = '';
    let stderr = '';
    const timer = setTimeout(() => {
      child.kill('SIGKILL');
      reject(new Error(`Rosette CLI timed out after ${timeoutMs}ms`));
    }, timeoutMs);

    child.stdout.on('data', (chunk: Buffer) => {
      stdout += chunk.toString('utf8');
    });
    child.stderr.on('data', (chunk: Buffer) => {
      stderr += chunk.toString('utf8');
    });
    child.on('error', (err) => {
      clearTimeout(timer);
      reject(err);
    });
    child.on('close', (code) => {
      clearTimeout(timer);
      const trimmed = stdout.trim();
      if (!trimmed) {
        reject(new Error(`Rosette CLI exited with code ${code}: ${stderr.trim()}`));
        return;
      }
      try {
        resolve(JSON.parse(trimmed) as Record<string, unknown>);
      } catch {
        reject(new Error(`Invalid JSON from Rosette CLI: ${trimmed.slice(0, 200)}`));
      }
    });

    child.stdin.write(JSON.stringify(payload));
    child.stdin.end();
  });
}

export async function runLlmCegis(opts: {
  profile: SuperoptProfile;
  targetFn: TargetFuncInput;
  helperFunctions?: Array<string | Record<string, unknown>>;
  programName?: string;
  sourceCode?: string;
  model?: string;
  maxRounds?: number;
  boundLo?: number;
  boundHi?: number;
}): Promise<CegisSessionResult> {
  const maxRounds = opts.maxRounds ?? 3;
  const attempts: CegisAttemptRecord[] = [];
  const previousAttempts: PreviousAttempt[] = [];
  let usedModel: string | undefined;

  for (let round = 1; round <= maxRounds; round++) {
    const { model, proposal, llmMs } = await proposeRewrite({
      profile: opts.profile,
      programName: opts.programName,
      sourceCode: opts.sourceCode,
      targetFn: opts.targetFn,
      previousAttempts,
      model: opts.model,
    });
    usedModel = model;

    const optSpec = {
      name: opts.targetFn.watName || opts.targetFn.name,
      params: opts.targetFn.params,
      result: opts.targetFn.resultType,
      locals: proposal.extraLocals,
      instructions: proposal.instructions,
    };

    let smt: SmtVerificationResult;
    try {
      smt = (await runRosetteCli('verify', {
        orig: opts.targetFn.originalWat,
        opt: optSpec,
        helperFunctions: opts.helperFunctions ?? [],
        ...(opts.boundLo !== undefined ? { boundLo: opts.boundLo } : {}),
        ...(opts.boundHi !== undefined ? { boundHi: opts.boundHi } : {}),
      })) as unknown as SmtVerificationResult;
    } catch (err: unknown) {
      const msg = err instanceof Error ? err.message : String(err);
      smt = {
        verified: false,
        status: 'error',
        proofKind: 'unavailable',
        error: msg,
      };
    }

    if (smt.verified) {
      const win: CegisAttemptRecord = {
        attempt: round,
        status: 'passed',
        strategy: proposal.strategy,
        explanation: proposal.explanation,
        instructions: proposal.instructions,
        extraLocals: proposal.extraLocals,
        smtVerification: smt,
        proofObligations: proposal.proofObligations,
        llmMs,
      };
      attempts.push(win);
      return {
        ok: true,
        verified: true,
        profile: opts.profile,
        model: usedModel,
        attempts,
        winningAttempt: win,
      };
    }

    const detail =
      smt.counterexample?.detail ||
      smt.error ||
      `SMT verification returned status=${smt.status} (${smt.proofKind})`;

    const rec: CegisAttemptRecord = {
      attempt: round,
      status: 'rejected',
      strategy: proposal.strategy,
      explanation: proposal.explanation,
      instructions: proposal.instructions,
      extraLocals: proposal.extraLocals,
      failureStage: 'z3-smt',
      failureDetail: detail,
      smtVerification: smt,
      proofObligations: proposal.proofObligations,
      llmMs,
    };
    attempts.push(rec);
    previousAttempts.push({
      attempt: round,
      strategy: proposal.strategy,
      failureStage: 'z3-smt',
      failureDetail: detail,
      instructions: proposal.instructions,
    });
  }

  return {
    ok: true,
    verified: false,
    profile: opts.profile,
    model: usedModel,
    attempts,
  };
}
