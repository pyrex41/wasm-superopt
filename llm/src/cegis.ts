import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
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
const PROVE_SIM_PATH = path.resolve(__dirname, '..', '..', 'rosette', 'prove-simulation.rkt');

export interface SmtVerificationResult {
  ok?: boolean;
  verified: boolean;
  status: 'unsat' | 'sat' | 'unknown' | 'unavailable' | 'error';
  proofKind: 'total' | 'total-inductive' | 'smt2-unsat' | 'bounded' | 'counterexample' | 'fuel-exceeded' | 'unavailable';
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
  /** Optional advisory check of LLM-authored smt2Proof / simulationProof; NEVER grants verified=true on its own. */
  advisoryProof?: SmtVerificationResult;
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

export async function runZ3Smt2Prover(
  smt2Script: string,
  timeoutMs = 5000
): Promise<SmtVerificationResult> {
  const z3Bin = process.env.Z3_BIN || 'z3';
  const t0 = performance.now();
  return new Promise((resolve) => {
    const child = spawn(z3Bin, [`-T:${Math.max(1, Math.ceil(timeoutMs / 1000))}`, '-in'], {
      stdio: ['pipe', 'pipe', 'pipe'],
      shell: false,
    });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (c: Buffer) => (stdout += c.toString('utf8')));
    child.stderr.on('data', (c: Buffer) => (stderr += c.toString('utf8')));
    child.on('error', (err) => {
      resolve({ verified: false, status: 'error', proofKind: 'unavailable', error: err.message });
    });
    child.on('close', () => {
      const solverMs = performance.now() - t0;
      const lines = stdout
        .split(/\r?\n/)
        .map((l) => l.trim())
        .filter((l) => l === 'unsat' || l === 'sat' || l === 'unknown');
      if (lines.length === 0) {
        resolve({
          verified: false,
          status: 'error',
          proofKind: 'unavailable',
          solverMs,
          error: stderr.trim() || stdout.trim() || 'Z3 returned no check-sat results',
        });
        return;
      }
      if (lines.every((l) => l === 'unsat')) {
        resolve({
          ok: true,
          verified: true,
          status: 'unsat',
          proofKind: 'smt2-unsat',
          domain: 'Standalone Z3 SMT-LIB2 VCs',
          method: `Z3 SMT-LIB2 (${lines.length} VCs all UNSAT)`,
          solverMs,
          counterexample: null,
        });
      } else {
        resolve({
          ok: true,
          verified: false,
          status: lines.includes('sat') ? 'sat' : 'unknown',
          proofKind: 'counterexample',
          solverMs,
          counterexample: {
            inputs: [],
            origOutcome: { kind: 'smt2', value: lines },
            optOutcome: { kind: 'mismatch', value: null },
            detail: `Z3 SMT-LIB2 check-sat results: ${lines.join(', ')}`,
          },
        });
      }
    });
    child.stdin.write(smt2Script);
    child.stdin.end();
  });
}

export async function runSimulationProver(
  simSexpr: string,
  timeoutMs = 8000
): Promise<SmtVerificationResult> {
  const racketBin = process.env.RACKET_BIN || 'racket';
  const tmpFile = path.join(os.tmpdir(), `wasm-superopt-sim-${Date.now()}-${Math.random().toString(36).slice(2)}.sexpr`);
  fs.writeFileSync(tmpFile, simSexpr, 'utf8');
  return new Promise((resolve) => {
    const child = spawn(racketBin, [PROVE_SIM_PATH, '--json', '--timeout', String(timeoutMs), tmpFile], {
      stdio: ['ignore', 'pipe', 'pipe'],
      shell: false,
    });
    let stdout = '';
    let stderr = '';
    const timer = setTimeout(() => {
      child.kill('SIGKILL');
      try { fs.unlinkSync(tmpFile); } catch {}
      resolve({ verified: false, status: 'error', proofKind: 'unavailable', error: `Simulation prover timed out after ${timeoutMs}ms` });
    }, timeoutMs + 2000);
    child.stdout.on('data', (c: Buffer) => (stdout += c.toString('utf8')));
    child.stderr.on('data', (c: Buffer) => (stderr += c.toString('utf8')));
    child.on('close', () => {
      clearTimeout(timer);
      try { fs.unlinkSync(tmpFile); } catch {}
      const trimmed = stdout.trim();
      if (!trimmed) {
        resolve({ verified: false, status: 'error', proofKind: 'unavailable', error: stderr.trim() || 'Empty output from prove-simulation.rkt' });
        return;
      }
      try {
        const arr = JSON.parse(trimmed) as Array<{
          verified: boolean;
          proofKind: string;
          solverMs: number;
          obligations: Array<{ obligation: string; status: string; verified: boolean; counterexample?: Record<string, number> }>;
        }>;
        const first = arr[0];
        if (!first) {
          resolve({ verified: false, status: 'error', proofKind: 'unavailable', error: 'No simulation result returned' });
          return;
        }
        if (first.verified) {
          resolve({
            ok: true,
            verified: true,
            status: 'unsat',
            proofKind: 'total-inductive',
            domain: 'All 32/64-bit inputs (inductive simulation)',
            method: 'Rosette + Z3 Inductive Simulation (Initiation + Consecution + Exit)',
            solverMs: first.solverMs,
            counterexample: null,
          });
        } else {
          const failed = first.obligations.find((o) => !o.verified);
          resolve({
            ok: true,
            verified: false,
            status: 'sat',
            proofKind: 'counterexample',
            solverMs: first.solverMs,
            counterexample: {
              inputs: [],
              origOutcome: { kind: failed?.obligation || 'unknown', value: failed?.counterexample ?? null },
              optOutcome: { kind: 'mismatch', value: null },
              detail: `Inductive simulation failed at ${failed?.obligation}: counterexample=${JSON.stringify(failed?.counterexample)}`,
            },
          });
        }
      } catch {
        resolve({ verified: false, status: 'error', proofKind: 'unavailable', error: `Invalid JSON from prove-simulation.rkt: ${trimmed.slice(0, 200)}` });
      }
    });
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

    // Authoritative equivalence gate: ALWAYS verify the actual original WAT against
    // the candidate Wasm instructions via Rosette + Z3. Never trust LLM-authored
    // smt2Proof / simulationProof scripts to bypass equivalence verification, since
    // an arbitrary script (e.g. `(assert false) (check-sat)`) is not mechanically
    // tied to `opts.targetFn.originalWat` or `optSpec`.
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

    // Optional advisory check on LLM-authored proof scripts (recorded for inspection only,
    // never used to grant `verified: true`).
    let advisoryProof: SmtVerificationResult | undefined;
    if (proposal.smt2Proof && proposal.smt2Proof.includes('(check-sat)')) {
      advisoryProof = await runZ3Smt2Prover(proposal.smt2Proof.trim());
    } else if (proposal.simulationProof && proposal.simulationProof.trim().startsWith('(simulation')) {
      advisoryProof = await runSimulationProver(proposal.simulationProof.trim());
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
        ...(advisoryProof ? { advisoryProof } : {}),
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
      ...(advisoryProof ? { advisoryProof } : {}),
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
