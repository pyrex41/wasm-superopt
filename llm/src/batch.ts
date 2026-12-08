import fs from 'node:fs';
import path from 'node:path';
import { runLlmCegis } from './cegis.js';
import type { SuperoptProfile, TargetFuncInput } from './proposer.js';

export interface BatchTarget {
  label: string;
  profile: SuperoptProfile;
  targetFn: TargetFuncInput;
  boundLo?: number;
  boundHi?: number;
}

const DEFAULT_TARGETS: BatchTarget[] = [
  {
    label: '17.5 double (x * 2)',
    profile: 'generic',
    targetFn: {
      name: '$double',
      watName: '$double',
      params: [{ name: '$x', type: 'i32' }],
      resultType: 'i32',
      originalWat: `(func $double (param $x i32) (result i32)
  local.get $x
  i32.const 2
  i32.mul
)`,
    },
  },
  {
    label: '17.5 plus (Peano recursion)',
    profile: 'generic',
    targetFn: {
      name: '$plus',
      watName: '$plus',
      params: [{ name: '$x', type: 'i32' }, { name: '$y', type: 'i32' }],
      resultType: 'i32',
      originalWat: `(func $plus (param $x i32) (param $y i32) (result i32)
  local.get $x
  i32.eqz
  if (result i32)
    local.get $y
  else
    i32.const 1
    local.get $x
    i32.const 1
    i32.sub
    local.get $y
    call $plus
    i32.add
  end
)`,
    },
  },
  {
    label: 'sum_to (linear loop)',
    profile: 'generic',
    boundLo: -2,
    boundHi: 20,
    targetFn: {
      name: '$sum_to',
      watName: '$sum_to',
      params: [{ name: '$n', type: 'i32' }],
      resultType: 'i32',
      originalWat: `(func $sum_to (param $n i32) (result i32)
  (local $acc i32)
  i32.const 0
  local.set $acc
  block
    loop
      local.get $n
      i32.const 1
      i32.lt_s
      br_if 1
      local.get $acc
      local.get $n
      i32.add
      local.set $acc
      local.get $n
      i32.const 1
      i32.sub
      local.set $n
      br 0
    end
  end
  local.get $acc
)`,
    },
  },
];

async function main() {
  const outJsonl = path.resolve(process.cwd(), '..', 'results.jsonl');
  const outMd = path.resolve(process.cwd(), '..', 'RESULTS.md');
  const rows: string[] = [
    '# LLM CEGIS + Z3 Batch Results (`wasm-superopt`)',
    '',
    '| Target | Status | Proof Kind | Z3 (ms) | LLM Rounds | Strategy |',
    '| :--- | :--- | :--- | ---: | ---: | :--- |',
  ];

  for (const t of DEFAULT_TARGETS) {
    process.stdout.write(`Running ${t.label}... `);
    try {
      const res = await runLlmCegis({
        profile: t.profile,
        programName: t.label,
        targetFn: t.targetFn,
        boundLo: t.boundLo,
        boundHi: t.boundHi,
      });
      fs.appendFileSync(outJsonl, JSON.stringify({ label: t.label, ...res }) + '\n', 'utf8');
      if (res.verified && res.winningAttempt) {
        const w = res.winningAttempt;
        const pk = w.smtVerification?.proofKind ?? 'unknown';
        const ms = Math.round(w.smtVerification?.solverMs ?? 0);
        const strat = w.strategy.slice(0, 64);
        console.log(`PASS (${pk}, ${ms}ms)`);
        rows.push(`| \`${t.label}\` | PASS | \`${pk}\` | ${ms} | ${res.attempts.length} | ${strat} |`);
      } else {
        console.log(`REJECTED (${res.attempts.length} rounds)`);
        rows.push(`| \`${t.label}\` | Rejected | — | — | ${res.attempts.length} | *(orig preserved)* |`);
      }
    } catch (e: unknown) {
      const msg = e instanceof Error ? e.message : String(e);
      console.log(`ERROR: ${msg.slice(0, 80)}`);
      rows.push(`| \`${t.label}\` | Error | — | — | — | ${msg.slice(0, 50)} |`);
    }
  }

  fs.writeFileSync(outMd, rows.join('\n') + '\n', 'utf8');
  console.log(`\nWrote ${outMd} and ${outJsonl}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
