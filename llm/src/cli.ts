import fs from 'node:fs';
import { runLlmCegis, runRosetteCli } from './cegis.js';
import { proposeRewrite, type SuperoptProfile, type TargetFuncInput } from './proposer.js';

function readStdin(): Promise<string> {
  return new Promise((resolve, reject) => {
    let data = '';
    process.stdin.setEncoding('utf8');
    process.stdin.on('data', (c) => (data += c));
    process.stdin.on('end', () => resolve(data));
    process.stdin.on('error', reject);
  });
}

async function main() {
  const args = process.argv.slice(2);
  const cmd = args[0] ?? 'cegis';
  let profile: SuperoptProfile = 'generic';
  let origPath: string | undefined;
  let optPath: string | undefined;
  let sketch = 'auto';
  let model: string | undefined;
  let maxRounds = 3;
  let fuel: number | undefined;
  let timeoutMs: number | undefined;
  let useStdin = false;

  for (let i = 1; i < args.length; i++) {
    const a = args[i];
    if (a === '--profile') profile = (args[++i] as SuperoptProfile) || 'generic';
    else if (a === '--orig') origPath = args[++i];
    else if (a === '--opt') optPath = args[++i];
    else if (a === '--sketch') sketch = args[++i];
    else if (a === '--model') model = args[++i];
    else if (a === '--rounds') maxRounds = Number(args[++i]) || 3;
    else if (a === '--fuel') fuel = Number(args[++i]);
    else if (a === '--timeout') timeoutMs = Number(args[++i]);
    else if (a === '--stdin') useStdin = true;
  }

  if (cmd === 'verify' || cmd === 'synthesize') {
    const payload = useStdin
      ? (JSON.parse(await readStdin()) as Record<string, unknown>)
      : {
          orig: origPath ? fs.readFileSync(origPath, 'utf8') : undefined,
          ...(optPath ? { opt: fs.readFileSync(optPath, 'utf8') } : {}),
          ...(fuel !== undefined ? { fuel } : {}),
          ...(timeoutMs !== undefined ? { timeoutMs } : {}),
          sketch,
        };
    const out = await runRosetteCli(cmd, payload, timeoutMs ?? 20000);
    console.log(JSON.stringify(out, null, 2));
    return;
  }

  if (cmd === 'propose') {
    const payload = JSON.parse(await readStdin()) as {
      profile?: SuperoptProfile;
      programName?: string;
      sourceCode?: string;
      targetFn: TargetFuncInput;
      model?: string;
    };
    const out = await proposeRewrite({
      profile: payload.profile ?? profile,
      programName: payload.programName,
      sourceCode: payload.sourceCode,
      targetFn: payload.targetFn,
      model: payload.model ?? model,
    });
    console.log(JSON.stringify({ ok: true, ...out }, null, 2));
    return;
  }

  if (cmd === 'cegis') {
    type CegisPayload = {
      profile?: SuperoptProfile;
      programName?: string;
      sourceCode?: string;
      targetFn: TargetFuncInput;
      helperFunctions?: Array<string | Record<string, unknown>>;
      model?: string;
      maxRounds?: number;
      boundLo?: number;
      boundHi?: number;
    };
    const payload: CegisPayload = useStdin
      ? (JSON.parse(await readStdin()) as CegisPayload)
      : (() => {
          if (!origPath) throw new Error('Missing --orig <file> or --stdin');
          const wat = fs.readFileSync(origPath, 'utf8');
          return {
            profile,
            targetFn: {
              name: '$target',
              watName: '$target',
              params: [{ name: '$x', type: 'i32' }],
              resultType: 'i32',
              originalWat: wat,
            },
          };
        })();

    const out = await runLlmCegis({
      profile: payload.profile ?? profile,
      targetFn: payload.targetFn,
      helperFunctions: payload.helperFunctions,
      programName: payload.programName,
      sourceCode: payload.sourceCode,
      model: payload.model ?? model,
      maxRounds: payload.maxRounds ?? maxRounds,
      boundLo: payload.boundLo,
      boundHi: payload.boundHi,
    });
    console.log(JSON.stringify(out, null, 2));
    return;
  }

  console.error(`Unknown subcommand: ${cmd}. Use: cegis | propose | verify | synthesize`);
  process.exit(1);
}

main().catch((err) => {
  console.error(JSON.stringify({ ok: false, error: err instanceof Error ? err.message : String(err) }));
  process.exit(1);
});
