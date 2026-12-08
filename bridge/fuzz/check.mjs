// Validate and run the module pairs written by the `dump_fuzz_modules` test
// in a real engine:
//
//   WASM_FUZZ_DIR=/tmp/fuzz cargo test --release -- --ignored dump_fuzz_modules
//   node fuzz/check.mjs /tmp/fuzz
//
// Every `NNNNN.opt.wasm` must validate and behave exactly like its
// `NNNNN.orig.wasm`: same result or trap, same memory afterwards.
import fs from 'node:fs';
import path from 'node:path';

const dir = process.argv[2];
if (!dir) throw new Error('usage: node check.mjs <dir>');

function load(file) {
  const bytes = fs.readFileSync(file);
  if (!WebAssembly.validate(bytes)) throw new Error(`${file} does not validate`);
  return new WebAssembly.Module(bytes);
}

function run(module, args, seed) {
  const { f, mem } = new WebAssembly.Instance(module).exports;
  const view = new Uint8Array(mem.buffer, 0, 512);
  for (let i = 0; i < view.length; i++) view[i] = (i * 131 + seed * 17) & 0xff;
  let result;
  try {
    result = f(...args);
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError)) throw e;
    result = 'trap';
  }
  return [result, Buffer.from(view).toString('hex')];
}

const small = () => Math.floor(Math.random() * 70);
const any32 = () => (Math.random() * 2 ** 32) | 0;
const any64 = () => (BigInt(any32()) << 32n) | BigInt(any32() >>> 0);

const names = fs.readdirSync(dir).filter((n) => n.endsWith('.orig.wasm')).sort();
let calls = 0;
let traps = 0;
for (const name of names) {
  const orig = load(path.join(dir, name));
  const opt = load(path.join(dir, name.replace('.orig.', '.opt.')));
  for (let trial = 0; trial < 24; trial++) {
    const wild = trial % 3 === 0;
    const args = wild
      ? [any32(), small(), any64(), any64()]
      : [small(), small(), BigInt(small()), BigInt(small())];
    const [a, b] = [run(orig, args, trial), run(opt, args, trial)];
    calls++;
    if (a[0] === 'trap') traps++;
    if (a[0] !== b[0] || a[1] !== b[1]) {
      throw new Error(`${name}: f(${args}) = ${a[0]} originally, ${b[0]} optimized (or memory differs)`);
    }
  }
}
console.log(`${names.length} module pairs validate; ${calls} calls agree (${traps} trapped in both)`);
