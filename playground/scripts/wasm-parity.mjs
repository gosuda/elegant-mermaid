#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, unlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import vm from 'node:vm';

const root = fileURLToPath(new URL('../../', import.meta.url));
const goDir = join(root, 'playground', 'static', 'wasm');
const rustDir = join(root, 'playground', 'static', 'web', 'wasm');
const corpusDir = join(root, 'corpus');
const binaries = { 'emd-go': join(root, 'bin', 'emd-go'), 'emd-rs': join(root, 'bin', 'emd-rs') };

const OPS = [
  { name: 'check', args: ['check', '--output-format', 'json', '-'] },
  { name: 'lint', args: ['lint', '--output-format', 'json', '-'] },
  {
    name: 'render_text',
    args: ['render', '-e', 'text', '--charset', 'unicode', '--color', 'never', '-t', 'elegant-light'],
  },
  { name: 'layout', args: ['layout', '--profile', 'vector', '--stage', 'layout'] },
];

const CONFIG_OPS = [...OPS, { name: 'render_svg', args: ['render', '-e', 'svg', '-t', 'elegant-light'] }];
const CONFIG_FIXTURES = [
  ['flowchart', 'flowchart LR\nA[Alphabetic label] --> B\n'],
  ['class', 'classDiagram\nclass A {\n+longAlphabeticalMemberNameUsedForMeasurement\n}\n'],
  ['er', 'erDiagram\nA {\nstring longAlphabeticalAttributeNameUsedForMeasurement\n}\n'],
  ['requirement', 'requirementDiagram\nrequirement R {\ntext: long alphabetical field text used for measurement\n}\n'],
].map(([kind, body]) => ({
  file: `configured-font/${kind}`,
  text: `---\nconfig:\n  fontFamily: 'Custom & <Font>'\n---\n${body}`,
  font: 'Custom & <Font>',
  ops: CONFIG_OPS,
  accepted: true,
}));
CONFIG_FIXTURES.push({
  file: 'configured-aliases',
  warnings: ['unknown config key quadrantChart.typo', 'unknown config key wardley-beta.typo'],
  text: '---\nconfig:\n  quadrantChart: {typo: true}\n  wardley-beta: {typo: true}\n---\nflowchart\nA\n',
  ops: OPS,
  accepted: true,
});

const LINT_POLICY = {
  severity: { 'flowchart/prefer-flowchart': 'error' },
};

const CONTRACT_FIXTURES = [
  {
    file: 'contract/dark-svg-background',
    text: 'flowchart LR\nA[Start] --> B[Done]\n',
    accepted: true,
    ops: [
      {
        name: 'render_svg',
        optionsJson: JSON.stringify({ theme: 'elegant-dark', background: '#101418' }),
        args: ['render', '-e', 'svg', '-t', 'elegant-dark', '-b', '#101418'],
      },
    ],
  },
  {
    file: 'contract/lint-policy-error',
    text: 'graph LR\nA --> B\n',
    accepted: false,
    ops: [
      {
        name: 'lint',
        optionsJson: JSON.stringify({ lint: LINT_POLICY }),
        emdJson: JSON.stringify({ lint: LINT_POLICY }),
        args: ['lint', '--output-format', 'json', '-'],
      },
    ],
  },
  {
    file: 'contract/fix-safe-once',
    text: 'flowchart LR\n  A -> B\n',
    accepted: true,
    expectedApplied: 1,
    expectedOutput: 'flowchart LR\n  A --> B\n',
    ops: [
      {
        name: 'fix',
        optionsJson: '{}',
        args: ['lint', '--fix', '-'],
      },
    ],
  },
  {
    file: 'contract/fix-noop-second',
    text: 'flowchart LR\n  A --> B\n',
    accepted: true,
    expectedApplied: 0,
    expectedOutput: 'flowchart LR\n  A --> B\n',
    ops: [
      {
        name: 'fix',
        optionsJson: '{}',
        args: ['lint', '--fix', '-'],
      },
    ],
  },
  {
    file: 'contract/known-rejection',
    text: 'flowchart LR\nA -->\n',
    accepted: false,
    ops: [...OPS, { name: 'render_svg', args: ['render', '-e', 'svg', '-t', 'elegant-light'] }],
  },
  {
    file: 'contract/version',
    text: '',
    accepted: true,
    ops: [{ name: 'version', args: ['--version'] }],
  },
];

const PAIRS = [
  ['go-wasm', 'emd-go'],
  ['rust-wasm', 'emd-rs'],
  ['go-wasm', 'rust-wasm'],
  ['emd-go', 'emd-rs'],
];

const MAX_REPORTED = 20;

function fail(message) {
  process.stderr.write(`wasm-parity: ${message}\n`);
  process.exit(2);
}

function parseEvery(argv) {
  const index = argv.indexOf('--every');
  if (index < 0) {
    return 10;
  }
  const value = Number(argv[index + 1]);
  if (!Number.isInteger(value) || value < 1) {
    fail('--every needs a positive integer');
  }
  return value;
}

export function corpusFiles(repositoryRoot = root) {
  const result = spawnSync(
    'git',
    ['ls-files', '-z', '--', 'corpus/*.mmd', ':!corpus/_out-of-scope/*', ':!corpus/termgfx/*'],
    { cwd: repositoryRoot, encoding: 'utf8', maxBuffer: 1 << 24 },
  );
  if (result.error !== undefined || result.status !== 0) {
    throw new Error(`cannot list tracked corpus fixtures: ${result.error?.message ?? result.stderr.trim()}`);
  }
  return result.stdout
    .split('\0')
    .filter((path) => path !== '')
    .sort((a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b)));
}

function sleep(ms) {
  return new Promise((resolvePromise) => {
    setTimeout(resolvePromise, ms);
  });
}

async function loadGo() {
  const loader = readFileSync(join(goDir, 'wasm_exec.js'), 'utf8');
  vm.runInThisContext(loader, { filename: 'wasm_exec.js' });
  const go = new globalThis.Go();
  const bytes = readFileSync(join(goDir, 'emd-go.wasm'));
  const { instance } = await WebAssembly.instantiate(bytes, go.importObject);
  go.run(instance).then(
    () => fail('the Go runtime exited'),
    (error) => fail(`the Go runtime stopped: ${error}`),
  );
  for (let waited = 0; typeof globalThis.emdCall !== 'function'; waited += 5) {
    if (waited > 10_000) {
      fail('emdCall was not registered by the Go engine within 10 seconds');
    }
    await sleep(5);
  }
  const call = globalThis.emdCall;
  return (op, source, optionsJson) => call(op, source, optionsJson);
}

async function loadRust() {
  const module = await import(pathToFileURL(join(rustDir, 'elegant_mermaid_wasm.js')).href);
  const bytes = readFileSync(join(rustDir, 'elegant_mermaid_wasm_bg.wasm'));
  await module.default({ module_or_path: bytes });
  return (op, source, optionsJson) => module.emdCall(op, source, optionsJson);
}

export function runWasm(call, op, source, optionsJson = '{}') {
  try {
    const response = JSON.parse(call(op, source, optionsJson));
    if (
      typeof response.ok !== 'boolean' ||
      typeof response.output !== 'string' ||
      !Array.isArray(response.diagnostics) ||
      !Number.isInteger(response.applied) ||
      response.applied < 0
    ) {
      return { error: 'response lacks valid ok, output, diagnostics, or applied' };
    }
    if (op !== 'fix' && response.applied !== 0) {
      return { error: `non-fix op ${op} returned applied=${response.applied}` };
    }
    return {
      ok: response.ok,
      output: Buffer.from(response.output, 'utf8'),
      diagnostics: response.diagnostics,
      applied: response.applied,
    };
  } catch (error) {
    return { error: String(error) };
  }
}

export function runNative(binary, args, input, cwd, emdJson = undefined) {
  const configPath = join(cwd, 'emd.json');
  if (emdJson !== undefined) {
    writeFileSync(configPath, emdJson, 'utf8');
  }
  try {
    const result = spawnSync(binary, args, { input, cwd, maxBuffer: 1 << 28 });
    if (result.error) {
      return { error: String(result.error) };
    }
    if (result.signal !== null || typeof result.status !== 'number') {
      return { error: `terminated by signal ${result.signal ?? 'unknown'}` };
    }
    if (result.status !== 0 && result.status !== 1) {
      return { error: `unexpected native exit status ${result.status}: ${result.stderr.toString('utf8').trim()}` };
    }
    return { ok: result.status === 0, output: result.stdout };
  } finally {
    if (emdJson !== undefined) {
      try {
        unlinkSync(configPath);
      } catch {}
    }
  }
}

export function diagnosticSummary(diagnostics) {
  if (!Array.isArray(diagnostics)) {
    return null;
  }
  const out = [];
  for (const d of diagnostics) {
    if (
      typeof d !== 'object' ||
      d === null ||
      typeof d.code !== 'string' ||
      typeof d.severity !== 'string' ||
      typeof d.span !== 'object' ||
      d.span === null ||
      !Number.isInteger(d.span.start) ||
      !Number.isInteger(d.span.end)
    ) {
      return null;
    }
    out.push({ code: d.code, severity: d.severity, start: d.span.start, end: d.span.end });
  }
  return out;
}

export function parseNativeDiagnosticsJson(buffer) {
  const parsed = JSON.parse(buffer.toString('utf8'));
  const files = parsed?.files;
  if (!Array.isArray(files) || files.length === 0) {
    return [];
  }
  const summary = diagnosticSummary(files[0].diagnostics);
  if (summary === null) {
    throw new Error('malformed native diagnostics JSON');
  }
  return summary;
}

export function compareObservableContracts({ fixture, op, results, nativeDiagnostics }) {
  const errors = [];
  const goWasm = results['go-wasm'];
  const rustWasm = results['rust-wasm'];

  if (goWasm.error === undefined && rustWasm.error === undefined) {
    if (goWasm.applied !== rustWasm.applied) {
      errors.push(`wasm applied mismatch: go-wasm=${goWasm.applied} vs rust-wasm=${rustWasm.applied}`);
    }
    if (fixture.expectedApplied !== undefined && goWasm.applied !== fixture.expectedApplied) {
      errors.push(`expected applied=${fixture.expectedApplied}, got go-wasm=${goWasm.applied}`);
    }
    const goDiag = diagnosticSummary(goWasm.diagnostics);
    const rustDiag = diagnosticSummary(rustWasm.diagnostics);
    if (goDiag === null) {
      errors.push('go-wasm returned malformed diagnostics');
    } else if (rustDiag === null) {
      errors.push('rust-wasm returned malformed diagnostics');
    } else if (JSON.stringify(goDiag) !== JSON.stringify(rustDiag)) {
      errors.push(`wasm diagnostics mismatch: ${JSON.stringify(goDiag)} vs ${JSON.stringify(rustDiag)}`);
    } else if (nativeDiagnostics !== undefined && JSON.stringify(goDiag) !== JSON.stringify(nativeDiagnostics)) {
      errors.push(
        `wasm vs native diagnostics mismatch: wasm=${JSON.stringify(goDiag)} native=${JSON.stringify(nativeDiagnostics)}`,
      );
    }
  }

  for (const [engine, result] of Object.entries(results)) {
    if (result.error !== undefined) {
      errors.push(`${engine}: ${result.error}`);
      continue;
    }
    if (fixture.accepted === true && !result.ok) {
      errors.push(`${engine}: expected accepted result (ok=true)`);
      continue;
    }
    if (fixture.accepted === false && result.ok) {
      errors.push(`${engine}: expected rejected result (ok=false)`);
      continue;
    }
    if (fixture.expectedOutput !== undefined && result.output.toString('utf8') !== fixture.expectedOutput) {
      errors.push(`${engine}: unexpected output ${JSON.stringify(result.output.toString('utf8'))}`);
    }
    if (op === 'version' && result.output.toString('utf8').trim() === '') {
      errors.push(`${engine}: empty version output`);
    }
    if (fixture.warnings !== undefined && op === 'check') {
      try {
        const diagnostics = JSON.parse(result.output.toString('utf8')).files[0].diagnostics;
        const warnings = diagnostics.filter((diagnostic) => diagnostic.code === 'config/unknown-key');
        if (
          warnings.length !== fixture.warnings.length ||
          warnings.some(
            (warning, index) => warning.severity !== 'warning' || warning.message !== fixture.warnings[index],
          )
        ) {
          errors.push(`${engine}: missing or incorrect authored config warnings`);
        }
      } catch (error) {
        errors.push(`${engine}: invalid configured check report: ${String(error)}`);
      }
    }
    if (fixture.font !== undefined && op === 'layout') {
      try {
        if (JSON.parse(result.output.toString('utf8')).options?.fontFamily !== fixture.font) {
          errors.push(`${engine}: configured font is absent from the layout`);
        }
      } catch (error) {
        errors.push(`${engine}: invalid configured layout: ${String(error)}`);
      }
    }
  }
  return errors;
}

export function samePair(a, b) {
  if (a.error !== undefined || b.error !== undefined) {
    return false;
  }
  return a.ok === b.ok && a.output.equals(b.output);
}

function describeResult(result) {
  if (result.error !== undefined) {
    return `error: ${result.error}`;
  }
  const text = result.output.toString('utf8');
  return `ok=${result.ok} ${result.output.length} bytes ${JSON.stringify(text.slice(0, 80))}`;
}

function expectedNativeDiagnostics(opSpec, inputBuffer, results, scratch) {
  if (opSpec.name === 'explain' || opSpec.name === 'version') {
    return [];
  }
  if (opSpec.name === 'check' || opSpec.name === 'lint') {
    const nativeOut = results['emd-go'];
    if (nativeOut.error !== undefined) {
      return undefined;
    }
    return parseNativeDiagnosticsJson(nativeOut.output);
  }
  if (opSpec.name === 'fix') {
    const fixed = results['emd-go'];
    if (fixed.error !== undefined) {
      return undefined;
    }
    const postLint = runNative(
      binaries['emd-go'],
      ['lint', '--output-format', 'json', '-'],
      fixed.output,
      scratch,
      opSpec.emdJson,
    );
    if (postLint.error !== undefined) {
      return undefined;
    }
    return parseNativeDiagnosticsJson(postLint.output);
  }
  const checkRes = runNative(binaries['emd-go'], ['check', '--output-format', 'json', '-'], inputBuffer, scratch);
  if (checkRes.error !== undefined) {
    return undefined;
  }
  return parseNativeDiagnosticsJson(checkRes.output);
}

async function main() {
  const every = parseEvery(process.argv.slice(2));
  for (const [name, path] of Object.entries(binaries)) {
    if (!existsSync(path)) {
      fail(`${name} is missing at ${path}; run just build`);
    }
  }
  for (const path of [
    join(goDir, 'wasm_exec.js'),
    join(goDir, 'emd-go.wasm'),
    join(rustDir, 'elegant_mermaid_wasm.js'),
    join(rustDir, 'elegant_mermaid_wasm_bg.wasm'),
  ]) {
    if (!existsSync(path)) {
      fail(`${path} is missing; run just playground-wasm`);
    }
  }
  if (!existsSync(corpusDir)) {
    fail(`${corpusDir} is missing`);
  }

  const goCall = await loadGo();
  const rustCall = await loadRust();
  const files = corpusFiles().filter((_, index) => index % every === 0);
  const fixtures = [
    ...files.map((file) => ({ file, text: new TextDecoder().decode(readFileSync(join(root, file))), ops: OPS })),
    ...CONFIG_FIXTURES,
    ...CONTRACT_FIXTURES,
    {
      file: 'explain/duplicate-ids',
      text: 'flowchart/duplicate-ids',
      ops: [{ name: 'explain', args: ['explain', 'flowchart/duplicate-ids'] }],
      accepted: true,
    },
  ];
  const scratch = mkdtempSync(join(tmpdir(), 'emd-wasm-parity-'));
  let differences = 0;
  let reported = 0;
  try {
    for (const fixture of fixtures) {
      const { file, text } = fixture;
      const input = Buffer.from(text, 'utf8');
      for (const opSpec of fixture.ops) {
        const { name, args, optionsJson = '{}', emdJson } = opSpec;
        const results = {
          'go-wasm': runWasm(goCall, name, text, optionsJson),
          'rust-wasm': runWasm(rustCall, name, text, optionsJson),
          'emd-go': runNative(binaries['emd-go'], args, input, scratch, emdJson),
          'emd-rs': runNative(binaries['emd-rs'], args, input, scratch, emdJson),
        };
        let nativeDiagnostics;
        try {
          nativeDiagnostics = expectedNativeDiagnostics(opSpec, input, results, scratch);
        } catch (error) {
          nativeDiagnostics = undefined;
          results['emd-go'] = { error: `native diagnostics parse failed: ${String(error)}` };
        }
        const broken = PAIRS.filter(([a, b]) => !samePair(results[a], results[b]));
        const errors = compareObservableContracts({ fixture, op: name, results, nativeDiagnostics });
        if (broken.length === 0 && errors.length === 0) {
          continue;
        }
        differences += 1;
        if (reported < MAX_REPORTED) {
          reported += 1;
          process.stderr.write(`difference: ${file} ${name}\n`);
          for (const error of errors) {
            process.stderr.write(`  ${error}\n`);
          }
          for (const [a, b] of broken) {
            process.stderr.write(
              `  ${a} vs ${b}\n    ${a}: ${describeResult(results[a])}\n    ${b}: ${describeResult(results[b])}\n`,
            );
          }
        }
      }
    }
  } finally {
    rmSync(scratch, { recursive: true, force: true });
  }
  process.stdout.write(`compared ${fixtures.length}, differences ${differences}\n`);
  process.exit(differences > 0 ? 1 : 0);
}

if (process.argv[1] !== undefined && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((error) => fail(String(error?.stack ?? error)));
}
