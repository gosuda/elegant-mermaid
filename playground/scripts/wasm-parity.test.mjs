import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { chmodSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { compareObservableContracts, corpusFiles, runNative, runWasm } from './wasm-parity.mjs';

test('corpus selection is sorted, tracked, and excludes out-of-scope fixtures', (t) => {
  const root = mkdtempSync(join(tmpdir(), 'emd-corpus-list-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  execFileSync('git', ['init', '--quiet', root]);
  for (const directory of ['flowchart', 'state', '_out-of-scope', 'termgfx']) {
    mkdirSync(join(root, 'corpus', directory), { recursive: true });
    writeFileSync(join(root, 'corpus', directory, 'b.mmd'), 'flowchart LR\n A --> B\n');
  }
  writeFileSync(join(root, 'corpus', 'flowchart', 'a.mmd'), 'flowchart LR\n C --> D\n');
  writeFileSync(join(root, 'corpus', 'flowchart', 'notes.txt'), 'not a fixture');
  execFileSync('git', ['-C', root, 'add', 'corpus']);
  writeFileSync(join(root, 'corpus', 'flowchart', 'untracked.mmd'), 'flowchart LR\n');
  assert.deepEqual(corpusFiles(root), ['corpus/flowchart/a.mmd', 'corpus/flowchart/b.mmd', 'corpus/state/b.mmd']);
});

test('an exported tree fails instead of silently reporting no fixtures', (t) => {
  const root = mkdtempSync(join(tmpdir(), 'emd-exported-tree-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  mkdirSync(join(root, 'corpus'));
  writeFileSync(join(root, 'corpus', 'untracked.mmd'), 'flowchart LR\n');
  assert.throws(() => corpusFiles(root), /cannot list tracked corpus fixtures/);
});

test('changing a single diagnostic span or applied fix count breaks observable parity', () => {
  const baseDiag = {
    code: 'flowchart/prefer-flowchart',
    severity: 'warning',
    message: 'use flowchart',
    span: { start: 0, end: 5 },
    line: 1,
    column: 1,
    end_line: 1,
    end_column: 6,
    related: [],
    help: '',
    fixes: [],
  };
  const shiftedDiag = { ...baseDiag, span: { start: 0, end: 4 } };

  const makeWasm = (diagnostics, applied = 0, output = 'flowchart LR\nA --> B\n', ok = true) =>
    runWasm(
      () => JSON.stringify({ ok, output, diagnostics, applied }),
      applied > 0 ? 'fix' : 'lint',
      'graph LR\nA --> B\n',
    );

  // Control passes when spans and applied counts match
  assert.deepEqual(
    compareObservableContracts({
      fixture: { accepted: true, expectedApplied: 1 },
      op: 'fix',
      results: {
        'go-wasm': makeWasm([], 1),
        'rust-wasm': makeWasm([], 1),
        'emd-go': { ok: true, output: Buffer.from('flowchart LR\nA --> B\n') },
        'emd-rs': { ok: true, output: Buffer.from('flowchart LR\nA --> B\n') },
      },
      nativeDiagnostics: [],
    }),
    [],
  );

  // Single diagnostic span mismatch against native or between WASM engines fails
  const spanErrors = compareObservableContracts({
    fixture: { accepted: true },
    op: 'lint',
    results: {
      'go-wasm': makeWasm([baseDiag], 0, '{}'),
      'rust-wasm': makeWasm([shiftedDiag], 0, '{}'),
      'emd-go': { ok: true, output: Buffer.from('{}') },
      'emd-rs': { ok: true, output: Buffer.from('{}') },
    },
    nativeDiagnostics: [{ code: 'flowchart/prefer-flowchart', severity: 'warning', start: 0, end: 5 }],
  });
  assert(
    spanErrors.some((e) => e.includes('diagnostics mismatch')),
    `expected span mismatch error, got ${spanErrors}`,
  );

  // Single applied count mismatch fails
  const appliedErrors = compareObservableContracts({
    fixture: { accepted: true, expectedApplied: 1 },
    op: 'fix',
    results: {
      'go-wasm': makeWasm([], 1),
      'rust-wasm': makeWasm([], 2),
      'emd-go': { ok: true, output: Buffer.from('flowchart LR\nA --> B\n') },
      'emd-rs': { ok: true, output: Buffer.from('flowchart LR\nA --> B\n') },
    },
    nativeDiagnostics: [],
  });
  assert(
    appliedErrors.some((e) => e.includes('applied mismatch')),
    `expected applied mismatch error, got ${appliedErrors}`,
  );
});

test('a native child terminated by a signal fails even on rejected input', (t) => {
  const scratch = mkdtempSync(join(tmpdir(), 'emd-signal-test-'));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const crashingBin = join(scratch, 'crash.sh');
  writeFileSync(crashingBin, '#!/usr/bin/env sh\nkill -TERM $$\n', 'utf8');
  chmodSync(crashingBin, 0o755);

  const crashed = runNative(crashingBin, ['check', '-'], Buffer.from('flowchart LR\nA -->\n'), scratch);
  assert(crashed.error?.includes('signal'), `expected signal error, got ${JSON.stringify(crashed)}`);

  const errors = compareObservableContracts({
    fixture: { accepted: false },
    op: 'check',
    results: {
      'go-wasm': { ok: false, output: Buffer.from(''), diagnostics: [], applied: 0 },
      'rust-wasm': { ok: false, output: Buffer.from(''), diagnostics: [], applied: 0 },
      'emd-go': crashed,
      'emd-rs': { ok: false, output: Buffer.from('') },
    },
    nativeDiagnostics: [],
  });
  assert(
    errors.some((e) => e.includes('emd-go') && e.includes('signal')),
    `expected rejected input signal failure, got ${errors}`,
  );
});
