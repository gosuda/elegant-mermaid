import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import type { Diagnostic, LintConfig } from '../src/types.js';

const BIN = process.env['EMD_BIN'] ?? fileURLToPath(new URL('../../bin/emd-rs', import.meta.url));

/** The stdout of the native CLI on `input`, run in an empty folder that holds only `emd.json` when `lint` is given. */
export function cli(args: readonly string[], input: string, lint?: LintConfig): string {
  const dir = mkdtempSync(join(tmpdir(), 'emd-web-'));
  try {
    if (lint !== undefined) {
      writeFileSync(join(dir, 'emd.json'), JSON.stringify({ lint }));
    }
    const result = spawnSync(BIN, args, { cwd: dir, input, encoding: 'utf8' });
    if (result.error !== undefined) {
      throw result.error;
    }
    return result.stdout;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** The diagnostics of `emd check` or `emd lint` in JSON output. */
export function cliDiagnostics(command: 'check' | 'lint', input: string, lint?: LintConfig): Diagnostic[] {
  return JSON.parse(cli([command, '--output-format', 'json', '-'], input, lint)).files[0].diagnostics;
}
