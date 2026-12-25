import { type Diagnostic, isDiagnostic } from './diagnostics';

export interface EmdResponse {
  ok: boolean;
  output: string;
  diagnostics: Diagnostic[];
  applied: number;
}

function parseEnvelope(raw: string): Record<string, unknown> | null {
  let value: unknown;
  try {
    value = JSON.parse(raw);
  } catch {
    return null;
  }
  if (typeof value !== 'object' || value === null) {
    return null;
  }
  const record = value as Record<string, unknown>;
  if (
    typeof record.ok !== 'boolean' ||
    typeof record.output !== 'string' ||
    !Array.isArray(record.diagnostics) ||
    !record.diagnostics.every(isDiagnostic)
  ) {
    return null;
  }
  return record;
}

export function parseResponse(raw: string): EmdResponse | null {
  const record = parseEnvelope(raw);
  if (record === null) {
    return null;
  }
  const applied = typeof record.applied === 'number' && Number.isInteger(record.applied) ? record.applied : 0;
  return {
    ok: record.ok as boolean,
    output: record.output as string,
    diagnostics: record.diagnostics as Diagnostic[],
    applied,
  };
}

export function parseFixResponse(raw: string, input: string): EmdResponse | null {
  const record = parseEnvelope(raw);
  if (record === null || record.ok !== true) {
    return null;
  }
  if (typeof record.applied !== 'number' || !Number.isInteger(record.applied) || record.applied < 0) {
    return null;
  }
  const output = record.output as string;
  if (record.applied === 0 && output !== input) {
    return null;
  }
  return {
    ok: true,
    output,
    diagnostics: record.diagnostics as Diagnostic[],
    applied: record.applied,
  };
}
