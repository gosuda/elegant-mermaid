import type { EngineId } from './protocol';

export type Severity = 'error' | 'warning' | 'info';

export interface ByteSpan {
  start: number;
  end: number;
}

export interface DiagnosticEdit {
  span: ByteSpan;
  new_text: string;
}

export interface DiagnosticFix {
  title: string;
  safety: 'safe' | 'unsafe';
  edits: DiagnosticEdit[];
}

export interface Diagnostic {
  code: string;
  severity: Severity;
  message: string;
  span: ByteSpan;
  line: number;
  column: number;
  end_line: number;
  end_column: number;
  related: unknown[];
  help: string;
  fixes: DiagnosticFix[];
}

export type EngineLabel = 'Go' | 'Rust' | 'Go and Rust';

export interface EngineDiagnostics {
  diagnostics: Diagnostic[];
  source: string;
}

export interface DiagnosticDisagreement {
  goSeverity: Severity;
  rustSeverity: Severity;
  fixOwner: EngineLabel | null;
  summary: string;
}

export interface MergedDiagnostic {
  engine: EngineLabel;
  diagnostic: Diagnostic;
  source: string;
  disagreement?: DiagnosticDisagreement;
}

export interface EditorTextEdit {
  from: number;
  to: number;
  newText: string;
}

export interface EditorFix {
  title: string;
  edits: EditorTextEdit[];
}

export interface EditorRange {
  from: number;
  to: number;
  severity: Severity;
  message: string;
  source: string;
  document: string;
  code: string;
  help: string;
  fixes: EditorFix[];
  unsafeSuggestions: string[];
}

const SEVERITIES: readonly string[] = ['error', 'warning', 'info'];
const SEVERITY_RANK: Record<Severity, number> = { error: 0, warning: 1, info: 2 };

function isSpan(value: unknown): value is ByteSpan {
  if (typeof value !== 'object' || value === null) {
    return false;
  }
  const span = value as Record<string, unknown>;
  return Number.isInteger(span.start) && Number.isInteger(span.end);
}

function isFix(value: unknown): value is DiagnosticFix {
  if (typeof value !== 'object' || value === null) {
    return false;
  }
  const fix = value as Record<string, unknown>;
  return (
    typeof fix.title === 'string' &&
    (fix.safety === 'safe' || fix.safety === 'unsafe') &&
    Array.isArray(fix.edits) &&
    fix.edits.every((edit) => {
      if (typeof edit !== 'object' || edit === null) {
        return false;
      }
      const candidate = edit as Record<string, unknown>;
      return isSpan(candidate.span) && typeof candidate.new_text === 'string';
    })
  );
}

export function isDiagnostic(value: unknown): value is Diagnostic {
  if (typeof value !== 'object' || value === null) {
    return false;
  }
  const record = value as Record<string, unknown>;
  return (
    typeof record.code === 'string' &&
    typeof record.severity === 'string' &&
    SEVERITIES.includes(record.severity) &&
    typeof record.message === 'string' &&
    isSpan(record.span) &&
    Number.isInteger(record.line) &&
    Number.isInteger(record.column) &&
    Number.isInteger(record.end_line) &&
    Number.isInteger(record.end_column) &&
    Array.isArray(record.related) &&
    typeof record.help === 'string' &&
    Array.isArray(record.fixes) &&
    record.fixes.every(isFix)
  );
}

export function emptySourceDiagnostic(): Diagnostic {
  return {
    code: 'common/empty-source',
    severity: 'error',
    message: 'source is empty',
    span: { start: 0, end: 0 },
    line: 1,
    column: 1,
    end_line: 1,
    end_column: 1,
    related: [],
    help: 'add a diagram header, for example flowchart',
    fixes: [],
  };
}

export function diagnosticsMatch(go: EngineDiagnostics | null, rust: EngineDiagnostics | null): boolean {
  return (
    go !== null &&
    rust !== null &&
    go.source === rust.source &&
    JSON.stringify(go.diagnostics) === JSON.stringify(rust.diagnostics)
  );
}

function sameDiagnostic(a: Diagnostic, b: Diagnostic): boolean {
  return a.code === b.code && a.span.start === b.span.start && a.span.end === b.span.end && a.message === b.message;
}

function compareText(a: string, b: string): number {
  if (a === b) {
    return 0;
  }
  return a < b ? -1 : 1;
}

function mergePair(goDiag: Diagnostic, rustDiag: Diagnostic, source: string): MergedDiagnostic {
  const sameSeverity = goDiag.severity === rustDiag.severity;
  const sameFixes = JSON.stringify(goDiag.fixes) === JSON.stringify(rustDiag.fixes);
  if (sameSeverity && sameFixes) {
    return { engine: 'Go and Rust', diagnostic: goDiag, source };
  }
  const primarySeverity =
    SEVERITY_RANK[goDiag.severity] <= SEVERITY_RANK[rustDiag.severity] ? goDiag.severity : rustDiag.severity;
  const goHasFixes = goDiag.fixes.length > 0;
  const rustHasFixes = rustDiag.fixes.length > 0;
  let fixOwner: EngineLabel | null = null;
  if (goHasFixes && rustHasFixes) {
    fixOwner = sameFixes ? 'Go and Rust' : 'Go';
  } else if (goHasFixes) {
    fixOwner = 'Go';
  } else if (rustHasFixes) {
    fixOwner = 'Rust';
  }
  const fixes = goHasFixes ? goDiag.fixes : rustDiag.fixes;
  const goTag = `Go: ${goDiag.severity}${goHasFixes ? ' (fix)' : ''}`;
  const rustTag = `Rust: ${rustDiag.severity}${rustHasFixes ? ' (fix)' : ''}`;
  return {
    engine: 'Go and Rust',
    diagnostic: { ...goDiag, severity: primarySeverity, fixes },
    source,
    disagreement: {
      goSeverity: goDiag.severity,
      rustSeverity: rustDiag.severity,
      fixOwner,
      summary: `${goTag} · ${rustTag}`,
    },
  };
}

export function mergeDiagnostics(go: EngineDiagnostics | null, rust: EngineDiagnostics | null): MergedDiagnostic[] {
  const merged: MergedDiagnostic[] = [];
  const matched = new Set<number>();
  const rustList = rust?.diagnostics ?? [];
  for (const diagnostic of go?.diagnostics ?? []) {
    const peerIndex = rustList.findIndex((peer, index) => !matched.has(index) && sameDiagnostic(diagnostic, peer));
    const peer = peerIndex >= 0 ? rustList[peerIndex] : undefined;
    if (peerIndex >= 0 && peer !== undefined) {
      matched.add(peerIndex);
      merged.push(mergePair(diagnostic, peer, go?.source ?? ''));
    } else {
      merged.push({ engine: 'Go', diagnostic, source: go?.source ?? '' });
    }
  }
  rustList.forEach((diagnostic, index) => {
    if (!matched.has(index)) {
      merged.push({ engine: 'Rust', diagnostic, source: rust?.source ?? '' });
    }
  });
  const rank: Record<EngineLabel, number> = { 'Go and Rust': 0, Go: 1, Rust: 2 };
  return merged
    .map((item, index) => ({ item, index }))
    .sort(
      (a, b) =>
        a.item.diagnostic.span.start - b.item.diagnostic.span.start ||
        compareText(a.item.diagnostic.code, b.item.diagnostic.code) ||
        rank[a.item.engine] - rank[b.item.engine] ||
        a.index - b.index,
    )
    .map(({ item }) => item);
}

export function accessibleName(item: MergedDiagnostic): string {
  const { diagnostic, engine, disagreement } = item;
  const base = `${engine} ${diagnostic.severity} ${diagnostic.code}, line ${diagnostic.line}, column ${diagnostic.column}: ${diagnostic.message}`;
  return disagreement !== undefined ? `${base} (${disagreement.summary})` : base;
}

export function selectionLabel(engines: readonly EngineId[]): EngineLabel {
  if (engines.length === 2) {
    return 'Go and Rust';
  }
  return engines[0] === 'rust' ? 'Rust' : 'Go';
}

export class ByteIndex {
  readonly #utf16: Uint32Array;
  readonly #boundary: Uint8Array;
  readonly #length: number;

  constructor(text: string) {
    let bytes = 0;
    for (const character of text) {
      bytes += utf8Length(character.charCodeAt(0), character.length);
    }
    this.#utf16 = new Uint32Array(bytes + 1);
    this.#boundary = new Uint8Array(bytes + 1);
    this.#length = text.length;
    let byte = 0;
    let unit = 0;
    for (const character of text) {
      const width = utf8Length(character.charCodeAt(0), character.length);
      this.#boundary[byte] = 1;
      for (let step = 0; step < width; step += 1) {
        this.#utf16[byte + step] = unit;
      }
      byte += width;
      unit += character.length;
    }
    this.#utf16[bytes] = unit;
    this.#boundary[bytes] = 1;
  }

  isBoundary(byteOffset: number): boolean {
    return (
      Number.isInteger(byteOffset) &&
      byteOffset >= 0 &&
      byteOffset < this.#boundary.length &&
      this.#boundary[byteOffset] === 1
    );
  }

  isValidSpan(start: number, end: number): boolean {
    return this.isBoundary(start) && this.isBoundary(end) && start <= end;
  }

  utf16(byteOffset: number): number {
    if (byteOffset <= 0) {
      return 0;
    }
    if (byteOffset >= this.#utf16.length) {
      return this.#length;
    }
    return this.#utf16[byteOffset] ?? this.#length;
  }
}

function utf8Length(first: number, utf16Units: number): number {
  if (utf16Units === 2) {
    return 4;
  }
  if (first < 0x80) {
    return 1;
  }
  if (first < 0x800) {
    return 2;
  }
  return 3;
}

export function validSafeFixes(
  fixes: readonly DiagnosticFix[],
  index: ByteIndex,
  docLength = Number.POSITIVE_INFINITY,
): EditorFix[] {
  const valid: EditorFix[] = [];
  for (const fix of fixes) {
    if (fix.safety !== 'safe' || fix.edits.length === 0) {
      continue;
    }
    if (!fix.edits.every((edit) => index.isValidSpan(edit.span.start, edit.span.end))) {
      continue;
    }
    const sorted = [...fix.edits].sort((a, b) => a.span.start - b.span.start || a.span.end - b.span.end);
    let overlaps = false;
    for (let i = 1; i < sorted.length; i += 1) {
      const prev = sorted[i - 1];
      const next = sorted[i];
      if (
        prev !== undefined &&
        next !== undefined &&
        (prev.span.end > next.span.start || (prev.span.start === next.span.start && prev.span.end === next.span.end))
      ) {
        overlaps = true;
        break;
      }
    }
    if (overlaps) {
      continue;
    }
    const edits = sorted.map((edit) => ({
      from: index.utf16(edit.span.start),
      to: index.utf16(edit.span.end),
      newText: edit.new_text,
    }));
    if (edits.some((edit) => edit.to > docLength)) {
      continue;
    }
    valid.push({ title: fix.title, edits });
  }
  return valid;
}

export function safeFixesForItem(item: MergedDiagnostic): EditorFix[] {
  return validSafeFixes(item.diagnostic.fixes, new ByteIndex(item.source));
}

export function hasValidSafeFix(items: readonly MergedDiagnostic[], currentSource?: string): boolean {
  let cached: { text: string; index: ByteIndex } | null = null;
  const indexFor = (text: string): ByteIndex => {
    if (cached === null || cached.text !== text) {
      cached = { text, index: new ByteIndex(text) };
    }
    return cached.index;
  };
  return items.some(
    (item) =>
      (currentSource === undefined || item.source === currentSource) &&
      validSafeFixes(item.diagnostic.fixes, indexFor(item.source)).length > 0,
  );
}

export function editorRanges(items: readonly MergedDiagnostic[], docLength: number): EditorRange[] {
  let cached: { text: string; index: ByteIndex } | null = null;
  const indexFor = (text: string): ByteIndex => {
    if (cached === null || cached.text !== text) {
      cached = { text, index: new ByteIndex(text) };
    }
    return cached.index;
  };
  return items.map(({ diagnostic, engine, source }) => {
    const index = indexFor(source);
    const offset = (byte: number): number => Math.min(index.utf16(byte), docLength);
    const from = offset(diagnostic.span.start);
    const to = Math.max(offset(diagnostic.span.end), from);
    return {
      from,
      to,
      severity: diagnostic.severity,
      message: `${diagnostic.code}: ${diagnostic.message}`,
      source: engine,
      document: source,
      code: diagnostic.code,
      help: diagnostic.help,
      fixes: validSafeFixes(diagnostic.fixes, index, docLength),
      unsafeSuggestions: diagnostic.fixes.filter((fix) => fix.safety === 'unsafe').map((fix) => fix.title),
    };
  });
}
