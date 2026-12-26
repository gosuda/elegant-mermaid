<script lang="ts">
import { onMount } from 'svelte';
import { resolve } from '$app/paths';
import { BUILD_VERSION, ENGINE_URLS, engineUrl } from '../lib/assets';
import { type Comparison, compare, type EngineAnswers, excerpt } from '../lib/compare';
import { debounce } from '../lib/debounce';
import {
  CHARSETS,
  type Charset,
  COPY_OK,
  COPY_REFUSED,
  COPY_UNSUPPORTED,
  DEFAULT_SOURCE,
  EMPTY_MESSAGE,
  INVALID_LINK_MESSAGE,
  THEMES,
} from '../lib/defaults';
import {
  diagnosticsMatch,
  editorRanges,
  emptySourceDiagnostic,
  hasValidSafeFix,
  type MergedDiagnostic,
  mergeDiagnostics,
  selectionLabel,
} from '../lib/diagnostics';
import Editor from '../lib/Editor.svelte';
import EnginePane from '../lib/EnginePane.svelte';
import {
  EngineClient,
  type EngineSnapshot,
  IDLE_SNAPSHOT,
  isCancelledError,
  isSupersededError,
} from '../lib/engine-client';
import { createEngineWorker } from '../lib/engine-worker-factory';
import { createExplanationCache } from '../lib/explain';
import ProblemsPanel from '../lib/ide/ProblemsPanel.svelte';
import StatusBar from '../lib/ide/StatusBar.svelte';
import { INITIAL_TEXT } from '../lib/initial-text';
import { optionsJson, type RenderOptions } from '../lib/options';
import { ANSWER_OPS, type AnswerOp, DEBOUNCE_MS, ENGINE_IDS, ENGINE_NAME, type EngineId } from '../lib/protocol';
import { radarLegendFit, radarMarkers } from '../lib/radar';
import { parseFixResponse, parseResponse } from '../lib/response';
import { RevisionGuard } from '../lib/revision';
import samples from '../lib/samples.json';
import {
  compressionSupported,
  decodeShare,
  encodeShare,
  fragmentPayload,
  type SharePayload,
  shareUrl,
} from '../lib/share';
import { type EngineView, emptyView, failureText, nextTab, type RenderTime, TABS, type TabId } from '../lib/view';

type EngineChoice = EngineId | 'both';

interface Job extends RenderOptions {
  revision: number;
  source: string;
}

const guard = new RevisionGuard();
const clients: Partial<Record<EngineId, EngineClient>> = {};
const dispatched: Record<EngineId, number> = { go: 0, rust: 0 };
const sampleText = INITIAL_TEXT !== '' ? INITIAL_TEXT : 'Engines are loading. Output appears here.';
const DEFAULT_SHARE: SharePayload = {
  src: DEFAULT_SOURCE,
  opt: { theme: 'elegant-light', background: null, charset: 'unicode', max_width: null },
};

let source = $state(DEFAULT_SHARE.src);
let theme = $state<string>(DEFAULT_SHARE.opt.theme);
let charset = $state<Charset>(DEFAULT_SHARE.opt.charset);
let background = $state<string | null>(DEFAULT_SHARE.opt.background);
let maxWidth = $state<number | null>(DEFAULT_SHARE.opt.max_width);
let engineChoice = $state<EngineChoice>('rust');
let tab = $state<TabId>('svg');
let latest = $state(0);
let issued = $state<Job | null>(null);
let message = $state('');
let showSample = $state(true);
let sharedUrl = $state<string | null>(null);
let fixing = $state(false);
let editGeneration = $state(0);
let bootDone = false;
let hashRevision = 0;
let disposed = false;
let snapshots = $state<Record<EngineId, EngineSnapshot>>({ go: IDLE_SNAPSHOT, rust: IDLE_SNAPSHOT });
let engineVersions = $state<Record<EngineId, string>>({ go: BUILD_VERSION, rust: BUILD_VERSION });
let views = $state<Record<EngineId, EngineView>>({ go: emptyView(), rust: emptyView() });
let svgUrls = $state<Record<EngineId, string | null>>({ go: null, rust: null });
let editor: ReturnType<typeof Editor> | undefined = $state();
let activeProblem = $state(-1);
let renderTimes = $state<Record<EngineId, RenderTime>>({ go: 'idle', rust: 'idle' });
let diagnosticErrors = $state<Record<EngineId, string | null>>({ go: null, rust: null });
const tabButtons: Partial<Record<TabId, HTMLButtonElement>> = {};

const selected = $derived<EngineId[]>(engineChoice === 'both' ? ['go', 'rust'] : [engineChoice]);
const issuedEmpty = $derived(issued !== null && issued.source === '');
const currentInput = $derived(
  issued !== null &&
    issued.source === source &&
    issued.theme === theme &&
    issued.charset === charset &&
    issued.background === background &&
    issued.maxWidth === maxWidth,
);
const sampleKind = $derived(samples.find((entry) => entry.source === source)?.kind ?? '');
const fixEngine = $derived<EngineId>(
  selected.includes('go') && snapshots.go.state === 'ready' && diagnosticErrors.go === null
    ? 'go'
    : selected.includes('rust')
      ? 'rust'
      : 'go',
);
const failed = $derived(ENGINE_IDS.filter((id) => snapshots[id].state === 'error'));

const merged = $derived.by<MergedDiagnostic[]>(() => {
  if (issuedEmpty) {
    return [{ engine: selectionLabel(selected), diagnostic: emptySourceDiagnostic(), source: '' }];
  }
  return mergeDiagnostics(
    selected.includes('go') ? views.go.diagnostics : null,
    selected.includes('rust') ? views.rust.diagnostics : null,
  );
});

const diagnosticsError = $derived.by(() => {
  const failures = selected.map((id) => diagnosticErrors[id]).filter((failure): failure is string => failure !== null);
  if (failures.length > 0) {
    return failures.join(' ');
  }
  if (!issuedEmpty && selected.every((id) => failed.includes(id))) {
    return 'No engine is available to check the source.';
  }
  return null;
});
const diagnosticsChecking = $derived.by(() => {
  const job = issued;
  if (issuedEmpty || job === null || job.source !== source) {
    return job === null || job.source !== source;
  }
  return selected.some(
    (id) =>
      snapshots[id].state !== 'error' &&
      diagnosticErrors[id] === null &&
      (views[id].diagnostics === null || views[id].diagnostics.source !== job.source),
  );
});
const diagnosticsParityWarning = $derived(
  engineChoice === 'both' &&
    snapshots.go.state === 'ready' &&
    snapshots.rust.state === 'ready' &&
    diagnosticsError === null &&
    !diagnosticsChecking &&
    !issuedEmpty &&
    !diagnosticsMatch(views.go.diagnostics, views.rust.diagnostics),
);
const fixDisabled = $derived(
  snapshots[fixEngine].state !== 'ready' ||
    fixing ||
    !currentInput ||
    diagnosticsChecking ||
    diagnosticErrors[fixEngine] !== null ||
    !hasValidSafeFix(merged, source),
);

const comparison = $derived.by<Comparison>(() => {
  if (engineChoice !== 'both' || latest === 0) {
    return { kind: 'none', text: '' };
  }
  const pendingRevision = currentInput ? latest : latest + 1;
  const empty = currentInput ? issuedEmpty : source === '';
  const answers = (id: EngineId): EngineAnswers => {
    const view = views[id];
    const current = currentInput && view.revision === latest;
    const opTrouble = current && (view.failures?.layout !== undefined || view.failures?.render_text !== undefined);
    return {
      failed: failed.includes(id) || opTrouble,
      layout: current ? (view.answers.layout ?? null) : null,
      text: current ? (view.answers.render_text ?? null) : null,
      svg: current ? (view.answers.render_svg ?? null) : null,
    };
  };
  return compare(answers('go'), answers('rust'), pendingRevision, empty);
});

const difference = $derived(comparison.kind === 'settled' ? comparison.difference : null);

const legendEdit = $derived.by(() => {
  if (tab !== 'svg' || !currentInput || issuedEmpty) return null;
  if (engineChoice === 'both' && (comparison.kind !== 'settled' || comparison.difference !== null)) return null;
  const { layout, render_svg: svg } = views[fixEngine].answers;
  if (!layout?.ok || !layout.output.includes('"radar"') || !svg?.ok || !svg.output) return null;
  for (const id of selected) {
    const view = views[id];
    if (snapshots[id].state !== 'ready' || view.revision !== latest) return null;
    if (!view.answers.render_svg?.ok || view.answers.render_svg.output !== svg.output) return null;
  }
  const markers = radarMarkers(svg.output);
  if (!markers) return null;
  const fit = radarLegendFit(layout.output, markers.count);
  if (!fit || fit.x !== markers.x || fit.y !== markers.y || fit.suggestion === null) return null;
  return { margin: fit.suggestion, count: markers.count };
});

$effect(() => {
  editor?.showDiagnostics(editorRanges(merged, Number.POSITIVE_INFINITY));
});

const schedule = debounce(() => issueRevision(), DEBOUNCE_MS);
const explanationCache = createExplanationCache(() => {
  const engine = fixEngine;
  const client = clients[engine];
  return {
    engine,
    ready: client !== undefined && snapshots[engine].state === 'ready',
    version: engineVersions[engine],
    call: (code: string) => {
      if (client === undefined) {
        return Promise.reject(new Error('the engine is not ready'));
      }
      return client.call('explain', code, '{}', guard.latest, { direct: true });
    },
  };
});

function currentOptions(): RenderOptions {
  return { theme, charset, background, maxWidth };
}

function setSvg(id: EngineId, output: string): void {
  const previous = svgUrls[id];
  if (previous !== null) {
    URL.revokeObjectURL(previous);
  }
  svgUrls[id] = URL.createObjectURL(new Blob([output], { type: 'image/svg+xml' }));
}

function recordOpFailure(id: EngineId, job: Job, op: AnswerOp, failureMessage: string): void {
  if (!guard.accept(job.revision)) {
    return;
  }
  const view = views[id];
  delete view.answers[op];
  view.failures = { ...view.failures, [op]: failureMessage || 'operation failed' };
}

function accept(id: EngineId, job: Job, op: AnswerOp, raw: string): void {
  if (!guard.accept(job.revision)) {
    return;
  }
  const response = parseResponse(raw);
  const view = views[id];
  if (response === null) {
    delete view.answers[op];
    view.failures = { ...view.failures, [op]: 'unreadable response' };
    return;
  }
  if (view.failures?.[op] !== undefined) {
    const nextFailures = { ...view.failures };
    delete nextFailures[op];
    view.failures = nextFailures;
  }
  view.answers[op] = { ok: response.ok, output: response.output };
  if (op === 'check' || response.ok) {
    view.valid[op] = { revision: job.revision, output: response.output };
  }
  if (op === 'render_svg' && response.ok) {
    setSvg(id, response.output);
  }
}

function acceptLint(id: EngineId, job: Job, raw: string, failureMessage = 'unreadable response'): void {
  if (!guard.accept(job.revision)) {
    return;
  }
  const response = parseResponse(raw);
  if (response === null) {
    diagnosticErrors[id] = `The ${ENGINE_NAME[id]} engine could not check this source: ${failureMessage}.`;
    views[id].diagnostics = null;
    return;
  }
  diagnosticErrors[id] = null;
  views[id].diagnostics = { diagnostics: response.diagnostics, source: job.source };
}

async function refreshEngineVersion(id: EngineId): Promise<void> {
  const client = clients[id];
  if (client === undefined || snapshots[id].state !== 'ready') {
    return;
  }
  try {
    const raw = await client.call('version', '', '{}', 0, { direct: true });
    const response = parseResponse(raw);
    if (response?.ok && response.output !== '') {
      engineVersions[id] = `${BUILD_VERSION}:${response.output}`;
    }
  } catch {
    // Keep BUILD_VERSION when version query fails.
  }
}

async function dispatch(id: EngineId, job: Job): Promise<void> {
  const client = clients[id];
  if (client === undefined || !currentInput || dispatched[id] === job.revision) {
    return;
  }
  dispatched[id] = job.revision;
  renderTimes[id] = 'pending';
  const started = performance.now();
  let superseded = false;
  const answers = ANSWER_OPS.map(async (op) => {
    try {
      accept(id, job, op, await client.call(op, job.source, optionsJson(op, job), job.revision));
    } catch (error) {
      if (isSupersededError(error) || isCancelledError(error)) {
        superseded = true;
        return;
      }
      if (snapshots[id].state === 'ready') {
        recordOpFailure(id, job, op, error instanceof Error ? error.message : String(error));
      }
    }
  });
  const lint = (async () => {
    try {
      acceptLint(id, job, await client.call('lint', job.source, '{}', job.revision));
    } catch (error) {
      if (isSupersededError(error) || isCancelledError(error)) {
        superseded = true;
        return;
      }
      if (snapshots[id].state === 'ready') {
        acceptLint(id, job, '', error instanceof Error ? error.message : String(error));
      }
    }
  })();
  answers.push(lint);
  await Promise.all(answers);
  if (
    !superseded &&
    guard.latest === job.revision &&
    snapshots[id].state === 'ready' &&
    dispatched[id] === job.revision
  ) {
    renderTimes[id] = performance.now() - started;
  }
}

function issueRevision(): void {
  schedule.cancel();
  const revision = guard.issue();
  latest = revision;
  const job: Job = { revision, source, ...currentOptions() };
  issued = job;
  activeProblem = -1;
  for (const id of ENGINE_IDS) {
    renderTimes[id] = 'idle';
    diagnosticErrors[id] = null;
    views[id].revision = revision;
    views[id].answers = {};
    views[id].failures = {};
    views[id].diagnostics = null;
  }
  if (job.source === '') {
    return;
  }
  for (const id of selected) {
    if (snapshots[id].state === 'ready') {
      void dispatch(id, job);
    }
  }
}

function onSnapshot(id: EngineId, snapshot: EngineSnapshot): void {
  const previous = snapshots[id];
  snapshots[id] = snapshot;
  if (snapshot.state === 'loading') {
    return;
  }
  showSample = false;
  if (snapshot.state === 'error') {
    dispatched[id] = 0;
    renderTimes[id] = 'idle';
    diagnosticErrors[id] = null;
    views[id].diagnostics = null;
    views[id].answers = {};
    views[id].failures = {};
  } else if (snapshot.state === 'ready' && previous.state !== 'ready') {
    void refreshEngineVersion(id);
    if (bootDone && !currentInput) {
      issueRevision();
    } else if (bootDone && issued !== null && issued.source !== '' && selected.includes(id)) {
      void dispatch(id, issued);
    }
  }
}

function retryEngine(id: EngineId): void {
  tabButtons[tab]?.focus();
  dispatched[id] = 0;
  renderTimes[id] = 'idle';
  diagnosticErrors[id] = null;
  views[id].answers = {};
  views[id].failures = {};
  views[id].diagnostics = null;
  if (snapshots[id].state === 'error') {
    clients[id]?.retry();
  } else {
    clients[id]?.restart();
  }
}

function stopEngine(id: EngineId): void {
  tabButtons[tab]?.focus();
  clients[id]?.stop('stopped before completion');
}

function onSourceChange(text: string): void {
  editGeneration += 1;
  showSample = false;
  source = text;
  if (bootDone) {
    message = '';
    schedule();
  }
}

function selectEngine(choice: EngineChoice): void {
  editGeneration += 1;
  engineChoice = choice;
  for (const id of selected) {
    clients[id]?.start();
    if (bootDone && issued !== null && issued.source !== '' && snapshots[id].state === 'ready') {
      void dispatch(id, issued);
    }
  }
}

function changeOption(apply: () => void): void {
  editGeneration += 1;
  showSample = false;
  apply();
  if (bootDone) {
    schedule();
  }
}

function selectTab(id: TabId): void {
  tab = id;
}

function onTabKey(event: KeyboardEvent): void {
  const target = nextTab(tab, event.key);
  if (target === null) {
    return;
  }
  event.preventDefault();
  tab = target;
  tabButtons[tab]?.focus();
}

/** Puts outside text into the editor and makes `source` the text as the editor holds it, with its line endings. */
function load(text: string): void {
  editGeneration += 1;
  source = editor?.setText(text) ?? text;
}

function chooseSample(kind: string): void {
  const entry = samples.find((candidate) => candidate.kind === kind);
  if (entry !== undefined) {
    load(entry.source);
  }
}

function selectDiagnostic(index: number): void {
  const item = merged[index];
  if (item === undefined) {
    return;
  }
  activeProblem = index;
  const [range] = editorRanges([item], Number.POSITIVE_INFINITY);
  if (range !== undefined) {
    editor?.select(range.from, range.to);
  }
}

function navigateProblem(direction: -1 | 1): void {
  if (merged.length === 0) {
    return;
  }
  const next =
    activeProblem < 0
      ? direction === 1
        ? 0
        : merged.length - 1
      : (activeProblem + direction + merged.length) % merged.length;
  selectDiagnostic(next);
}

function reportQuickFix(title: string): void {
  message = title === '' ? 'No safe quick fix at the cursor.' : `Applied quick fix: ${title}.`;
}

function quickFix(rangeIndex: number, fixIndex: number): void {
  const title = editor?.quickFix(rangeIndex, fixIndex) ?? null;
  message = title === null ? 'No safe quick fix is available.' : `Applied quick fix: ${title}.`;
}

function skipToEditor(event: MouseEvent): void {
  event.preventDefault();
  if (editor?.focus() !== true) {
    document.querySelector<HTMLElement>('#editor pre')?.focus();
  }
}

async function makeLegendRoom(): Promise<void> {
  const job = issued;
  const edit = legendEdit;
  const engine = fixEngine;
  const client = clients[engine];
  if (job === null || edit === null || client === undefined || fixing) return;
  const { margin, count } = edit;
  const prefix = job.source.endsWith('\n') ? job.source : `${job.source}\n`;
  const updated = `${prefix}%%{init: {"radar":{"marginRight":${margin}}}}%%\n`;
  fixing = true;
  try {
    const raw = await client.call('layout', updated, optionsJson('layout', job), job.revision, { direct: true });
    const currentEdit = legendEdit;
    if (
      issued !== job ||
      currentEdit?.margin !== edit.margin ||
      currentEdit.count !== edit.count ||
      fixEngine !== engine ||
      !editor ||
      editor.getText() !== job.source
    )
      return;
    const result = parseResponse(raw);
    const fit = result?.ok ? radarLegendFit(result.output, count) : null;
    if (fit?.margin !== margin || fit.suggestion !== null) {
      message = 'The source is unchanged. Check the radar settings and source length before increasing the margin.';
      return;
    }
    load(updated);
    issueRevision();
    editor.focus();
    message = `Set the radar right margin to ${margin} px. Use Undo in the editor to restore it.`;
  } catch {
    if (
      issued === job &&
      legendEdit?.margin === edit.margin &&
      legendEdit.count === edit.count &&
      fixEngine === engine &&
      snapshots[engine].state === 'ready'
    ) {
      message = 'Could not check the margin. Select Make room for legend to try again.';
    }
  } finally {
    fixing = false;
  }
}

async function applyFix(): Promise<void> {
  const engine = fixEngine;
  const client = clients[engine];
  if (client === undefined || fixing) {
    return;
  }
  const requestGeneration = editGeneration;
  const requestOptions = optionsJson('fix', currentOptions());
  const text = editor?.getText() ?? source;
  fixing = true;
  try {
    const raw = await client.call('fix', text, requestOptions, guard.latest, { direct: true });
    if (
      editGeneration !== requestGeneration ||
      fixEngine !== engine ||
      optionsJson('fix', currentOptions()) !== requestOptions ||
      (editor?.getText() ?? source) !== text
    ) {
      return;
    }
    const response = parseFixResponse(raw, text);
    if (response === null) {
      message = `The ${ENGINE_NAME[engine]} engine returned an unreadable answer.`;
      return;
    }
    if (response.applied === 0 || response.output === text) {
      message = 'No safe fixes to apply.';
      return;
    }
    if (editor !== undefined) {
      load(response.output);
      if (editor.getText() === text) {
        message = 'No safe fixes to apply.';
        return;
      }
    } else {
      load(response.output);
    }
    issueRevision();
    message = `Applied ${response.applied} ${response.applied === 1 ? 'fix' : 'fixes'}.`;
  } catch (error) {
    if (
      editGeneration === requestGeneration &&
      fixEngine === engine &&
      optionsJson('fix', currentOptions()) === requestOptions &&
      (editor?.getText() ?? source) === text
    ) {
      const detail = error instanceof Error ? error.message : String(error);
      message = `The ${ENGINE_NAME[engine]} engine could not apply fixes: ${detail}`;
    }
  } finally {
    fixing = false;
  }
}

function explainDiagnostic(code: string): Promise<string> {
  return explanationCache.explain(code);
}

async function copyLink(): Promise<void> {
  sharedUrl = null;
  let url: string;
  try {
    if (!compressionSupported()) {
      throw new Error('CompressionStream is not available');
    }
    const encoded = await encodeShare({
      src: editor?.getText() ?? source,
      opt: { theme, background, charset, max_width: maxWidth },
    });
    url = shareUrl(window.location.href, encoded);
  } catch (error) {
    message = error instanceof RangeError ? error.message : COPY_UNSUPPORTED;
    return;
  }
  try {
    await navigator.clipboard.writeText(url);
    message = COPY_OK;
  } catch {
    sharedUrl = url;
    message = COPY_REFUSED;
  }
}

function applyShare(payload: SharePayload | null): string {
  const shared = payload ?? DEFAULT_SHARE;
  theme = shared.opt.theme;
  charset = shared.opt.charset;
  background = shared.opt.background;
  maxWidth = shared.opt.max_width;
  load(shared.src);
  return payload === null ? INVALID_LINK_MESSAGE : '';
}

async function decodeFragment(encoded: string): Promise<SharePayload | null> {
  showSample = false;
  return compressionSupported() ? await decodeShare(encoded) : null;
}

async function boot(): Promise<void> {
  let note = '';
  while (!disposed) {
    const revision = ++hashRevision;
    const encoded = fragmentPayload(window.location.hash);
    if (encoded === null) {
      break;
    }
    const payload = await decodeFragment(encoded);
    if (revision === hashRevision) {
      note = applyShare(payload);
      break;
    }
  }
  if (disposed) {
    return;
  }
  bootDone = true;
  issueRevision();
  if (note !== '') {
    message = note;
  }
}

async function followShare(): Promise<void> {
  const revision = ++hashRevision;
  const encoded = fragmentPayload(window.location.hash);
  if (encoded === null || !bootDone) {
    return;
  }
  const payload = await decodeFragment(encoded);
  if (revision !== hashRevision) {
    return;
  }
  const note = applyShare(payload);
  issueRevision();
  message = note;
}

onMount(() => {
  const unsubscribe: (() => void)[] = [];
  for (const id of ENGINE_IDS) {
    const client = new EngineClient({
      id,
      createWorker: createEngineWorker,
      loader: engineUrl(ENGINE_URLS[id].loader),
      wasm: engineUrl(ENGINE_URLS[id].wasm),
    });
    clients[id] = client;
    unsubscribe.push(client.subscribe((snapshot) => onSnapshot(id, snapshot)));
  }
  for (const id of selected) {
    clients[id]?.start();
  }
  void boot();
  return () => {
    disposed = true;
    ++hashRevision;
    schedule.cancel();
    explanationCache.clear();
    for (const stop of unsubscribe) {
      stop();
    }
    for (const id of ENGINE_IDS) {
      clients[id]?.dispose();
      const url = svgUrls[id];
      if (url !== null) {
        URL.revokeObjectURL(url);
      }
    }
  };
});
</script>

<svelte:window onhashchange={() => void followShare()} />

<main>
  <a class="skip" href="#editor" onclick={skipToEditor}>Skip to editor</a>

  <header>
    <h1>Elegant Mermaid</h1>
    <p>Render and compare Mermaid diagrams locally in your browser; source is never uploaded.</p>
    <nav aria-label="More views">
      <a href={resolve('/gallery')}>Example gallery</a>
      <a href={resolve('/live')} data-sveltekit-reload>Use the engine in your own web page</a>
    </nav>
  </header>

  <div class="toolbar" role="group" aria-label="Playground options">
    <label>
      Sample
      <select value={sampleKind} onchange={(event) => chooseSample(event.currentTarget.value)}>
        <option value="" disabled>Choose a sample</option>
        {#each samples as entry (entry.kind)}
          <option value={entry.kind}>{entry.kind}</option>
        {/each}
      </select>
    </label>
    <label>
      Theme
      <select value={theme} onchange={(event) => changeOption(() => (theme = event.currentTarget.value))}>
        {#each THEMES as name (name)}
          <option value={name}>{name}</option>
        {/each}
      </select>
    </label>
    <label>
      Charset
      <select value={charset} onchange={(event) => changeOption(() => (charset = event.currentTarget.value as Charset))}>
        {#each CHARSETS as name (name)}
          <option value={name}>{name}</option>
        {/each}
      </select>
    </label>
    <button type="button" onclick={copyLink}>Copy link</button>
  </div>

  <div class="status-area">
    {#if comparison.kind === 'pending'}
      <p class="comparison" data-testid="comparison">{comparison.text}</p>
    {/if}
    <div class="status" role="status" aria-live="polite">
      {#if comparison.kind === 'settled' || comparison.kind === 'unavailable'}
        <p class="comparison" data-testid="comparison">{comparison.text}</p>
      {/if}
      {#if failed.length > 0}
        <p>
          Check your connection, then select {failed.map((id) => `Retry ${ENGINE_NAME[id]} engine`).join(' and ')}.
        </p>
      {/if}
      {#if message !== ''}
        <p data-testid="message">{message}</p>
      {/if}
    </div>
    {#if sharedUrl !== null}
      <label class="shared">
        Shared link
        <input type="text" readonly value={sharedUrl} onfocus={(event) => event.currentTarget.select()} />
      </label>
    {/if}
    {#if difference !== null}
      <section class="difference" aria-label="First difference" data-testid="difference">
        <p>First difference: {difference.subject} line {difference.difference.line}</p>
        <dl>
          <dt>Go line {difference.difference.line}</dt>
          <dd><code>{excerpt(difference.difference.left, difference.difference.line)}</code></dd>
          <dt>Rust line {difference.difference.line}</dt>
          <dd><code>{excerpt(difference.difference.right, difference.difference.line)}</code></dd>
        </dl>
      </section>
    {/if}
  </div>

  <div class="layout">
    <section class="source" aria-labelledby="source-heading">
      <h2 id="source-heading">Source</h2>
      <div id="editor" tabindex="-1">
        <Editor
          bind:this={editor}
          initial={DEFAULT_SOURCE}
          onchange={onSourceChange}
          onrender={issueRevision}
          onnavigate={navigateProblem}
          onexplain={explainDiagnostic}
          onquickfix={reportQuickFix}
        />
      </div>
      <ProblemsPanel
        items={merged}
        activeIndex={activeProblem}
        checking={diagnosticsChecking}
        parityWarning={diagnosticsParityWarning}
        error={diagnosticsError}
        {fixDisabled}
        onselect={selectDiagnostic}
        onnavigate={navigateProblem}
        onquickfix={quickFix}
        onfixall={applyFix}
      />
    </section>

    <section class="output" aria-labelledby="output-heading">
      <h2 id="output-heading">Output</h2>

      <fieldset class="engines">
        <legend>Engine</legend>
        <label>
          <input type="radio" name="engine" value="go" checked={engineChoice === 'go'} disabled={failed.includes('go')} onchange={() => selectEngine('go')} />
          Go
        </label>
        <label>
          <input type="radio" name="engine" value="rust" checked={engineChoice === 'rust'} disabled={failed.includes('rust')} onchange={() => selectEngine('rust')} />
          Rust
        </label>
        <label>
          <input type="radio" name="engine" value="both" checked={engineChoice === 'both'} disabled={failed.length > 0} onchange={() => selectEngine('both')} />
          Compare
        </label>
      </fieldset>

      {#each failed as id (id)}
        {#if !selected.includes(id)}
          <div role="group" aria-label="Recover {ENGINE_NAME[id]} engine">
            <p>{failureText(ENGINE_NAME[id], snapshots[id].message)}</p>
            <button type="button" onclick={() => retryEngine(id)}>Retry {ENGINE_NAME[id]} engine</button>
          </div>
        {/if}
      {/each}

      <div class="tabs" role="tablist" aria-label="Output">
        {#each TABS as spec (spec.id)}
          <button
            type="button"
            role="tab"
            id="tab-{spec.id}"
            aria-selected={tab === spec.id}
            aria-controls="panel-{spec.id}"
            tabindex={tab === spec.id ? 0 : -1}
            onclick={() => selectTab(spec.id)}
            onkeydown={onTabKey}
            bind:this={tabButtons[spec.id]}>{spec.label}</button
          >
        {/each}
      </div>

      {#each TABS as spec (spec.id)}
        <div role="tabpanel" id="panel-{spec.id}" aria-labelledby="tab-{spec.id}" hidden={tab !== spec.id}>
          {#if tab === spec.id}
            {#if showSample}
              <p id="sample-label">Sample output while the engines load</p>
              <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
              <pre class="sample" role="group" tabindex="0" aria-labelledby="sample-label">{sampleText}</pre>
            {/if}
            {#if legendEdit !== null}
              <div class="legend-fit">
                <p id="legend-explanation">
                  The legend overlaps an axis label. Set the right margin to {legendEdit.margin} px in the source.
                </p>
                <button type="button" onclick={makeLegendRoom} disabled={fixing} aria-describedby="legend-explanation">
                  Make room for legend
                </button>
              </div>
            {/if}
            <div class="panes" data-both={selected.length === 2}>
              {#each selected as id (id)}
                <EnginePane
                  engine={id}
                  tab={spec}
                  snapshot={snapshots[id]}
                  view={views[id]}
                  {latest}
                  {currentInput}
                  busy={snapshots[id].busy}
                  svgUrl={svgUrls[id]}
                  heading={selected.length === 2}
                  emptyMessage={issuedEmpty ? EMPTY_MESSAGE : null}
                  onretry={() => retryEngine(id)}
                  onstop={() => stopEngine(id)}
                />
              {/each}
            </div>
          {/if}
        </div>
      {/each}
    </section>
  </div>

  <noscript>
    <p>This playground needs JavaScript to render your edits; the sample source and output remain available.</p>
  </noscript>
</main>

<StatusBar {snapshots} {renderTimes} active={currentInput ? selected : []} items={merged} />

<style>
  main {
    position: relative;
    display: flex;
    flex-direction: column;
    gap: var(--gutter);
    min-width: 0;
    max-width: 100%;
    padding: var(--gutter);
  }

  header {
    display: flex;
    flex-direction: column;
    gap: var(--sp-1);
  }

  header nav {
    display: flex;
    flex-wrap: wrap;
    gap: var(--sp-4);
  }

  header nav a {
    display: inline-flex;
    align-items: center;
    min-height: var(--sp-8);
    color: var(--emd-fg);
  }

  .skip {
    position: absolute;
    top: var(--sp-2);
    inset-inline-start: var(--sp-2);
    z-index: 1;
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
    color: var(--emd-fg);
    transform: translateY(-400%);
    transition: transform var(--duration) var(--ease);
  }

  .skip:focus {
    transform: translateY(0);
  }

  .toolbar {
    display: flex;
    flex-wrap: wrap;
    align-items: flex-end;
    gap: var(--sp-2);
  }

  .toolbar label,
  .shared {
    display: flex;
    flex-direction: column;
    gap: var(--sp-1);
    font-size: 0.875rem;
    line-height: 1.42857;
    font-weight: 600;
    min-width: 0;
    max-width: 100%;
  }

  .toolbar select {
    max-width: 100%;
  }

  .status-area {
    display: flex;
    flex-direction: column;
    gap: var(--sp-2);
    min-width: 0;
  }

  .status {
    display: flex;
    flex-direction: column;
    gap: var(--sp-1);
    min-width: 0;
  }

  .difference {
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-inline-start: var(--sp-1) solid var(--emd-warning);
    border-radius: var(--radius);
    background: var(--emd-surface);
    overflow: auto;
  }

  .difference dl {
    margin: 0;
  }

  .difference dt {
    font-weight: 600;
  }

  .difference dd {
    margin: 0 0 var(--sp-1);
  }

  code {
    font-family: var(--font-mono);
    font-size: 0.875rem;
    white-space: pre;
  }

  .layout {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    gap: var(--gutter);
    min-width: 0;
  }

  .source,
  .output {
    display: flex;
    flex-direction: column;
    gap: var(--sp-3);
    min-width: 0;
    max-width: 100%;
  }

  .output,
  .output h2 {
    font-size: 1rem;
    line-height: 1.5;
  }

  .engines {
    display: flex;
    flex-wrap: wrap;
    gap: var(--sp-2) var(--sp-4);
    margin: 0;
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    min-width: 0;
  }

  .engines label {
    display: flex;
    align-items: center;
    gap: var(--sp-2);
    min-height: var(--sp-8);
  }

  .tabs {
    display: flex;
    flex-wrap: wrap;
    gap: var(--sp-1);
    border-bottom: var(--stroke) solid var(--emd-border);
  }

  .tabs [role='tab'] {
    border-color: transparent;
    border-bottom: var(--stroke-emphasis) solid transparent;
    border-radius: var(--radius) var(--radius) 0 0;
    background: transparent;
    max-width: 100%;
  }

  .tabs [role='tab'][aria-selected='true'] {
    border-bottom-color: var(--emd-accent);
    font-weight: 600;
  }

  [role='tabpanel'] {
    display: flex;
    flex-direction: column;
    gap: var(--sp-3);
    min-width: 0;
  }

  [role='tabpanel'][hidden] {
    display: none;
  }

  .sample {
    max-width: 100%;
    max-height: 60vh;
    overflow: auto;
    padding: var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .legend-fit {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: var(--sp-2) var(--sp-3);
    padding: var(--sp-3);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .legend-fit p {
    flex: 1 1 24ch;
    font-size: 0.875rem;
    line-height: 1.45;
  }

  .legend-fit button {
    max-width: 100%;
    background: var(--emd-bg);
  }

  .panes {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    gap: var(--sp-4);
    min-width: 0;
  }

  @media (min-width: 1024px) {
    .layout {
      grid-template-columns: minmax(0, 2fr) minmax(0, 3fr);
      gap: var(--sp-4);
      align-items: start;
    }

    .toolbar {
      gap: var(--sp-2) var(--sp-4);
    }

    .panes[data-both='true'] {
      grid-template-columns: repeat(2, minmax(0, 1fr));
    }
  }
</style>
