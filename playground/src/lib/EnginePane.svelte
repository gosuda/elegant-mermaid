<script lang="ts">
import DiagramDetail from './DiagramDetail.svelte';
import type { EngineSnapshot } from './engine-client';
import { ENGINE_NAME, type EngineId } from './protocol';
import { accessibleDiagramAlt, exportSpecForTab, formatDisplayedScale, parseSvgMetadata } from './svg-meta';
import TreemapPreview from './TreemapPreview.svelte';
import { treemapItems } from './treemap';
import { type EngineView, failureText, operationFailureText, paneContent, progressText, type TabSpec } from './view';

interface Props {
  engine: EngineId;
  tab: TabSpec;
  snapshot: EngineSnapshot;
  view: EngineView;
  latest: number;
  currentInput: boolean;
  busy?: boolean;
  svgUrl: string | null;
  heading: boolean;
  fallbackKind?: string;
  emptyMessage: string | null;
  onretry: () => void;
  onstop?: () => void;
  onexport?: (notice: string) => void;
}

let {
  engine,
  tab,
  snapshot,
  view,
  latest,
  currentInput,
  busy = false,
  svgUrl,
  heading,
  fallbackKind = '',
  emptyMessage,
  onretry,
  onstop,
  onexport,
}: Props = $props();

const name = $derived(ENGINE_NAME[engine]);
const content = $derived(paneContent(view, tab.op, latest, currentInput));
const exportSlot = $derived(
  currentInput &&
    snapshot.state === 'ready' &&
    emptyMessage === null &&
    !content.stale &&
    content.slot?.revision === latest &&
    content.slot.output !== ''
    ? content.slot
    : null,
);
const detailSlot = $derived(tab.id === 'svg' ? exportSlot : null);
const exportSpec = $derived(exportSpecForTab(tab.id, engine, heading));
const showExport = $derived(emptyMessage === null && content.slot !== null && content.slot.output !== '');
const svgMeta = $derived(
  tab.id === 'svg' && content.slot !== null && content.slot.output !== ''
    ? parseSvgMetadata(content.slot.output, fallbackKind)
    : null,
);
let displayedWidth = $state<number | null>(null);
const scaleLabel = $derived(
  svgMeta !== null ? formatDisplayedScale(svgMeta.width, svgMeta.height, displayedWidth) : null,
);
const diagramAlt = $derived(
  svgMeta !== null && content.slot !== null
    ? accessibleDiagramAlt(engine, svgMeta, content.state, content.slot.revision, heading)
    : `${name} SVG for revision ${content.slot?.revision ?? latest}`,
);
const items = $derived(detailSlot ? treemapItems(view, latest) : []);
let controls = $state<HTMLDivElement>();
let scrollContainer = $state<HTMLDivElement>();

$effect(() => {
  const container = scrollContainer;
  const currentRevision = content.slot?.revision;
  const currentUrl = svgUrl;
  if (!container || tab.id !== 'svg' || currentUrl === null || currentRevision === undefined) {
    displayedWidth = null;
    return;
  }
  const img = container.querySelector('img');
  if (!img) {
    displayedWidth = null;
    return;
  }
  const measure = () => {
    const width = img.getBoundingClientRect().width;
    displayedWidth = width > 0 ? width : null;
  };
  measure();
  img.addEventListener('load', measure);
  let observer: ResizeObserver | null = null;
  if (typeof ResizeObserver !== 'undefined') {
    observer = new ResizeObserver(() => measure());
    observer.observe(img);
  }
  return () => {
    img.removeEventListener('load', measure);
    observer?.disconnect();
  };
});

$effect.pre(() => {
  if (detailSlot || !controls) return;
  const reader = controls.querySelector<HTMLDialogElement>('dialog[open]');
  if (!reader && !controls.contains(document.activeElement)) return;
  const tabId = controls.closest('[role="tabpanel"]')?.getAttribute('aria-labelledby');
  reader?.close();
  if (tabId) document.getElementById(tabId)?.focus();
});

async function exportCurrent(): Promise<void> {
  const slot = exportSlot;
  const spec = exportSpec;
  if (slot === null) {
    return;
  }
  if (spec.action === 'download') {
    const blob = new Blob([slot.output], { type: spec.mime });
    const url = URL.createObjectURL(blob);
    const anchor = document.createElement('a');
    anchor.href = url;
    anchor.download = spec.filename;
    document.body.append(anchor);
    anchor.click();
    anchor.remove();
    setTimeout(() => URL.revokeObjectURL(url), 0);
    onexport?.(`Saved ${spec.filename}.`);
    return;
  }
  try {
    await navigator.clipboard.writeText(slot.output);
    onexport?.(heading ? `Copied ${name} text output.` : 'Copied text output.');
  } catch {
    onexport?.('Unable to copy text automatically. Select and copy the text output directly.');
  }
}
</script>

<section class="pane" data-engine={engine} data-state={snapshot.state} aria-label="{name} {tab.label}">
  {#if busy && snapshot.state === 'ready' && onstop}
    <div class="stop-control">
      <button type="button" onclick={onstop}>Stop {name} engine</button>
    </div>
  {/if}
  {#if heading || (detailSlot && svgUrl) || showExport || scaleLabel !== null}
    <div class="controls" bind:this={controls}>
      {#if heading}
        <h3>{name}</h3>
      {/if}
      {#if scaleLabel !== null}
        <span class="scale" data-testid="diagram-scale">{scaleLabel}</span>
      {/if}
      {#if detailSlot && svgUrl}
        {#key detailSlot.revision}
          <DiagramDetail {name} src={svgUrl} revision={detailSlot.revision} alt={diagramAlt} />
        {/key}
      {/if}
      {#if showExport}
        <button type="button" data-testid="export-output" disabled={exportSlot === null} onclick={exportCurrent}>
          {exportSpec.label}
        </button>
      {/if}
    </div>
  {/if}

  {#if snapshot.state === 'loading'}
    <div class="loading">
      {#if snapshot.total !== null && snapshot.loaded <= snapshot.total}
        <progress aria-label="{name} engine download" value={snapshot.loaded} max={snapshot.total}></progress>
      {:else}
        <progress aria-label="{name} engine download"></progress>
      {/if}
      <span>{progressText(snapshot.loaded, snapshot.total)}</span>
    </div>
  {:else if snapshot.state === 'error'}
    <div class="failure">
      <p>{failureText(name, snapshot.message)}</p>
      <button type="button" onclick={onretry}>Retry {name} engine</button>
    </div>
  {:else if content.trouble !== null}
    <div class="failure" data-testid="engine-trouble">
      <p>{operationFailureText(name, tab.label, content.trouble)}</p>
      <button type="button" onclick={onretry}>Retry {name} engine</button>
    </div>
  {/if}

  {#if emptyMessage !== null}
    <p class="note">{emptyMessage}</p>
  {:else}
    {#if content.state === 'updating' && content.slot !== null}
      <div class="stale updating" data-preview-state="updating">
        <p><strong>Updating</strong> <span>Revision {content.slot.revision}</span></p>
      </div>
    {:else if content.state === 'last-valid' && content.slot !== null}
      <p class="stale" data-preview-state="last-valid">
        <strong>Last valid result</strong>
        <span>Showing the last valid revision</span>
        <span>Revision {content.slot.revision} (stale)</span>
      </p>
    {:else if busy && snapshot.state === 'ready' && onstop}
      <div class="stale updating" data-preview-state="updating">
        <p><strong>Updating</strong></p>
      </div>
    {:else if content.invalid}
      <p class="note">No output yet. Fix the errors in the source editor.</p>
    {/if}

    {#if content.slot !== null}
      {#if tab.id === 'svg'}
        <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
        <div
          class="scroll"
          class:inspectable={items.length > 0}
          role="group"
          tabindex="0"
          aria-label="{name} SVG output"
          bind:this={scrollContainer}
        >
          {#if svgUrl !== null}
            {#if items.length > 0}
              {#key content.slot.revision}
                <TreemapPreview src={svgUrl} alt={diagramAlt} {items} />
              {/key}
            {:else}
              <img src={svgUrl} alt={diagramAlt} />
            {/if}
          {/if}
        </div>
      {:else}
        <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
        <pre class="scroll" role="group" tabindex="0" aria-label="{name} {tab.label} output">{content.slot.output}</pre>
      {/if}
    {/if}
  {/if}
</section>

<style>
  .pane {
    display: flex;
    flex-direction: column;
    gap: var(--sp-2);
    min-width: 0;
    max-width: 100%;
  }

  .stop-control {
    display: flex;
    justify-content: flex-end;
  }

  .controls,
  .loading {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: var(--sp-2);
  }

  .loading,
  .scale {
    font-variant-numeric: tabular-nums;
  }

  .scale {
    color: var(--emd-muted);
    font-size: 0.875rem;
    line-height: 1.42857;
  }

  .failure {
    display: flex;
    flex-direction: column;
    align-items: flex-start;
    gap: var(--sp-2);
    padding: var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-inline-start: var(--sp-1) solid var(--emd-error);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .stale {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: var(--sp-2);
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-inline-start: var(--sp-1) solid var(--emd-warning);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .updating {
    border-inline-start-color: var(--emd-accent);
  }

  .note {
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  h3,
  pre {
    font-size: 0.875rem;
    line-height: 1.42857;
  }

  .scroll {
    min-width: 0;
    max-width: 100%;
    max-height: 60vh;
    overflow: auto;
    padding: var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .inspectable {
    max-height: none;
  }

  img {
    display: block;
    max-width: 100%;
    height: auto;
    margin-inline: auto;
  }
</style>
