<script lang="ts">
import DiagramDetail from './DiagramDetail.svelte';
import type { EngineSnapshot } from './engine-client';
import { ENGINE_NAME, type EngineId } from './protocol';
import TreemapPreview from './TreemapPreview.svelte';
import { treemapItems } from './treemap';
import { type EngineView, failureText, paneContent, progressText, type TabSpec } from './view';

interface Props {
  engine: EngineId;
  tab: TabSpec;
  snapshot: EngineSnapshot;
  view: EngineView;
  latest: number;
  currentInput: boolean;
  svgUrl: string | null;
  heading: boolean;
  emptyMessage: string | null;
  onretry: () => void;
}

let { engine, tab, snapshot, view, latest, currentInput, svgUrl, heading, emptyMessage, onretry }: Props = $props();

const name = $derived(ENGINE_NAME[engine]);
const content = $derived(paneContent(view, tab.op, latest));
const detailSlot = $derived(
  currentInput &&
    tab.id === 'svg' &&
    snapshot.state === 'ready' &&
    emptyMessage === null &&
    !content.stale &&
    content.slot?.revision === latest &&
    content.slot.output !== ''
    ? content.slot
    : null,
);
const items = $derived(detailSlot ? treemapItems(view, latest) : []);
let controls = $state<HTMLDivElement>();

$effect.pre(() => {
  if (detailSlot || !controls) return;
  const reader = controls.querySelector<HTMLDialogElement>('dialog[open]');
  if (!reader && !controls.contains(document.activeElement)) return;
  const tabId = controls.closest('[role="tabpanel"]')?.getAttribute('aria-labelledby');
  reader?.close();
  if (tabId) document.getElementById(tabId)?.focus();
});
</script>

<section class="pane" data-engine={engine} data-state={snapshot.state} aria-label="{name} {tab.label}">
  {#if heading || (detailSlot && svgUrl)}
    <div class="controls" bind:this={controls}>
      {#if heading}
        <h3>{name}</h3>
      {/if}
      {#if detailSlot && svgUrl}
        {#key detailSlot.revision}
          <DiagramDetail {name} src={svgUrl} revision={detailSlot.revision} />
        {/key}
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
  {/if}

  {#if emptyMessage !== null}
    <p class="note">{emptyMessage}</p>
  {:else}
    {#if content.stale && content.slot !== null}
      <p class="stale"><strong>Showing the last valid revision</strong> <span>Revision {content.slot.revision} (stale)</span></p>
    {:else if content.invalid}
      <p class="note">No output yet. Fix the errors in the source editor.</p>
    {/if}

    {#if content.slot !== null}
      {#if tab.id === 'svg'}
        <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
        <div class="scroll" class:inspectable={items.length > 0} role="group" tabindex="0" aria-label="{name} SVG output">
          {#if svgUrl !== null}
            {@const alt = `${name} SVG for revision ${content.slot.revision}`}
            {#if items.length > 0}
              {#key content.slot.revision}
                <TreemapPreview src={svgUrl} {alt} {items} />
              {/key}
            {:else}
              <img src={svgUrl} {alt} />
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

  .controls,
  .loading {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: var(--sp-2);
  }

  .loading {
    font-variant-numeric: tabular-nums;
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
    gap: var(--sp-2);
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-inline-start: var(--sp-1) solid var(--emd-warning);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .note {
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  h3, pre {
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
  }
</style>
