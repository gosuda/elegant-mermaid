<script lang="ts">
import { flushSync, onMount } from 'svelte';

interface Props {
  name: string;
  src: string;
  revision: number;
}

let { name, src, revision }: Props = $props();
let dialog: HTMLDialogElement;
let viewport: HTMLElement;
let active = $state(false);
const sizes = ['fit', 1, 2] as const;
let scale = $state<(typeof sizes)[number]>(1);

onMount(() => {
  const reader = dialog;
  const tabId = reader.closest('[role="tabpanel"]')?.getAttribute('aria-labelledby');
  return () => {
    if (!reader.open) return;
    reader.close();
    if (tabId) document.getElementById(tabId)?.focus();
  };
});
function enlarge(trigger: HTMLButtonElement): void {
  trigger.focus({ preventScroll: true });
  scale = 1;
  active = true;
  dialog.showModal();
  viewport.scrollTo(0, 0);
  viewport.focus({ preventScroll: true });
}

function resize(next: (typeof sizes)[number]): void {
  if (next === scale) return;
  const x = (viewport.scrollLeft + viewport.clientWidth / 2) / viewport.scrollWidth;
  const y = (viewport.scrollTop + viewport.clientHeight / 2) / viewport.scrollHeight;
  flushSync(() => {
    scale = next;
  });
  viewport.scrollTo(
    x * viewport.scrollWidth - viewport.clientWidth / 2,
    y * viewport.scrollHeight - viewport.clientHeight / 2,
  );
}
</script>

<button class="enlarge" type="button" aria-label="Enlarge {name} diagram" aria-haspopup="dialog" onclick={(event) => enlarge(event.currentTarget)}>
  <svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
    <path d="M9.5 2H14v4.5M14 2 9 7M6.5 14H2V9.5M2 14l5-5" />
  </svg>
  Enlarge
</button>

<dialog class="diagram-detail" bind:this={dialog} aria-label="{name} diagram" closedby="any" onclose={(event) => { if (!event.currentTarget.open) active = false; }}>
  <header>
    <h2>{name} diagram <span>Revision {revision}</span></h2>
    <div role="group" aria-label="Diagram size">
      {#each sizes as step (step)}
        <button type="button" aria-pressed={scale === step} onclick={() => resize(step)}>{step === 'fit' ? 'Fit' : `${step * 100}%`}</button>
      {/each}
    </div>
    <button class="close" type="button" onclick={() => dialog.close()}>Close</button>
  </header>
  <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
  <div bind:this={viewport} class="viewport" class:fit={scale === 'fit'} dir="ltr" role="region" aria-label="{name} diagram canvas" tabindex="0">
    {#if active}
      <img {src} alt="{name} SVG for revision {revision}" class:magnified={scale === 2} />
    {/if}
  </div>
</dialog>

<style>
  .enlarge {
    display: inline-flex;
    align-items: center;
    gap: var(--sp-2);
    font-size: 0.875rem;
    line-height: 1.4;
  }

  dialog {
    width: calc(100% - 2 * var(--gutter));
    height: calc(100dvh - 2 * var(--gutter));
    max-width: none;
    max-height: none;
    padding: var(--sp-3);
    font-size: 1rem;
    line-height: 1.5;
    color: var(--emd-fg);
    background: var(--emd-bg);
    border: var(--stroke) solid var(--emd-border);
    border-radius: calc(var(--radius) + var(--sp-3));
    overscroll-behavior: contain;
  }

  dialog[open] {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    grid-template-rows: auto minmax(var(--sp-12), 1fr);
    gap: var(--sp-3);
  }

  dialog::backdrop {
    background: color-mix(in srgb, var(--emd-fg) 36%, transparent);
  }

  :global(html:has(dialog.diagram-detail[open])) {
    overflow: hidden;
  }

  header {
    display: grid;
    grid-template-columns: 1fr auto 1fr;
    align-items: center;
    gap: var(--sp-2);
  }

  h2 {
    display: flex;
    align-items: baseline;
    flex-wrap: wrap;
    gap: 0 var(--sp-2);
    font-size: 1rem;
    line-height: 1.375;
  }

  h2 span {
    color: var(--emd-muted);
    font-size: 0.875rem;
    font-weight: 400;
  }

  [role='group'] {
    display: flex;
    flex-wrap: wrap;
    justify-content: center;
    gap: var(--sp-2);
    font-variant-numeric: tabular-nums;
  }

  [role='group'] button {
    transition: none;
  }

  button[aria-pressed='true']:not(:disabled) {
    background: var(--emd-fg);
    color: var(--emd-bg);
    text-decoration: underline;
    text-underline-offset: var(--sp-1);
    border-color: var(--emd-fg);
  }

  .close {
    justify-self: end;
  }

  .viewport {
    display: flex;
    overflow: auto;
    overscroll-behavior: contain;
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  img {
    flex: none;
    margin: auto;
    height: auto;
  }

  .magnified {
    zoom: 2;
  }

  .fit img {
    max-width: 100%;
    max-height: 100%;
  }

  @media (max-width: 44rem) {
    header {
      grid-template-columns: 1fr auto;
    }

    [role='group'] {
      grid-row: 2;
      grid-column: 1 / -1;
    }
  }

  button:active:not(:focus-visible) {
    box-shadow: inset 0 0 0 var(--stroke-emphasis) var(--emd-line);
  }

  @media (prefers-reduced-transparency: reduce) {
    dialog::backdrop {
      background: var(--emd-bg);
    }
  }

  @media (pointer: coarse) {
    button {
      min-height: var(--sp-12);
    }
  }

  @media (forced-colors: active) {
    [aria-pressed='true']:not(:focus-visible) {
      outline: var(--stroke-emphasis) solid Highlight;
      outline-offset: calc(-1 * var(--sp-1));
    }
  }
</style>
