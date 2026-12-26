<script lang="ts">
import { onMount } from 'svelte';
import type { GalleryExample } from './examples';
import type { GalleryMode } from './state';

interface Props {
  example: GalleryExample & { playgroundHref: string };
  mermaidVersion: string;
  initialMode?: GalleryMode;
  focusOpenLink?: boolean;
  onstatechange?: (slug: string, mode: GalleryMode, openedPlayground: boolean) => void;
}

let { example, mermaidVersion, initialMode = 'svg', focusOpenLink = false, onstatechange }: Props = $props();
let mode = $state<GalleryMode>('svg');
let fit = $state(true);
let hydrated = $state(false);
let openLink = $state<HTMLAnchorElement>();

$effect(() => {
  const next = initialMode === 'versus' && example.mermaidSvg === null ? 'svg' : initialMode;
  mode = next;
});

function selectMode(next: GalleryMode): void {
  mode = next;
  onstatechange?.(example.slug, next, false);
}

function rememberOpen(): void {
  onstatechange?.(example.slug, mode, true);
}

onMount(() => {
  hydrated = true;
  if (focusOpenLink) {
    openLink?.focus();
  }
});
</script>

<article class="example" data-slug={example.slug} data-mode={mode} aria-labelledby="title-{example.slug}">
  <header class="example-header">
    <p class="kind">{example.kind}</p>
    <h2 id="title-{example.slug}">{example.title}</h2>
    <p class="description">{example.description}</p>
  </header>

  <div class="controls">
    <div class="view-toggle" role="group" aria-label="{example.title} view" aria-busy={!hydrated}>
      <button type="button" disabled={!hydrated} aria-pressed={mode === 'svg'} onclick={() => selectMode('svg')}>SVG</button>
      {#if example.mermaidSvg !== null}
        <button type="button" disabled={!hydrated} aria-pressed={mode === 'versus'} onclick={() => selectMode('versus')}>Versus</button>
      {/if}
      <button type="button" disabled={!hydrated} aria-pressed={mode === 'text'} onclick={() => selectMode('text')}>Text</button>
    </div>
    <div class="view-actions">
      {#if mode !== 'text'}
        <button type="button" disabled={!hydrated} aria-pressed={fit} onclick={() => (fit = !fit)}>Fit to card</button>
      {/if}
      <a bind:this={openLink} href={example.playgroundHref} onclick={rememberOpen}>Open in playground</a>
    </div>
  </div>

  <div class="render-stage">
    {#if mode === 'svg'}
      <div class="stage-scroll" data-fit={fit}>
        <figure>
          <img src={example.svg} alt="{example.title} rendered as SVG by elegant-mermaid" loading="lazy" decoding="async" />
          <figcaption>elegant-mermaid, self-contained SVG</figcaption>
        </figure>
      </div>
    {:else if mode === 'versus' && example.mermaidSvg !== null}
      <div class="stage-scroll compare" data-fit={fit}>
        <figure>
          <img src={example.svg} alt="{example.title} rendered by elegant-mermaid" loading="lazy" decoding="async" />
          <figcaption>elegant-mermaid</figcaption>
        </figure>
        <figure>
          <img src={example.mermaidSvg} alt="{example.title} rendered by the official Mermaid CLI" loading="lazy" decoding="async" />
          <figcaption>Mermaid {mermaidVersion}</figcaption>
        </figure>
      </div>
    {:else}
      <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
      <pre class="text-output" tabindex="0" aria-label="{example.title} terminal text">{example.text}</pre>
    {/if}
  </div>

  <details>
    <summary>Mermaid source</summary>
    <!-- svelte-ignore a11y_no_noninteractive_tabindex -->
    <pre class="source-output" tabindex="0">{example.source}</pre>
  </details>
</article>

<style>
  .example {
    display: flex;
    flex-direction: column;
    gap: var(--sp-3);
    min-width: 0;
    padding-top: var(--sp-4);
    border-top: var(--stroke) solid var(--emd-border);
  }

  .example-header {
    display: flex;
    flex-direction: column;
    gap: var(--sp-1);
    min-width: 0;
  }

  .kind {
    color: var(--emd-muted);
    font-size: 12px;
    line-height: 16px;
    font-weight: 600;
    letter-spacing: 0.06em;
    text-transform: uppercase;
  }

  .controls {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: var(--sp-2) var(--sp-4);
  }

  .view-toggle {
    display: flex;
    flex-wrap: wrap;
    gap: var(--sp-2);
  }

  .view-actions {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: var(--sp-2) var(--sp-4);
  }

  .view-toggle [aria-pressed='true'],
  .view-actions [aria-pressed='true'] {
    background: var(--emd-fg);
    color: var(--emd-bg);
  }

  .view-actions a {
    display: inline-flex;
    align-items: center;
    min-height: var(--sp-8);
    color: var(--emd-fg);
    font-weight: 600;
  }

  .render-stage {
    min-width: 0;
    overflow: hidden;
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  .stage-scroll {
    max-height: 70vh;
    overflow: auto;
    padding: var(--sp-3);
  }

  .stage-scroll.compare {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    gap: var(--sp-3);
    align-items: start;
  }

  figure {
    min-width: 0;
    margin: 0;
  }

  img {
    display: block;
    max-width: 100%;
    height: auto;
    margin-inline: auto;
  }

  .stage-scroll[data-fit='false'] img {
    max-width: none;
  }

  .stage-scroll.compare[data-fit='true'] img {
    width: 100%;
    height: auto;
    max-height: min(60vh, 520px);
    object-fit: contain;
  }

  figcaption {
    padding-top: var(--sp-2);
    color: var(--emd-muted);
    font-size: 14px;
    line-height: 20px;
    text-align: center;
  }

  .text-output,
  .source-output {
    max-width: 100%;
    overflow: auto;
    padding: var(--sp-3);
  }

  .text-output {
    max-height: 70vh;
  }

  .source-output {
    max-height: 60vh;
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  details {
    min-width: 0;
  }

  summary {
    min-height: var(--sp-8);
    cursor: pointer;
    font-weight: 600;
  }

  summary::marker {
    color: var(--emd-muted);
  }

  @media (min-width: 1024px) {
    .stage-scroll.compare {
      grid-template-columns: repeat(2, minmax(0, 1fr));
    }
  }
</style>
