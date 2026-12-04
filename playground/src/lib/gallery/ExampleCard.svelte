<script lang="ts">
import { onMount } from 'svelte';
import type { GalleryExample } from './examples';

interface Props {
  example: GalleryExample & { playgroundHref: string };
  mermaidVersion: string;
}

let { example, mermaidVersion }: Props = $props();
let mode = $state<'svg' | 'versus' | 'text'>('svg');
let hydrated = $state(false);

onMount(() => {
  hydrated = true;
});
</script>

<article class="example" aria-labelledby="title-{example.slug}">
  <header class="example-header">
    <div>
      <p class="kind">{example.kind}</p>
      <h2 id="title-{example.slug}">{example.title}</h2>
      <p>{example.description}</p>
    </div>
    <a href={example.playgroundHref}>Open in playground</a>
  </header>

  <div class="view-toggle" role="group" aria-label="{example.title} view">
    <button type="button" disabled={!hydrated} aria-pressed={mode === 'svg'} onclick={() => (mode = 'svg')}>SVG</button>
    {#if example.mermaidSvg !== null}
      <button type="button" disabled={!hydrated} aria-pressed={mode === 'versus'} onclick={() => (mode = 'versus')}>Versus</button>
    {/if}
    <button type="button" disabled={!hydrated} aria-pressed={mode === 'text'} onclick={() => (mode = 'text')}>Text</button>
  </div>

  <div class="render-stage" data-mode={mode}>
    {#if mode === 'svg'}
      <figure>
        <img src={example.svg} alt="{example.title} rendered as SVG by elegant-mermaid" loading="lazy" />
        <figcaption>elegant-mermaid, self-contained SVG</figcaption>
      </figure>
    {:else if mode === 'versus' && example.mermaidSvg !== null}
      <div class="comparison-images">
        <figure>
          <img src={example.svg} alt="{example.title} rendered by elegant-mermaid" loading="lazy" />
          <figcaption>elegant-mermaid</figcaption>
        </figure>
        <figure>
          <img src={example.mermaidSvg} alt="{example.title} rendered by the official Mermaid CLI" loading="lazy" />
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
    gap: var(--sp-4);
    min-width: 0;
    padding-top: var(--sp-6);
    border-top: var(--stroke) solid var(--emd-border);
  }

  .example-header {
    display: flex;
    flex-wrap: wrap;
    align-items: flex-start;
    justify-content: space-between;
    gap: var(--sp-3) var(--sp-6);
  }

  .example-header > div {
    max-width: 64ch;
  }

  .example-header h2 {
    margin-bottom: var(--sp-1);
  }

  .kind {
    color: var(--emd-muted);
  }

  .example-header a {
    display: inline-flex;
    align-items: center;
    min-height: var(--sp-8);
    color: var(--emd-fg);
    font-weight: 600;
  }

  .view-toggle {
    display: flex;
    flex-wrap: wrap;
    gap: var(--sp-2);
  }

  .view-toggle [aria-pressed='true'] {
    background: var(--emd-fg);
    color: var(--emd-bg);
  }

  .render-stage {
    min-width: 0;
    overflow: hidden;
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }

  figure {
    min-width: 0;
    margin: 0;
    padding: var(--sp-3);
  }

  img {
    display: block;
    width: 100%;
    height: auto;
    max-height: 70vh;
    object-fit: contain;
  }

  figcaption {
    padding-top: var(--sp-2);
    color: var(--emd-muted);
    text-align: center;
  }

  .comparison-images {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
  }

  .comparison-images figure + figure {
    border-top: var(--stroke) solid var(--emd-border);
  }

  .text-output,
  .source-output {
    max-width: 100%;
    overflow: auto;
    padding: var(--sp-3);
    background: var(--emd-surface);
  }

  .text-output {
    max-height: 70vh;
    border-radius: var(--radius);
  }

  details {
    min-width: 0;
  }

  summary {
    display: flex;
    align-items: center;
    min-height: var(--sp-8);
    cursor: pointer;
    font-weight: 600;
  }

  .source-output {
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
  }

  @media (min-width: 1024px) {
    .comparison-images {
      grid-template-columns: repeat(2, minmax(0, 1fr));
    }

    .comparison-images figure + figure {
      border-top: 0;
      border-left: var(--stroke) solid var(--emd-border);
    }
  }
</style>
