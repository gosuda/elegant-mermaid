<script lang="ts">
import { onMount, tick } from 'svelte';
import { resolve } from '$app/paths';
import ExampleCard from '../../lib/gallery/ExampleCard.svelte';
import { formatGalleryLocation, type GalleryMode, parseGalleryLocation } from '../../lib/gallery/state';
import type { PageData } from './$types';

let { data }: { data: PageData } = $props();
let restoredSlug = $state<string | null>(null);
let restoredMode = $state<GalleryMode>('svg');
let focusSlug = $state<string | null>(null);

const slugSet = $derived(new Set(data.examples.map((item) => item.slug)));

function supportsVersus(slug: string): boolean {
  const entry = data.examples.find((item) => item.slug === slug);
  return entry !== undefined && entry.mermaidSvg !== null;
}

async function restoreFromLocation(): Promise<void> {
  const parsed = parseGalleryLocation(window.location.search, window.location.hash, slugSet, supportsVersus);
  restoredSlug = parsed.slug;
  restoredMode = parsed.mode;
  const stateRecord = (window.history.state ?? {}) as Record<string, unknown>;
  const focusOpen = stateRecord.emdGalleryFocus === 'open' && stateRecord.emdGallerySlug === parsed.slug;
  focusSlug = focusOpen ? parsed.slug : null;
  if (parsed.slug !== null) {
    await tick();
    const heading = document.getElementById(`title-${parsed.slug}`);
    heading?.scrollIntoView({ block: 'start' });
    if (focusOpen) {
      const link = document.querySelector<HTMLAnchorElement>(
        `article.example[data-slug="${CSS.escape(parsed.slug)}"] .view-actions a`,
      );
      link?.focus({ preventScroll: true });
    }
  }
}

function recordCardState(slug: string, mode: GalleryMode, openedPlayground: boolean): void {
  restoredSlug = slug;
  restoredMode = mode;
  const nextUrl = formatGalleryLocation(window.location.pathname, slug, mode);
  const currentState = (window.history.state ?? {}) as Record<string, unknown>;
  window.history.replaceState(
    {
      ...currentState,
      emdGallerySlug: slug,
      emdGalleryMode: mode,
      emdGalleryFocus: openedPlayground ? 'open' : 'view',
    },
    '',
    nextUrl,
  );
}

onMount(() => {
  void restoreFromLocation();
  const onPop = (): void => {
    void restoreFromLocation();
  };
  window.addEventListener('popstate', onPop);
  window.addEventListener('pageshow', onPop);
  return () => {
    window.removeEventListener('popstate', onPop);
    window.removeEventListener('pageshow', onPop);
  };
});
</script>

<svelte:head>
  <title>Diagram examples · Elegant Mermaid</title>
  <meta name="description" content="Curated Mermaid diagrams rendered as SVG, terminal text, and official Mermaid comparisons." />
</svelte:head>

<main>
  <header class="intro">
    <h1>Diagram examples</h1>
    <p>
      Eleven sources show what elegant-mermaid draws as self-contained SVG and terminal text. Versus view compares the same sources with the official Mermaid CLI.
    </p>
    <nav aria-label="Gallery navigation">
      <a href={resolve('/')}>Back to playground</a>
      <a href="#measurements">Measurements</a>
    </nav>
  </header>

  <noscript>
    <p>Scripts enable the view controls. SVG images and Mermaid sources remain available without them.</p>
  </noscript>

  <section class="examples" aria-label="Curated diagrams">
    {#each data.examples as example (example.slug)}
      <ExampleCard
        {example}
        mermaidVersion={data.comparison.version}
        initialMode={restoredSlug === example.slug ? restoredMode : 'svg'}
        focusOpenLink={focusSlug === example.slug}
        onstatechange={recordCardState}
      />
    {/each}
  </section>

  <section class="measurements" id="measurements" aria-labelledby="measurements-title">
    <h2 id="measurements-title">Render measurements</h2>
    <p>
      Mermaid CLI {data.comparison.version} ran with {data.comparison.chrome} and Node.js {data.comparison.node} on {data.comparison.platform} ({data.comparison.cpu}; {data.comparison.kernel}). Times are median wall-clock times of {data.comparison.measuredRuns} renders after {data.comparison.warmupRuns} warm-up runs with {data.comparison.hyperfine} on this host.
    </p>
    <p>
      Mermaid times include the npx launcher and package resolution check; they are not isolated browser render times. Mermaid needs Node.js and Chromium at render time. elegant-mermaid needs its single native binary. Sizes are SVG bytes; deterministic means two runs produced identical files.
    </p>
    <div class="table-scroll" role="region" aria-label="Render timings and SVG sizes">
      <table>
        <thead>
          <tr>
            <th scope="col">Example</th>
            <th scope="col" class="numeric">emd ms</th>
            <th scope="col" class="numeric">Mermaid ms</th>
            <th scope="col" class="numeric">emd bytes</th>
            <th scope="col" class="numeric">Mermaid bytes</th>
            <th scope="col">emd deterministic</th>
            <th scope="col">Mermaid deterministic</th>
          </tr>
        </thead>
        <tbody>
          {#each data.measurements as example (example.slug)}
            <tr>
              <th scope="row">{example.title}</th>
              <td class="numeric">{example.measurement.emd.median_ms.toFixed(3)}</td>
              <td class="numeric">{example.measurement.mermaid.median_ms.toFixed(3)}</td>
              <td class="numeric">{example.measurement.emd.svg_bytes}</td>
              <td class="numeric">{example.measurement.mermaid.svg_bytes}</td>
              <td>{example.measurement.emd.deterministic ? 'yes' : 'no'}</td>
              <td>{example.measurement.mermaid.deterministic ? 'yes' : 'no'}</td>
            </tr>
          {/each}
        </tbody>
      </table>
    </div>
    <details class="commands">
      <summary>Measurement commands</summary>
      <p>Run <code>just versus</code> to refresh the references and measurements. The comparison needs network access, Node.js, Chrome or Chromium, and Hyperfine; it does not run during <code>gen-check</code>.</p>
      <pre>hyperfine --warmup {data.comparison.warmupRuns} --runs {data.comparison.measuredRuns} -- 'bin/emd-go render -e svg --svg-text paths -t elegant-light -o OUTPUT SOURCE'
hyperfine --warmup {data.comparison.warmupRuns} --runs {data.comparison.measuredRuns} -- 'npx -y @mermaid-js/mermaid-cli@{data.comparison.version} -i SOURCE -o OUTPUT --puppeteerConfigFile CONFIG -b white'</pre>
    </details>
  </section>
</main>

<style>
  main {
    display: flex;
    flex-direction: column;
    gap: var(--sp-8);
    min-width: 0;
    max-width: 1440px;
    margin: 0 auto;
    padding: var(--gutter);
  }

  .intro {
    display: flex;
    flex-direction: column;
    gap: var(--sp-2);
    max-width: 72ch;
  }

  nav {
    display: flex;
    flex-wrap: wrap;
    gap: var(--sp-4);
  }

  nav a {
    display: inline-flex;
    align-items: center;
    min-height: var(--sp-8);
    color: var(--emd-fg);
    font-weight: 600;
  }

  .examples {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    gap: var(--sp-8);
    min-width: 0;
  }

  @media (min-width: 1024px) {
    .examples {
      grid-template-columns: repeat(2, minmax(0, 1fr));
      align-items: start;
    }

    .examples > :global(.example[data-mode='versus']) {
      grid-column: 1 / -1;
    }
  }

  .measurements {
    display: flex;
    flex-direction: column;
    gap: var(--sp-3);
    min-width: 0;
    padding-top: var(--sp-8);
    border-top: var(--stroke) solid var(--emd-border);
  }

  .table-scroll {
    max-width: 100%;
    overflow: auto;
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
  }

  table {
    border-collapse: collapse;
    width: 100%;
    background: var(--emd-surface);
    font-variant-numeric: tabular-nums;
  }

  th,
  td {
    padding: var(--sp-2) var(--sp-3);
    border-bottom: var(--stroke) solid var(--emd-border);
    text-align: left;
    white-space: nowrap;
  }

  tbody tr:last-child > * {
    border-bottom: 0;
  }

  .numeric {
    text-align: right;
  }

  code,
  pre {
    font-family: var(--font-mono);
  }

  .commands {
    min-width: 0;
  }

  .commands summary {
    min-height: var(--sp-8);
    cursor: pointer;
    font-weight: 600;
  }

  .commands pre {
    max-width: 100%;
    overflow: auto;
    padding: var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
  }
</style>
