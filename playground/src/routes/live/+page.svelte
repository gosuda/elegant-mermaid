<script lang="ts">
import { resolve } from '$app/paths';
import { staticUrl } from '../../lib/assets';
import {
  BROKEN,
  FLOWCHART,
  MODULE_SNIPPET,
  SCRIPT_SNIPPET,
  SEQUENCE,
  STATE,
  TEXT,
  TRY,
  TRY_SCRIPT,
} from '../../lib/live';
</script>

<svelte:head>
  <script type="module" src={staticUrl('web/auto.js')}></script>
  {@html TRY_SCRIPT}
</svelte:head>

<main>
  <header>
    <h1>Use Elegant Mermaid in a web page</h1>
    <p>
      This page loads one script tag. The script renders every Mermaid block on the page in your browser with the Rust
      engine compiled to WebAssembly, so the source never leaves the page.
    </p>
    <a class="back" href={resolve('/')} data-sveltekit-reload>Back to the playground</a>
  </header>

  <section aria-labelledby="add">
    <h2 id="add">Add the script</h2>
    <p>
      Put this tag in your page. A page that loads mermaid.js can switch by replacing the mermaid.js tag with this one:
      the script renders the same <code>pre.mermaid</code> and <code>div.mermaid</code> blocks, Markdown fences marked
      <code>code.language-mermaid</code>, and blocks that are added later.
    </p>
    <pre class="snippet"><code>{SCRIPT_SNIPPET}</code></pre>
    <p>
      Set options with <code>data-emd-*</code> attributes on a block, or on the script tag for every block:
      <code>data-emd-theme</code>, <code>data-emd-format="text"</code>, <code>data-emd-charset</code>,
      <code>data-emd-background</code>, and <code>data-emd-max-width</code>. The default theme follows the light or dark
      setting of the reader.
    </p>
  </section>

  <section aria-labelledby="examples">
    <h2 id="examples">Diagrams on this page</h2>
    <div class="examples">
      <figure>
        <figcaption><code>pre class="mermaid"</code>, in the light or dark theme of your system</figcaption>
        <pre class="mermaid">{FLOWCHART}</pre>
      </figure>
      <figure>
        <figcaption><code>div class="mermaid"</code></figcaption>
        <div class="mermaid">{SEQUENCE}</div>
      </figure>
      <figure>
        <figcaption>A Markdown fence, <code>code class="language-mermaid"</code></figcaption>
        <pre><code class="language-mermaid">{STATE}</code></pre>
      </figure>
      <figure>
        <figcaption><code>data-emd-format="text"</code> renders terminal text</figcaption>
        <pre class="mermaid" data-emd-format="text">{TEXT}</pre>
      </figure>
      <figure>
        <figcaption>A block with an error shows its diagnostics in place of the diagram</figcaption>
        <pre class="mermaid">{BROKEN}</pre>
      </figure>
    </div>
  </section>

  <section aria-labelledby="try">
    <h2 id="try">Try it</h2>
    <p>Edit the source. The script sees the change and renders the block again.</p>
    <label for="try-source">Mermaid source</label>
    <textarea id="try-source" rows="6" spellcheck="false" value={TRY}></textarea>
    <div class="mermaid" id="try-diagram">{TRY}</div>
  </section>

  <section aria-labelledby="module">
    <h2 id="module">Call the engine from your code</h2>
    <p>
      The same folder holds an ES module. It runs the engine in a Web Worker, or on the main thread with
      <code>{'init({ worker: false })'}</code>, and its output is byte for byte the output of the <code>emd</code> command.
    </p>
    <pre class="snippet"><code>{MODULE_SNIPPET}</code></pre>
  </section>
</main>

<style>
  main {
    display: flex;
    flex-direction: column;
    gap: var(--sp-8);
    min-width: 0;
    padding: var(--gutter);
  }

  header,
  section {
    display: flex;
    flex-direction: column;
    gap: var(--sp-2);
    min-width: 0;
  }

  p {
    max-width: 72ch;
  }

  a {
    align-self: flex-start;
    display: inline-flex;
    align-items: center;
    min-height: var(--sp-6);
    color: var(--emd-fg);
    text-underline-offset: var(--sp-1);
  }

  code {
    font-family: var(--font-mono);
    font-size: 14px;
  }

  .snippet {
    padding: var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
    overflow-x: auto;
  }

  .examples {
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    align-items: start;
    gap: var(--sp-4);
  }

  @media (min-width: 1024px) {
    .examples {
      grid-template-columns: repeat(2, minmax(0, 1fr));
    }
  }

  figure {
    display: flex;
    flex-direction: column;
    gap: var(--sp-3);
    min-width: 0;
    margin: 0;
    padding: var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-bg);
  }

  figcaption {
    font-size: 14px;
    line-height: 20px;
    color: var(--emd-muted);
  }

  figure pre {
    overflow-x: auto;
  }

  label {
    font-size: 14px;
    line-height: 20px;
    font-weight: 600;
  }

  textarea {
    width: 100%;
    padding: var(--sp-2) var(--sp-3);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
    color: var(--emd-fg);
    font-family: var(--font-mono);
    font-size: 14px;
    line-height: 20px;
    resize: vertical;
  }
</style>
