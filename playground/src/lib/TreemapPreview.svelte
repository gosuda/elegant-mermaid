<script lang="ts">
import type { TreemapItem } from './treemap';

interface Props {
  src: string;
  alt: string;
  items: readonly TreemapItem[];
}

let { src, alt, items }: Props = $props();
let open = $state(false);
let query = $state('');
let index = $state(0);
let search: HTMLInputElement;
const number = new Intl.NumberFormat();
const count = $derived(number.format(items.length));
const term = $derived(query.trim().toLowerCase());
const matches = $derived(term ? items.filter((item) => item.name.toLowerCase().includes(term)) : items);
const current = $derived(matches[index]);
const visible = $derived(current && current.w > 0 && current.h > 0);

function find(value: string): void {
  query = value;
  index = 0;
}

function step(direction: -1 | 1): void {
  index = (index + direction + matches.length) % matches.length;
}
</script>

<div class="map" dir="ltr">
  <img {src} {alt} />
  {#if open && current && visible}
    <span
      class="marker"
      aria-hidden="true"
      style:left="{current.x}%"
      style:top="{current.y}%"
      style:width="{current.w}%"
      style:height="{current.h}%"
    ></span>
  {/if}
</div>
<details bind:open>
  <summary>{items.length === 1 ? 'Inspect 1 item' : `Inspect ${count} items`}</summary>
  <label>
    Find an item
    <input type="search" bind:this={search} value={query} oninput={(event) => find(event.currentTarget.value)} />
  </label>
  <div role="status" aria-atomic="true">
    {#if current}
      <div class="position">
        <span>{number.format(index + 1)} of {number.format(matches.length)}</span>
        {#each current.parents as parent}
          <bdi>{parent}</bdi>
        {/each}
      </div>
      <div class="item"><bdi>{current.name}</bdi><bdi>{current.value}</bdi></div>
      {#if !visible}<p>No visible tile at this size.</p>{/if}
    {:else}
      <p>No matching items for “<bdi>{query}</bdi>”.</p>
    {/if}
  </div>
  {#if matches.length > 1 || query}
    <div class="actions">
      {#if matches.length > 1}
        <button type="button" onclick={() => step(-1)}>Previous</button>
        <button type="button" onclick={() => step(1)}>Next</button>
      {/if}
      {#if matches.length <= 1 && query}
        <button type="button" onclick={() => { find(''); search.focus(); }}>Clear search</button>
      {/if}
    </div>
  {/if}
</details>

<style>
  .map {
    position: relative;
    width: fit-content;
    max-width: 100%;
    overflow: clip;
    margin-inline: auto;
  }

  img {
    display: block;
    max-width: 100%;
    max-height: 50vh;
    height: auto;
  }

  .marker {
    position: absolute;
    pointer-events: none;
    outline: var(--stroke-emphasis) solid var(--emd-bg);
    box-shadow:
      0 0 0 var(--sp-1) var(--emd-fg),
      inset 0 0 0 var(--stroke) var(--emd-fg);
  }

  @media (forced-colors: active) {
    .marker {
      outline-color: Highlight;
    }
  }

  summary,
  label,
  .position,
  p {
    font-size: 0.875rem;
    line-height: 1.5;
  }

  summary {
    cursor: pointer;
    margin-top: var(--sp-2);
    padding-block: var(--sp-2);
    font-weight: 600;
  }

  label {
    display: grid;
    gap: var(--sp-1);
  }

  input {
    min-width: 0;
    width: 100%;
    padding: var(--sp-1) var(--sp-2);
    font-size: 1rem;
    line-height: 1.5;
    background: var(--emd-bg);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
  }

  [role='status'],
  .actions {
    margin-top: var(--sp-3);
  }

  [role='status'] {
    font-variant-numeric: tabular-nums;
  }

  .item,
  .actions,
  .position {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    gap: var(--sp-1) var(--sp-2);
  }

  .position,
  p {
    color: var(--emd-muted);
  }

  .position bdi::before {
    content: '/ ';
  }

  .item {
    justify-content: space-between;
    font-weight: 600;
  }
</style>
