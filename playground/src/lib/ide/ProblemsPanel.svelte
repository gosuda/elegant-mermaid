<script lang="ts">
import { accessibleName, type MergedDiagnostic, safeFixesForItem } from '../diagnostics';

interface Props {
  items: MergedDiagnostic[];
  activeIndex: number;
  checking: boolean;
  parityWarning: boolean;
  error: string | null;
  fixDisabled: boolean;
  onselect: (index: number) => void;
  onnavigate: (direction: -1 | 1) => void;
  onquickfix: (rangeIndex: number, fixIndex: number) => void;
  onfixall: () => void;
}

let {
  items,
  activeIndex,
  checking,
  parityWarning,
  error,
  fixDisabled,
  onselect,
  onnavigate,
  onquickfix,
  onfixall,
}: Props = $props();

const errors = $derived(items.filter((item) => item.diagnostic.severity === 'error').length);
const warnings = $derived(items.filter((item) => item.diagnostic.severity === 'warning').length);
const settledClean = $derived(!checking && !parityWarning && error === null && items.length === 0);
</script>

<section class="problems-panel" data-clean={settledClean} aria-labelledby="problems-heading">
  <div class="problems-header">
    <div class="problems-title">
      <h2 id="problems-heading">Problems</h2>
      <p class="summary">{errors} {errors === 1 ? 'error' : 'errors'} · {warnings} {warnings === 1 ? 'warning' : 'warnings'}</p>
      {#if settledClean}
        <span class="quiet">No problems found.</span>
      {/if}
    </div>
    <div class="commands">
      <button type="button" aria-label="Previous problem, Shift F8" disabled={items.length === 0} onclick={() => onnavigate(-1)}>Previous</button>
      <button type="button" aria-label="Next problem, F8" disabled={items.length === 0} onclick={() => onnavigate(1)}>Next</button>
      <button type="button" disabled={fixDisabled} onclick={onfixall}>Fix all safe issues</button>
    </div>
  </div>

  {#if parityWarning}
    <p class="parity" role="alert" data-testid="diagnostics-parity">
      Engine diagnostic parity warning: Go and Rust report different diagnostics for this revision.
    </p>
  {/if}

  {#if error !== null}
    <p class="parity engine-error" role="alert" data-testid="diagnostics-error">{error}</p>
  {/if}

  {#if checking}
    <p class="quiet" aria-busy="true">Checking the current source…</p>
  {:else if error !== null && items.length === 0}
    <p class="quiet">Diagnostics unavailable.</p>
  {:else if items.length > 0}
    <ul aria-label="Problems">
      {#each items as item, index (`${item.engine}:${item.diagnostic.code}:${item.diagnostic.span.start}:${index}`)}
        <li>
          <button
            type="button"
            class="problem"
            data-code={item.diagnostic.code}
            data-severity={item.diagnostic.severity}
            aria-label={accessibleName(item)}
            aria-current={activeIndex === index ? 'true' : undefined}
            onclick={() => onselect(index)}
          >
            <span class="problem-heading">
              <span class="severity">{item.diagnostic.severity}</span>
              <code>{item.diagnostic.code}</code>
              <span class="position">{item.diagnostic.line}:{item.diagnostic.column}</span>
            </span>
            <span class="problem-message">{item.diagnostic.message}</span>
            <span class="engine">{item.disagreement ? `${item.engine} (${item.disagreement.summary})` : item.engine}</span>
          </button>
          {#if item.diagnostic.code === 'common/empty-source'}
            <p class="help">Start with <code>flowchart TD</code>, then add <code>A --&gt; B</code> on the next line.</p>
          {:else if item.diagnostic.help !== ''}
            <p class="help">{item.diagnostic.help}</p>
          {/if}
          {#each safeFixesForItem(item) as fix, fixIndex (fix.title)}
            {@const ownerSuffix =
              item.disagreement?.fixOwner && item.disagreement.fixOwner !== 'Go and Rust'
                ? ` (${item.disagreement.fixOwner})`
                : ''}
            <button type="button" class="quick-fix" onclick={() => onquickfix(index, fixIndex)}>
              Quick fix{ownerSuffix}: {fix.title}
            </button>
          {/each}
          {#each item.diagnostic.fixes.filter((fix) => fix.safety === 'unsafe') as fix (fix.title)}
            <p class="help">Unsafe suggestion (not applied): {fix.title}</p>
          {/each}
        </li>
      {/each}
    </ul>
  {/if}
</section>

<style>
  .problems-panel,
  .problems-header,
  .commands,
  li {
    display: flex;
    flex-direction: column;
    gap: var(--sp-2);
  }

  .problems-header {
    padding-bottom: var(--sp-2);
    border-bottom: var(--stroke) solid var(--emd-border);
  }

  .problems-panel[data-clean='true'] {
    gap: 0;
  }

  .problems-panel[data-clean='true'] .problems-header {
    padding-bottom: 0;
    border-bottom: none;
  }

  .problems-title {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    gap: var(--sp-1) var(--sp-2);
  }

  .summary,
  .engine,
  .quiet {
    color: var(--emd-muted);
  }

  .summary,
  .quiet,
  .help {
    font-size: 14px;
    line-height: 20px;
  }

  .commands {
    align-items: stretch;
  }

  ul {
    display: flex;
    flex-direction: column;
    gap: var(--sp-3);
    margin: 0;
    padding: 0;
    list-style: none;
  }

  li {
    padding-left: var(--sp-2);
    border-left: var(--sp-1) solid var(--emd-border);
  }

  li:has(.problem[data-severity='error']) {
    border-left-color: var(--emd-error);
  }

  li:has(.problem[data-severity='warning']) {
    border-left-color: var(--emd-warning);
  }

  li:has(.problem[data-severity='info']) {
    border-left-color: var(--emd-accent);
  }

  .problem {
    display: flex;
    flex-direction: column;
    align-items: flex-start;
    gap: var(--sp-1);
    width: 100%;
    padding: var(--sp-2);
    text-align: left;
  }

  .problem[aria-current='true'] {
    border-color: var(--emd-accent);
  }

  .problem-heading {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    gap: var(--sp-2);
  }

  .severity {
    color: var(--emd-fg);
    font-size: 14px;
    font-weight: 600;
    text-transform: capitalize;
  }

  code {
    font-family: var(--font-mono);
    font-size: 14px;
  }

  .position,
  .engine {
    font-size: 14px;
    font-variant-numeric: tabular-nums;
  }

  .problem-message {
    line-height: 20px;
  }

  .help {
    margin-inline: var(--sp-2);
  }

  .quick-fix {
    align-self: flex-start;
    margin-inline: var(--sp-2);
  }

  .parity {
    padding: var(--sp-2);
    border-left: var(--sp-1) solid var(--emd-warning);
    background: var(--emd-surface);
  }

  .engine-error {
    border-left-color: var(--emd-error);
  }

  @media (min-width: 640px) {
    .problems-header {
      flex-direction: row;
      align-items: center;
      justify-content: space-between;
    }

    .commands {
      flex-direction: row;
      flex-wrap: wrap;
      justify-content: flex-end;
    }
  }
</style>
