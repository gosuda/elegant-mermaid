<script lang="ts">
import type { MergedDiagnostic } from '../diagnostics';
import type { EngineSnapshot } from '../engine-client';
import { ENGINE_IDS, ENGINE_NAME, type EngineId } from '../protocol';
import type { RenderTime } from '../view';

interface Props {
  snapshots: Record<EngineId, EngineSnapshot>;
  renderTimes: Record<EngineId, RenderTime>;
  active: readonly EngineId[];
  items: MergedDiagnostic[];
}

let { snapshots, renderTimes, active, items }: Props = $props();

const errors = $derived(items.filter((item) => item.diagnostic.severity === 'error').length);
const warnings = $derived(items.filter((item) => item.diagnostic.severity === 'warning').length);
const information = $derived(items.filter((item) => item.diagnostic.severity === 'info').length);
</script>

<footer class="status-bar" aria-label="Playground status">
  <div class="engines" aria-label="Engine status">
    {#each ENGINE_IDS as id (id)}
      {@const time = renderTimes[id]}
      <span class="engine-status" data-engine={id} data-state={snapshots[id].state}>
        <strong>{ENGINE_NAME[id]} {snapshots[id].state}</strong>
        {#if active.includes(id) && time !== 'idle'}
          <span>{time === 'pending' ? 'render pending' : `${time.toFixed(1)} ms`}</span>
        {/if}
      </span>
    {/each}
  </div>
  <p class="counts" aria-label={`${errors} ${errors === 1 ? 'error' : 'errors'}, ${warnings} ${warnings === 1 ? 'warning' : 'warnings'}, ${information} information`}>
    <span data-severity="error">{errors} {errors === 1 ? 'error' : 'errors'}</span>
    <span data-severity="warning">{warnings} {warnings === 1 ? 'warning' : 'warnings'}</span>
    <span>{information} info</span>
  </p>
  <p class="keyboard"><kbd>Ctrl/⌘ S</kbd> Render <kbd>F8</kbd> Next problem <kbd>Ctrl/⌘ .</kbd> Quick fix</p>
</footer>

<style>
  .status-bar,
  .engines,
  .counts,
  .keyboard {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: var(--sp-2) var(--sp-4);
  }

  .status-bar {
    justify-content: space-between;
    margin: 0 var(--gutter) var(--gutter);
    padding-block: var(--sp-2);
    border-top: var(--stroke) solid var(--emd-border);
    font-size: 14px;
    line-height: 20px;
  }

  .engine-status {
    display: inline-flex;
    gap: var(--sp-2);
    font-variant-numeric: tabular-nums;
  }

  .engine-status[data-state='error'] strong {
    color: var(--emd-error);
  }

  .engine-status[data-state='ready'] strong {
    color: var(--emd-success);
  }

  .engine-status[data-state='idle'] strong,
  .engine-status[data-state='loading'] strong,
  .counts span:last-child,
  .keyboard {
    color: var(--emd-muted);
  }

  kbd {
    padding-inline: var(--sp-1);
    border: var(--stroke) solid var(--emd-border);
    border-radius: var(--radius);
    background: var(--emd-surface);
    color: var(--emd-fg);
    font-family: var(--font-mono);
  }
</style>
