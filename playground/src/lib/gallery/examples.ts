import catalog from '../../../../docs/examples/catalog.json';
import measurements from '../../../../docs/examples/versus/measurements.json';

const sourceFiles = import.meta.glob<string>('../../../../docs/examples/*.mmd', {
  eager: true,
  query: '?raw',
  import: 'default',
});
const textFiles = import.meta.glob<string>('../../../../docs/examples/*.txt', {
  eager: true,
  query: '?raw',
  import: 'default',
});
const svgFiles = import.meta.glob<string>('../../../../docs/examples/*.svg', {
  eager: true,
  query: '?url',
  import: 'default',
});
const mermaidFiles = import.meta.glob<string>('../../../../docs/examples/versus/*.mermaid.svg', {
  eager: true,
  query: '?url',
  import: 'default',
});

interface CatalogEntry {
  slug: string;
  title: string;
  kind: string;
  description: string;
}

export interface RendererMeasurement {
  median_ms: number;
  min_ms: number;
  max_ms: number;
  svg_bytes: number;
  deterministic: boolean;
  command: string;
}

export interface ExampleMeasurement {
  slug: string;
  emd: RendererMeasurement;
  mermaid: RendererMeasurement;
}

interface MeasurementFile {
  mermaid_package: string;
  mermaid_version: string;
  chrome_version: string;
  node_version: string;
  hyperfine_version: string;
  platform: string;
  cpu_model: string;
  kernel: string;
  warmup_runs: number;
  measured_runs: number;
  examples: ExampleMeasurement[];
}

export interface GalleryExample extends CatalogEntry {
  source: string;
  text: string;
  svg: string;
  mermaidSvg: string | null;
  measurement: ExampleMeasurement | null;
}

const measured = measurements as MeasurementFile;

function required(files: Record<string, string>, path: string): string {
  const value = files[path];
  if (value === undefined) {
    throw new Error(`Missing gallery asset: ${path}`);
  }
  return value;
}

export const MERMAID_COMPARISON = {
  version: measured.mermaid_version,
  chrome: measured.chrome_version,
  node: measured.node_version,
  hyperfine: measured.hyperfine_version,
  platform: measured.platform,
  cpu: measured.cpu_model,
  kernel: measured.kernel,
  warmupRuns: measured.warmup_runs,
  measuredRuns: measured.measured_runs,
};

export const GALLERY_EXAMPLES: GalleryExample[] = (catalog as CatalogEntry[]).map((entry) => {
  const prefix = `../../../../docs/examples/${entry.slug}`;
  const mermaidPath = `../../../../docs/examples/versus/${entry.slug}.mermaid.svg`;
  return {
    ...entry,
    source: required(sourceFiles, `${prefix}.mmd`),
    text: required(textFiles, `${prefix}.txt`),
    svg: required(svgFiles, `${prefix}.svg`),
    mermaidSvg: mermaidFiles[mermaidPath] ?? null,
    measurement: measured.examples.find((item) => item.slug === entry.slug) ?? null,
  };
});

export const GALLERY_MEASUREMENTS = GALLERY_EXAMPLES.filter(
  (example): example is GalleryExample & { measurement: ExampleMeasurement } => example.measurement !== null,
);
