export type Rgba = readonly [number, number, number, number];

export interface ContrastSample {
  color: string;
  opacity?: number;
  backgrounds: readonly { color: string; opacity?: number }[];
  canvas?: Rgba;
}

export const WHITE: Rgba = [255, 255, 255, 1];
export const BLACK: Rgba = [0, 0, 0, 1];

function clampByte(value: number): number {
  return Math.min(255, Math.max(0, value));
}

function clampUnit(value: number): number {
  return Math.min(1, Math.max(0, value));
}

function parseAlphaToken(token: string): number {
  const trimmed = token.trim();
  if (trimmed.endsWith('%')) {
    const pct = Number(trimmed.slice(0, -1));
    if (!Number.isFinite(pct)) {
      throw new Error(`Unsupported CSS alpha value: "${token}"`);
    }
    return clampUnit(pct / 100);
  }
  const num = Number(trimmed);
  if (!Number.isFinite(num)) {
    throw new Error(`Unsupported CSS alpha value: "${token}"`);
  }
  return clampUnit(num);
}

function parseChannelToken(token: string, unitScale = false): number {
  const trimmed = token.trim();
  if (trimmed.endsWith('%')) {
    const pct = Number(trimmed.slice(0, -1));
    if (!Number.isFinite(pct)) {
      throw new Error(`Unsupported CSS channel value: "${token}"`);
    }
    return clampByte((pct / 100) * 255);
  }
  const num = Number(trimmed);
  if (!Number.isFinite(num)) {
    throw new Error(`Unsupported CSS channel value: "${token}"`);
  }
  return clampByte(unitScale ? num * 255 : num);
}

export function parseCssColor(raw: string): Rgba {
  const value = raw.trim().toLowerCase();
  if (value === 'transparent') {
    return [0, 0, 0, 0];
  }

  const hexMatch = value.match(/^#([0-9a-f]{3}|[0-9a-f]{4}|[0-9a-f]{6}|[0-9a-f]{8})$/);
  if (hexMatch !== null) {
    const digits = hexMatch[1] ?? '';
    if (digits.length === 3 || digits.length === 4) {
      const r = Number.parseInt(`${digits[0]}${digits[0]}`, 16);
      const g = Number.parseInt(`${digits[1]}${digits[1]}`, 16);
      const b = Number.parseInt(`${digits[2]}${digits[2]}`, 16);
      const a = digits.length === 4 ? Number.parseInt(`${digits[3]}${digits[3]}`, 16) / 255 : 1;
      return [r, g, b, a];
    }
    const r = Number.parseInt(digits.slice(0, 2), 16);
    const g = Number.parseInt(digits.slice(2, 4), 16);
    const b = Number.parseInt(digits.slice(4, 6), 16);
    const a = digits.length === 8 ? Number.parseInt(digits.slice(6, 8), 16) / 255 : 1;
    return [r, g, b, a];
  }

  const rgbMatch = value.match(/^rgba?\(([^)]+)\)$/);
  if (rgbMatch !== null) {
    const body = (rgbMatch[1] ?? '').trim();
    if (body.includes(',')) {
      const parts = body.split(',').map((part) => part.trim());
      if (parts.length !== 3 && parts.length !== 4) {
        throw new Error(`Unsupported CSS color syntax: "${raw}"`);
      }
      return [
        parseChannelToken(parts[0] ?? ''),
        parseChannelToken(parts[1] ?? ''),
        parseChannelToken(parts[2] ?? ''),
        parts[3] !== undefined ? parseAlphaToken(parts[3]) : 1,
      ];
    }
    const [channelsPart, alphaPart, ...extraSlash] = body.split('/');
    if (extraSlash.length > 0 || channelsPart === undefined) {
      throw new Error(`Unsupported CSS color syntax: "${raw}"`);
    }
    const channels = channelsPart.trim().split(/\s+/).filter(Boolean);
    if (channels.length !== 3) {
      throw new Error(`Unsupported CSS color syntax: "${raw}"`);
    }
    return [
      parseChannelToken(channels[0] ?? ''),
      parseChannelToken(channels[1] ?? ''),
      parseChannelToken(channels[2] ?? ''),
      alphaPart !== undefined ? parseAlphaToken(alphaPart) : 1,
    ];
  }

  const srgbMatch = value.match(/^color\(srgb\s+([^)]+)\)$/);
  if (srgbMatch !== null) {
    const body = (srgbMatch[1] ?? '').trim();
    const [channelsPart, alphaPart, ...extraSlash] = body.split('/');
    if (extraSlash.length > 0 || channelsPart === undefined) {
      throw new Error(`Unsupported CSS color syntax: "${raw}"`);
    }
    const channels = channelsPart.trim().split(/\s+/).filter(Boolean);
    if (channels.length !== 3) {
      throw new Error(`Unsupported CSS color syntax: "${raw}"`);
    }
    return [
      parseChannelToken(channels[0] ?? '', true),
      parseChannelToken(channels[1] ?? '', true),
      parseChannelToken(channels[2] ?? '', true),
      alphaPart !== undefined ? parseAlphaToken(alphaPart) : 1,
    ];
  }

  throw new Error(`Unsupported CSS color syntax: "${raw}"`);
}

export function withOpacity(color: Rgba, opacity = 1): Rgba {
  if (!Number.isFinite(opacity)) {
    throw new Error(`Invalid opacity: "${String(opacity)}"`);
  }
  return [color[0], color[1], color[2], clampUnit(color[3] * clampUnit(opacity))];
}

export function compositeOver(top: Rgba, bottom: Rgba): Rgba {
  const alpha = top[3] + bottom[3] * (1 - top[3]);
  if (alpha === 0) {
    return [0, 0, 0, 0];
  }
  const mix = (fg: number, bg: number): number => (fg * top[3] + bg * bottom[3] * (1 - top[3])) / alpha;
  return [mix(top[0], bottom[0]), mix(top[1], bottom[1]), mix(top[2], bottom[2]), alpha];
}

export function relativeLuminance(color: Rgba): number {
  const toLinear = (channel: number): number => {
    const srgb = clampByte(channel) / 255;
    return srgb <= 0.04045 ? srgb / 12.92 : ((srgb + 0.055) / 1.055) ** 2.4;
  };
  return 0.2126 * toLinear(color[0]) + 0.7152 * toLinear(color[1]) + 0.0722 * toLinear(color[2]);
}

export function contrastRatio(first: Rgba, second: Rgba): number {
  const l1 = relativeLuminance(first);
  const l2 = relativeLuminance(second);
  const high = Math.max(l1, l2);
  const low = Math.min(l1, l2);
  return (high + 0.05) / (low + 0.05);
}

/**
 * Resolves a foreground sample and its ancestor background stack from inner to outer over an opaque canvas,
 * returning the WCAG contrast ratio of the painted foreground pixels against the painted background pixels.
 */
export function measureCompositedContrast(sample: ContrastSample): number {
  const canvas = sample.canvas ?? WHITE;
  const layers: Rgba[] = [];
  for (const entry of sample.backgrounds) {
    const parsed = withOpacity(parseCssColor(entry.color), entry.opacity ?? 1);
    if (parsed[3] > 0) {
      layers.push(parsed);
      if (parsed[3] === 1) {
        break;
      }
    }
  }
  const paintedBg = layers.reduceRight((below, layer) => compositeOver(layer, below), canvas);
  const fg = withOpacity(parseCssColor(sample.color), sample.opacity ?? 1);
  const paintedFg = compositeOver(fg, paintedBg);
  return contrastRatio(paintedFg, paintedBg);
}
