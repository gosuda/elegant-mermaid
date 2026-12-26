#!/usr/bin/env node
import { spawn } from 'node:child_process';
import { createReadStream, statSync } from 'node:fs';
import { createServer } from 'node:http';
import { extname, join, resolve, sep } from 'node:path';
import { pipeline } from 'node:stream';
import { fileURLToPath } from 'node:url';

const playgroundDir = fileURLToPath(new URL('../', import.meta.url));
const buildDir = resolve(playgroundDir, 'build');

const CONTENT_TYPES = {
  '.css': 'text/css; charset=utf-8',
  '.html': 'text/html; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.map': 'application/json; charset=utf-8',
  '.mjs': 'text/javascript; charset=utf-8',
  '.png': 'image/png',
  '.svg': 'image/svg+xml',
  '.txt': 'text/plain; charset=utf-8',
  '.wasm': 'application/wasm',
  '.woff2': 'font/woff2',
};

export function normalizeBasePath(raw) {
  const trimmed = (raw ?? '').trim().replace(/\/+$/, '');
  if (trimmed === '' || trimmed === '/') {
    return '';
  }
  return trimmed.startsWith('/') ? trimmed : `/${trimmed}`;
}

function isRegularFile(path) {
  return statSync(path, { throwIfNoEntry: false })?.isFile() === true;
}

export function resolveBuildFile(rootDir, relativeUrlPath) {
  let decoded;
  try {
    decoded = decodeURIComponent(relativeUrlPath);
  } catch {
    return { status: 400, file: null };
  }
  const target = resolve(rootDir, `.${decoded}`);
  if (target !== rootDir && !target.startsWith(`${rootDir}${sep}`)) {
    return { status: 404, file: null };
  }
  if (isRegularFile(target)) {
    return { status: 200, file: target };
  }
  const indexHtml = join(target, 'index.html');
  if (isRegularFile(indexHtml)) {
    return { status: 200, file: indexHtml };
  }
  if (!decoded.endsWith('/') && isRegularFile(`${target}.html`)) {
    return { status: 200, file: `${target}.html` };
  }
  return { status: 404, file: null };
}

export function handleRequest(rootDir, basePath, request, response) {
  const url = new URL(request.url ?? '/', 'http://127.0.0.1');
  if (basePath !== '') {
    if (url.pathname === basePath) {
      response.writeHead(308, { location: `${basePath}/${url.search}` }).end();
      return;
    }
    if (!url.pathname.startsWith(`${basePath}/`)) {
      response.writeHead(404).end();
      return;
    }
  }
  const relativePath = basePath === '' ? url.pathname : url.pathname.slice(basePath.length);
  const resolved = resolveBuildFile(rootDir, relativePath);
  if (resolved.file === null) {
    response.writeHead(resolved.status).end();
    return;
  }
  const type = CONTENT_TYPES[extname(resolved.file)] ?? 'application/octet-stream';
  response.writeHead(200, { 'cache-control': 'no-store', 'content-type': type });
  if (request.method === 'HEAD') {
    response.end();
    return;
  }
  pipeline(createReadStream(resolved.file), response, () => undefined);
}

function runPlaywright(basePath, playgroundUrl) {
  return new Promise((resolveExit, rejectExit) => {
    const child = spawn('pnpm', ['exec', 'playwright', 'test', 'tests/pages-artifact.spec.ts'], {
      cwd: playgroundDir,
      stdio: 'inherit',
      env: { ...process.env, BASE_PATH: basePath, PLAYGROUND_URL: playgroundUrl },
    });
    child.on('error', rejectExit);
    child.on('exit', (code, signal) => resolveExit(signal === null ? (code ?? 1) : 1));
  });
}

async function main() {
  if (!statSync(buildDir, { throwIfNoEntry: false })?.isDirectory()) {
    process.stderr.write(`pages-smoke: missing build directory ${buildDir}\n`);
    process.exit(1);
  }
  const basePath = normalizeBasePath(process.env.BASE_PATH);
  const server = createServer((req, res) => handleRequest(buildDir, basePath, req, res));
  await new Promise((resolveListen, rejectListen) => {
    server.once('error', rejectListen);
    server.listen(0, '127.0.0.1', resolveListen);
  });
  try {
    const address = server.address();
    if (address === null || typeof address === 'string') {
      throw new Error('unable to determine static server port');
    }
    const code = await runPlaywright(basePath, `http://127.0.0.1:${address.port}${basePath}/`);
    process.exitCode = code;
  } finally {
    server.closeAllConnections?.();
    await new Promise((resolveClose) => server.close(resolveClose));
  }
}

if (process.argv[1] !== undefined && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((error) => {
    process.stderr.write(`pages-smoke: ${String(error?.stack ?? error)}\n`);
    process.exit(1);
  });
}
