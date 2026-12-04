import adapter from '@sveltejs/adapter-static';
import { sveltekit } from '@sveltejs/kit/vite';
import { loadEnv } from 'vite';
import { defineConfig } from 'vitest/config';

export default defineConfig(({ mode }) => {
  const base = loadEnv(mode, '.', '').BASE_PATH ?? '';
  return {
    plugins: [
      sveltekit({
        adapter: adapter({ pages: 'build', assets: 'build', precompress: false, strict: true }),
        paths: { base: base as '' | `/${string}`, relative: false },
        prerender: {
          handleMissingId({ id, message }) {
            if (!id.startsWith('s=')) {
              throw new Error(message);
            }
          },
        },
      }),
    ],
    worker: { format: 'iife' },
    server: { fs: { allow: ['..'] } },
    test: {
      include: ['src/**/*.test.ts'],
      environment: 'node',
    },
  };
});
