import { defineConfig } from '@playwright/test';

const channel = process.env['PLAYWRIGHT_CHANNEL'];

export default defineConfig({
  testDir: './tests',
  timeout: 60_000,
  expect: { timeout: 20_000 },
  workers: 2,
  reporter: [['list']],
  use: {
    baseURL: 'http://127.0.0.1:4791/',
    trace: 'retain-on-failure',
    ...(channel === undefined || channel === '' ? {} : { channel }),
  },
  webServer: {
    command: 'node tests/server.ts 4791 4792',
    url: 'http://127.0.0.1:4791/tests/fixtures/api.html',
    reuseExistingServer: false,
    timeout: 30_000,
  },
});
