package main

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/hex"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"

	"github.com/stretchr/testify/require"
)

type mirrorRoute struct {
	redirect string
	body     []byte
}

func TestInstallScriptInstallsFromManifestAndSingleChecksum(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX installer runs on Unix hosts")
	}

	muslArchive := buildInstallerArchive(t, "emd-v0.2.0-x86_64-unknown-linux-musl", "emd", "0.2.0")
	muslSum := sha256DigestHex(muslArchive)
	bsdArchive := buildInstallerArchive(t, "emd-go-v0.2.0-freebsd-amd64", "emd-go", "0.2.0")
	bsdSum := sha256DigestHex(bsdArchive)

	manifest := muslSum + "  emd-v0.2.0-x86_64-unknown-linux-musl.tar.gz\n" +
		bsdSum + "  emd-go-v0.2.0-freebsd-amd64.tar.gz\n"
	single := bsdSum + "  emd-go-v0.2.0-freebsd-amd64.tar.gz\n"

	srv := startReleaseMirror(t, map[string]mirrorRoute{
		"/releases/latest": {
			redirect: "/releases/tag/v0.2.0",
		},
		"/releases/download/v0.2.0/emd-v0.2.0-x86_64-unknown-linux-musl.tar.gz": {
			body: muslArchive,
		},
		"/releases/download/v0.2.0/SHA256SUMS": {
			body: []byte(manifest),
		},
		"/releases/download/v0.2.0/emd-go-v0.2.0-freebsd-amd64.tar.gz": {
			body: bsdArchive,
		},
		"/releases/download/v0.2.0/emd-go-v0.2.0-freebsd-amd64.tar.gz.sha256": {
			body: []byte(single),
		},
	})

	manifestBinDir := filepath.Join(t.TempDir(), "bin")
	out, err := executeInstallScript(t, map[string]string{
		"EMD_BASE_URL":    srv.URL + "/",
		"EMD_INSTALL_DIR": manifestBinDir,
		"EMD_TARGET":      "x86_64-unknown-linux-musl",
	})
	require.NoError(t, err, out)
	verOut, err := exec.Command(filepath.Join(manifestBinDir, "emd"), "--version").CombinedOutput()
	require.NoError(t, err)
	require.Equal(t, "emd 0.2.0\n", string(verOut))

	bsdBinDir := filepath.Join(t.TempDir(), "bsd-bin")
	out, err = executeInstallScript(t, map[string]string{
		"EMD_BASE_URL":    srv.URL,
		"EMD_VERSION":     "0.2.0",
		"EMD_INSTALL_DIR": bsdBinDir,
		"EMD_TARGET":      "freebsd-amd64",
	})
	require.NoError(t, err, out)
	verOut, err = exec.Command(filepath.Join(bsdBinDir, "emd"), "--version").CombinedOutput()
	require.NoError(t, err)
	require.Equal(t, "emd 0.2.0\n", string(verOut))
}

func TestInstallScriptRejectsTamperedInputsAndInsecureURLs(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX installer runs on Unix hosts")
	}

	validArchive := buildInstallerArchive(t, "emd-v0.2.0-x86_64-unknown-linux-musl", "emd", "0.2.0")
	wrongDigest := "0000000000000000000000000000000000000000000000000000000000000000"

	srv := startReleaseMirror(t, map[string]mirrorRoute{
		"/releases/download/v0.2.0/emd-v0.2.0-x86_64-unknown-linux-musl.tar.gz": {
			body: validArchive,
		},
		"/releases/download/v0.2.0/SHA256SUMS": {
			body: []byte(wrongDigest + "  emd-v0.2.0-x86_64-unknown-linux-musl.tar.gz\n"),
		},
	})

	tamperedDir := filepath.Join(t.TempDir(), "tampered")
	out, err := executeInstallScript(t, map[string]string{
		"EMD_BASE_URL":    srv.URL,
		"EMD_VERSION":     "v0.2.0",
		"EMD_INSTALL_DIR": tamperedDir,
		"EMD_TARGET":      "x86_64-unknown-linux-musl",
	})
	require.Error(t, err)
	require.Contains(t, out, "checksum mismatch")
	_, statErr := os.Stat(filepath.Join(tamperedDir, "emd"))
	require.ErrorIs(t, statErr, os.ErrNotExist)

	out, err = executeInstallScript(t, map[string]string{
		"EMD_BASE_URL":    "http://example.com/gosuda/elegant-mermaid",
		"EMD_VERSION":     "0.2.0",
		"EMD_INSTALL_DIR": t.TempDir(),
	})
	require.Error(t, err)
	require.Contains(t, out, "must use https unless the host is loopback")

	out, err = executeInstallScript(t, map[string]string{
		"EMD_BASE_URL":    "https://token@github.com/gosuda/elegant-mermaid",
		"EMD_VERSION":     "0.2.0",
		"EMD_INSTALL_DIR": t.TempDir(),
	})
	require.Error(t, err)
	require.Contains(t, out, "must not contain credentials")

	out, err = executeInstallScript(t, map[string]string{
		"EMD_BASE_URL":    srv.URL,
		"EMD_VERSION":     "0.2.0",
		"EMD_INSTALL_DIR": t.TempDir(),
		"EMD_TARGET":      "../traversal",
	})
	require.Error(t, err)
	require.Contains(t, out, "unsupported EMD_TARGET")
}

func buildInstallerArchive(t *testing.T, pkgName, binName, version string) []byte {
	t.Helper()
	script := []byte("#!/bin/sh\nif [ \"${1:-}\" = \"--version\" ]; then printf 'emd " + version + "\\n'; exit 0; fi\nexit 0\n")
	var buf bytes.Buffer
	gzw := gzip.NewWriter(&buf)
	tw := tar.NewWriter(gzw)
	hdr := &tar.Header{
		Name: pkgName + "/" + binName,
		Mode: 0o755,
		Size: int64(len(script)),
	}
	require.NoError(t, tw.WriteHeader(hdr))
	_, err := tw.Write(script)
	require.NoError(t, err)
	require.NoError(t, tw.Close())
	require.NoError(t, gzw.Close())
	return buf.Bytes()
}

func sha256DigestHex(payload []byte) string {
	sum := sha256.Sum256(payload)
	return hex.EncodeToString(sum[:])
}

func startReleaseMirror(t *testing.T, routes map[string]mirrorRoute) *httptest.Server {
	t.Helper()
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		route, ok := routes[r.URL.Path]
		if !ok {
			http.NotFound(w, r)
			return
		}
		if route.redirect != "" {
			http.Redirect(w, r, route.redirect, http.StatusFound)
			return
		}
		w.WriteHeader(http.StatusOK)
		_, _ = w.Write(route.body)
	}))
	t.Cleanup(srv.Close)
	return srv
}

func executeInstallScript(t *testing.T, overrides map[string]string) (string, error) {
	t.Helper()
	scriptPath := filepath.Join("..", "..", "install.sh")
	cmd := exec.Command("bash", scriptPath)
	env := os.Environ()
	for key, val := range overrides {
		env = append(env, key+"="+val)
	}
	cmd.Env = env
	out, err := cmd.CombinedOutput()
	return string(out), err
}
