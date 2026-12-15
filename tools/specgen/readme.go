package main

import (
	"bytes"
	"regexp"

	"github.com/gosuda/elegant-mermaid/internal/markdown"
)

const (
	readmeCode  = "`[^`\n]+`"
	readmeLocal = `\]\([[:alnum:]_.-][^\s:)]*\)`
)

var readmeTokens = regexp.MustCompile(readmeCode + "|" + readmeLocal)

func addCrateReadmes(files []outFile) []outFile {
	for _, file := range files {
		if file.path != "README.md" {
			continue
		}
		content := crateReadme(file.content)
		return append(files,
			outFile{path: "crates/elegant-mermaid/README.md", content: content},
			outFile{path: "crates/elegant-mermaid-cli/README.md", content: content},
		)
	}
	return files
}

func crateReadme(src []byte) []byte {
	var out bytes.Buffer
	out.Grow(len(src))
	for line, fenced := range markdown.LinesWithFences(src) {
		if !fenced && bytes.Contains(line, []byte("](")) {
			line = readmeTokens.ReplaceAllFunc(line, crateLink)
		}
		out.Write(line)
	}
	return out.Bytes()
}

func crateLink(token []byte) []byte {
	if !bytes.HasPrefix(token, []byte("](")) {
		return token
	}
	path, _, _ := bytes.Cut(token[2:len(token)-1], []byte("#"))
	switch string(path) {
	case "LICENSE", "THIRD_PARTY_NOTICES.md":
		return token
	}
	return append([]byte("](../../"), token[2:]...)
}
