package main

import (
	"bytes"
	"regexp"
)

const (
	readmeFences = "(?ms)^ {0,3}```[^\n]*\n.*?^ {0,3}```[ \t]*$|^ {0,3}~~~[^\n]*\n.*?^ {0,3}~~~[ \t]*$"
	readmeCode   = "`[^`\n]+`"
	readmeLocal  = `\]\([[:alnum:]_.-][^\s:)]*\)`
)

var readmeTokens = regexp.MustCompile(readmeFences + "|" + readmeCode + "|" + readmeLocal)

func addCrateReadmes(files []outFile) []outFile {
	for _, file := range files {
		if file.path != "README.md" {
			continue
		}
		content := readmeTokens.ReplaceAllFunc(file.content, crateLink)
		return append(files,
			outFile{path: "crates/elegant-mermaid/README.md", content: content},
			outFile{path: "crates/elegant-mermaid-cli/README.md", content: content},
		)
	}
	return files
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
