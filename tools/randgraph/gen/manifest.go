package gen

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

// TotalRandomCases is the full 7-family random corpus size (7 * 2000 = 14000).
const TotalRandomCases = 7 * CaseCount

var familyHeaders = map[string]string{
	"layered":  "flowchart TD",
	"sequence": "sequenceDiagram",
	"grid":     "block-beta",
	"tree":     "mindmap",
	"lanes":    "gitGraph",
	"chart":    "xychart-beta",
	"railroad": "railroad-beta",
}

// ExpectedHeader returns the canonical line-1 Mermaid header for a random family.
func ExpectedHeader(family string) (string, error) {
	h, ok := familyHeaders[family]
	if !ok {
		return "", fmt.Errorf("%w: %s", ErrFamily, family)
	}
	return h, nil
}

// WriteAllFamilies writes all 14,000 random cases and manifests below repoRoot.
func WriteAllFamilies(repoRoot string) error {
	for _, family := range Families() {
		if err := WriteFamilyAt(repoRoot, family); err != nil {
			return err
		}
	}
	return nil
}

// WriteFamilyAt writes 2,000 seeded random diagrams and `<family>.txt` below repoRoot.
func WriteFamilyAt(repoRoot, family string) error {
	if _, err := ExpectedHeader(family); err != nil {
		return err
	}
	relDir := filepath.ToSlash(filepath.Join("corpus", ".cache", "random", family))
	absDir := filepath.Join(repoRoot, filepath.FromSlash(relDir))
	if err := os.MkdirAll(absDir, 0o755); err != nil {
		return err
	}
	list := make([]string, 0, CaseCount)
	for i := range CaseCount {
		text, err := Source(family, i)
		if err != nil {
			return err
		}
		name := fmt.Sprintf("%04d.mmd", i)
		if err := os.WriteFile(filepath.Join(absDir, name), []byte(text), 0o644); err != nil {
			return err
		}
		list = append(list, relDir+"/"+name)
	}
	index := filepath.Join(repoRoot, "corpus", ".cache", "random", family+".txt")
	return os.WriteFile(index, []byte(strings.Join(list, "\n")+"\n"), 0o644)
}

// ValidateFamilyManifest checks that `<family>.txt` lists exact case IDs 0000..1999
// without omissions or duplicates and that every file starts with the family header.
func ValidateFamilyManifest(repoRoot, family string) (int, error) {
	wantHeader, err := ExpectedHeader(family)
	if err != nil {
		return 0, err
	}
	manifestPath := filepath.Join(repoRoot, "corpus", ".cache", "random", family+".txt")
	raw, err := os.ReadFile(manifestPath)
	if err != nil {
		return 0, fmt.Errorf("read manifest %s: %w", manifestPath, err)
	}
	lines := nonEmptyLines(string(raw))
	seen := make(map[string]int, len(lines))
	for idx, entry := range lines {
		if prev, dup := seen[entry]; dup {
			return 0, fmt.Errorf("family %s: repeated case path %s at lines %d and %d", family, entry, prev+1, idx+1)
		}
		seen[entry] = idx
	}
	if len(lines) != CaseCount {
		return 0, fmt.Errorf("family %s: expected %d cases, got %d", family, CaseCount, len(lines))
	}
	return verifyFamilyCaseEntries(repoRoot, family, wantHeader, lines)
}

func nonEmptyLines(text string) []string {
	var out []string
	for line := range strings.SplitSeq(text, "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed != "" {
			out = append(out, trimmed)
		}
	}
	return out
}

func verifyFamilyCaseEntries(repoRoot, family, wantHeader string, lines []string) (int, error) {
	prefix := fmt.Sprintf("corpus/.cache/random/%s/", family)
	for i, entry := range lines {
		wantPath := fmt.Sprintf("%s%04d.mmd", prefix, i)
		if entry != wantPath {
			return 0, fmt.Errorf("family %s: missing or out-of-order case ID at index %d: got %q, want %q", family, i, entry, wantPath)
		}
		content, err := os.ReadFile(filepath.Join(repoRoot, filepath.FromSlash(entry)))
		if err != nil {
			return 0, fmt.Errorf("family %s: missing case file %s: %w", family, entry, err)
		}
		firstLine, _, _ := strings.Cut(string(content), "\n")
		if strings.TrimSpace(firstLine) != wantHeader {
			return 0, fmt.Errorf("family %s: %s line 1 is %q, want %q", family, entry, firstLine, wantHeader)
		}
	}
	return len(lines), nil
}

// ValidateAllManifests verifies all 7 family shards and confirms 14,000 distinct inputs.
func ValidateAllManifests(repoRoot string) (int, error) {
	distinct := make(map[string]struct{}, TotalRandomCases)
	total := 0
	contents := make(map[string]string, TotalRandomCases)
	for _, family := range Families() {
		count, err := ValidateFamilyManifest(repoRoot, family)
		if err != nil {
			return 0, err
		}
		total += count
		manifestPath := filepath.Join(repoRoot, "corpus", ".cache", "random", family+".txt")
		raw, err := os.ReadFile(manifestPath)
		if err != nil {
			return 0, err
		}
		for _, entry := range nonEmptyLines(string(raw)) {
			distinct[entry] = struct{}{}
			body, err := os.ReadFile(filepath.Join(repoRoot, filepath.FromSlash(entry)))
			if err != nil {
				return 0, fmt.Errorf("read random input %s: %w", entry, err)
			}
			key := string(body)
			if prior, dup := contents[key]; dup {
				return 0, fmt.Errorf("duplicate random input content: %s and %s", prior, entry)
			}
			contents[key] = entry
		}
	}
	if total != TotalRandomCases || len(distinct) != TotalRandomCases {
		return 0, fmt.Errorf("expected %d distinct random inputs, got total=%d distinct=%d", TotalRandomCases, total, len(distinct))
	}
	return total, nil
}
