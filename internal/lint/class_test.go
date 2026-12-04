package lint

import "testing"

func TestClassLintRules(t *testing.T) {
	cases := []struct{ code, trigger, clean string }{
		{"class/duplicate-class", "classDiagram\nclass A\nclass A\n", "classDiagram\nclass A\nclass B\n"},
		{"class/no-duplicate-methods", "classDiagram\nclass A {\n+run() void\n+run() void\n}\n", "classDiagram\nclass A {\n+run() void\n+stop() void\n}\n"},
	}
	for _, tc := range cases {
		t.Run(tc.code, func(t *testing.T) {
			row := Row{Code: tc.code, Summary: "finding", Help: "help"}
			for _, input := range []struct {
				source string
				want   int
			}{{tc.trigger, 1}, {tc.clean, 0}} {
				checkClassRuleCase(t, tc.code, input.source, input.want, row)
			}
		})
	}
}

func checkClassRuleCase(t *testing.T, code, text string, want int, row Row) {
	t.Helper()
	a := Analyze([]byte(text))
	a.parseKind()
	got := classLint(a.classModel, row)
	if len(got) != want {
		t.Fatalf("%s: got %d findings, want %d", text, len(got), want)
	}
	for _, d := range got {
		if d.Code != code || d.Message != "finding" || d.Help != "help" || d.Span.Start < 0 || d.Span.End > len(text) || d.Span.End <= d.Span.Start {
			t.Fatalf("bad diagnostic: %+v", d)
		}
	}
}

func TestClassTextRules(t *testing.T) {
	const typo, generics, undefined = "class/relation-arrow-typo", "class/angle-generics", "class/undefined-class"
	checkUMLTextCases(t, []umlTextCase{
		{typo, "classDiagram\nA <|-- B\nA --> B\nA -- B\nmy-class ..|> other.name\n", 0, ""},
		{typo, "classDiagram\nA -o B\n", 1, "classDiagram\nA --o B\n"},
		{typo, "classDiagram\nA \"1\" *- \"many\" B\n", 1, "classDiagram\nA \"1\" *-- \"many\" B\n"},
		{typo, "classDiagram\nA <| -- B\nA -- * C\n", 2, "classDiagram\nA <|-- B\nA --* C\n"},
		{typo, "classDiagram\nA -- > B\nnote for A \"x <- y\n", 1, ""},
		{generics, "classDiagram\nclass A<<interface>>\nclass B~T~\nclass C<D<E>>\n", 0, ""},
		{generics, "classDiagram\nclass Map<K, V>\n", 1, "classDiagram\nclass Map~K, V~\n"},
		{undefined, "classDiagram\nclass A:::x\nclass B:::default\nclass C:::z\nclassDef x fill:#f00\nclassDef y,z fill:#0f0\n", 0, ""},
		{undefined, "classDiagram\nclass A\ncssClass \"A\" missing\n", 1, ""},
	})
}
