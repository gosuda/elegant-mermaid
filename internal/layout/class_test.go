package layout

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/gen"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/layout/layered"
	model "github.com/gosuda/elegant-mermaid/internal/model/class"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	parser "github.com/gosuda/elegant-mermaid/internal/syntax/class"
)

func TestClassDefaultStroke(t *testing.T) {
	f, diagnostics := parser.Parse([]byte("classDiagram\nA --> B\nA ..> B\n"), nil)
	if len(diagnostics) != 0 {
		t.Fatal(diagnostics)
	}
	m, diagnostics := model.Resolve(nil, f)
	if len(diagnostics) != 0 {
		t.Fatal(diagnostics)
	}
	in, err := FromClass(m, scene.ProfileVector, scene.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if in.Routes[0].Line != "normal" || in.Routes[1].Line != "dashed" {
		t.Fatal(in.Routes)
	}
}

func TestClassSize(t *testing.T) {
	size, err := ClassSize([][]string{{"Animal"}, {"+name", "+age"}, {}}, scene.ProfileCell)
	if err != nil || size != (geom.Size{W: 10, H: 8}) {
		t.Fatal(size, err)
	}
	size, err = ClassSize([][]string{{}, {}, {}}, scene.ProfileVector)
	if err != nil || size != (geom.Size{W: 2048, H: 3968}) {
		t.Fatal(size, err)
	}
	for _, test := range []struct {
		name   string
		rows   [][]string
		width  int32
		height int32
	}{
		{"italic member", [][]string{{"C"}, {"_AAAAAAAA_"}, {}}, styledAdvanceWidth(t, []scene.Run{{Text: "AAAAAAAA", Italic: true}}, 0) + 2*goldenConstant(t, "class.padding"), 3*goldenConstant(t, "line_h") + 2*goldenConstant(t, "class.separator")},
		{"body member", [][]string{{"C"}, {"AAAAAAAA"}, {}}, styledAdvanceWidth(t, []scene.Run{{Text: "AAAAAAAA"}}, 0) + 2*goldenConstant(t, "class.padding"), 3*goldenConstant(t, "line_h") + 2*goldenConstant(t, "class.separator")},
		{"forced member break", [][]string{{"C"}, {"_AAAAAAAA_<BR />B"}, {}}, styledAdvanceWidth(t, []scene.Run{{Text: "AAAAAAAA", Italic: true}}, 0) + 2*goldenConstant(t, "class.padding"), 4*goldenConstant(t, "line_h") + 2*goldenConstant(t, "class.separator")},
	} {
		t.Run(test.name, func(t *testing.T) {
			got, err := ClassSize(test.rows, scene.ProfileVector)
			if err != nil || got != (geom.Size{W: test.width, H: test.height}) {
				t.Fatalf("styled class size = %v, %v; want %d x %d", got, err, test.width, test.height)
			}
		})
	}
}

func TestClassCompartments(t *testing.T) {
	src := []byte("classDiagram\nclass Animal {\n+name\n+run()\n}\nAnimal <|-- Dog\n")
	f, ds := parser.Parse(src, nil)
	if len(ds) > 0 {
		t.Fatal(ds)
	}
	m, ds := model.Resolve(src, f)
	if len(ds) > 0 {
		t.Fatal(ds)
	}
	in, _ := FromClass(m, scene.ProfileCell, scene.Options{})
	s, _, err := Layout(in)
	if err != nil {
		t.Fatal(err)
	}
	result, err := cells.Render(s, cells.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, text := range []string{"Animal", "+name", "+run()", "Dog"} {
		if !strings.Contains(string(result.Text), text) {
			t.Fatalf("missing %s:\n%s", text, result.Text)
		}
	}
	if result.RefusedClusters != 0 {
		t.Fatal(result.RefusedClusters)
	}
	t.Run("styled body", testStyledClassBody)
}

func testStyledClassBody(t *testing.T) {
	d := ParseDiagram([]byte("classDiagram\nclass C {\n+_AAAAAAAA_\n}\n"))
	in, err := d.Input(scene.ProfileVector, scene.Options{})
	if err != nil {
		t.Fatal(err)
	}
	s, _, err := Layout(in)
	if err != nil {
		t.Fatal(err)
	}
	want := []scene.Run{{Text: "+"}, {Text: "AAAAAAAA", Italic: true}}
	text := classBodyText(s, "C")
	if text == nil {
		t.Fatal("missing styled class body")
	}
	if !slices.Equal(text.Lines[0], want) {
		t.Fatalf("member runs = %#v; want %#v", text.Lines[0], want)
	}
	width := styledAdvanceWidth(t, want, 0)
	if text.Rect.W != width {
		t.Fatalf("member content width = %d; want %d", text.Rect.W, width)
	}
}

func classBodyText(s scene.Scene, owner string) *scene.Text {
	for _, group := range s.Groups {
		if group.Owner != owner {
			continue
		}
		for _, item := range group.Items {
			text, ok := item.(*scene.Text)
			if ok && text.Role == scene.TextRoleBody && len(text.Lines) != 0 {
				return text
			}
		}
	}
	return nil
}

func TestClassMultilineHeadingRows(t *testing.T) {
	rows := classRows(model.Class{Label: "First\nSecond"})
	size, err := ClassSize(rows, scene.ProfileCell)
	if err != nil || size.H != 8 || len(rows[0]) != 2 {
		t.Fatal(rows, size, err)
	}
}

func TestClassAbsentTargetMarkerDump(t *testing.T) {
	src := []byte("classDiagram\nA -- B\nnote for A \"note\"\n")
	f, ds := parser.Parse(src, nil)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	m, ds := model.Resolve(src, f)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	in, _ := FromClass(m, scene.ProfileVector, scene.Options{})
	var dump strings.Builder
	if err := WriteModelDump(&dump, in); err != nil {
		t.Fatal(err)
	}
	if strings.Count(dump.String(), "\"marker_end\":\"none\"") != 2 {
		t.Fatal(dump.String())
	}
}

func styledAdvanceWidth(t *testing.T, runs []scene.Run, ordinary uint8) int32 {
	t.Helper()
	var sum int64
	for _, run := range runs {
		weight := ordinary
		if run.Bold {
			weight = 1
		} else if run.Italic {
			weight = 0
		}
		for _, cp := range run.Text {
			sum += authoritativeAdvance(t, cp, weight)
		}
	}
	upem := int64(gen.AdvancesUpem[ordinary])
	return int32((sum*14*64 + upem - 1) / upem)
}

func authoritativeAdvance(t *testing.T, cp rune, weight uint8) int64 {
	t.Helper()
	for _, advance := range gen.Advances {
		if advance.CP == uint32(cp) && advance.Weight == weight {
			return int64(advance.Units)
		}
	}
	t.Fatalf("missing authoritative advance for %q at weight %d", cp, weight)
	return 0
}

func TestClassEmptyPhysicalMemberRows(t *testing.T) {
	cases := []struct {
		name    string
		class   model.Class
		rows    [][]string
		display [][]string
		regions []int
	}{
		{"blank heading only", physicalRowClass("A", "\nA\n\nB\n", nil, []string{"+attr"}, []string{"+method()"}), [][]string{{"", "A", "", "B", ""}, {"+attr"}, {"+method()"}}, nil, nil},
		{"blank heading and attribute", physicalRowClass("A", "A\n\nB", nil, []string{"+x\n\n+y"}, []string{"+method()"}), [][]string{{"A", "", "B"}, {"+x", "", "+y"}, {"+method()"}}, nil, []int{3, 3, 1}},
		{"attribute leading internal and trailing empty rows", physicalRowClass("A", "C", nil, []string{"\n+first", "+mid\n\n+last\n"}, []string{"+run()"}), [][]string{{"C"}, {"", "+first", "+mid", "", "+last", ""}, {"+run()"}}, nil, []int{1, 6, 1}},
		{"method empty rows with no attributes", physicalRowClass("A", "C", nil, nil, []string{"+a()\n\n+b()\n"}), [][]string{{"C"}, {}, {"+a()", "", "+b()", ""}}, nil, []int{1, 0, 4}},
		{"attribute empty rows with no methods", physicalRowClass("A", "C", nil, []string{"+x\n\n+y"}, nil), [][]string{{"C"}, {"+x", "", "+y"}, {}}, nil, []int{1, 3, 0}},
		{"blank annotation only", physicalRowClass("A", "C", []string{"one\n\nthree"}, []string{"+x"}, []string{"+m()"}), [][]string{{"«one", "", "three»", "C"}, {"+x"}, {"+m()"}}, nil, nil},
		{"annotation heading and attribute blanks counted", physicalRowClass("A", "A\n\nB", []string{"one\n\nthree"}, []string{"+x\n\n+y"}, []string{"+m()"}), [][]string{{"«one", "", "three»", "A", "", "B"}, {"+x", "", "+y"}, {"+m()"}}, nil, []int{6, 3, 1}},
		{"member line breaks without empty rows", physicalRowClass("A", "C", nil, []string{"+x\n+y"}, []string{"+m()\n+n()"}), [][]string{{"C"}, {"+x", "+y"}, {"+m()", "+n()"}}, nil, nil},
		{"forced break blank is not a physical empty row", physicalRowClass("A", "C", nil, []string{"+x<br><br>y"}, []string{"+m()"}), [][]string{{"C"}, {"+x<br><br>y"}, {"+m()"}}, [][]string{{"C"}, {"+x", "", "y"}, {"+m()"}}, nil},
		{"empty member text is one empty row", physicalRowClass("A", "C", nil, []string{""}, nil), [][]string{{"C"}, {""}, {}}, nil, []int{1, 1, 0}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
				in, ds := FromClass(&model.Model{Classes: []model.Class{tc.class}}, profile, scene.Options{})
				if len(ds) != 0 {
					t.Fatalf("profile %v diagnostics %v", profile, ds)
				}
				assertClassPhysicalRows(t, in, 0, classRowsExpectation{tc.rows, tc.display, tc.regions})
			}
		})
	}
}

func TestClassDecodedBlankHeadingAndMemberRows(t *testing.T) {
	src := []byte("classDiagram\nclass A[\"A#10;#10;B\"]\nclass A {\n+x#10;#10;y\n+method()\n}\n")
	f, ds := parser.Parse(src, nil)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	m, ds := model.Resolve(src, f)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	if len(m.Classes) != 1 {
		t.Fatalf("classes = %v; want one", m.Classes)
	}
	rows := [][]string{{"A", "", "B"}, {"+x", "", "y"}, {"+method()"}}
	for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		in, ds := FromClass(m, profile, scene.Options{})
		if len(ds) != 0 {
			t.Fatalf("profile %v diagnostics %v", profile, ds)
		}
		assertClassPhysicalRows(t, in, 0, classRowsExpectation{rows, nil, []int{3, 3, 1}})
	}
}

func TestClassBlankMemberRegionParentAndStripping(t *testing.T) {
	classes := []model.Class{
		physicalRowClass("A", "Alpha", nil, []string{"+a"}, []string{"+m()"}),
		physicalRowClass("B", "Bee", nil, []string{"+x\n\n+y"}, []string{"+method()"}),
	}
	in, ds := FromClass(&model.Model{Classes: classes}, scene.ProfileVector, scene.Options{})
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	first := [][]string{{"Alpha"}, {"+a"}, {"+m()"}}
	if !slices.EqualFunc(in.ClassRows[0], first, func(a, b []string) bool { return slices.Equal(a, b) }) {
		t.Fatalf("first class rows = %q; want %q", in.ClassRows[0], first)
	}
	if in.Boxes[0].Text != compartmentText(first) {
		t.Fatalf("first class text = %q; want %q", in.Boxes[0].Text, compartmentText(first))
	}
	assertClassPhysicalRows(t, in, 1, classRowsExpectation{[][]string{{"Bee"}, {"+x", "", "+y"}, {"+method()"}}, nil, []int{1, 3, 1}})
	state := Input{
		Kind:    "state",
		Profile: scene.ProfileVector,
		Boxes: []Box{
			{ID: "g", Role: scene.RoleGroup},
			{ID: "A", Role: scene.RoleNode, Parent: "g", Exclusive: true},
		},
		RegionSets: []layered.RegionSet{{Parent: 0, Regions: []int{1}}},
	}
	if got := familyInput(state); !slices.EqualFunc(got.RegionSets, state.RegionSets, func(a, b layered.RegionSet) bool {
		return a.Parent == b.Parent && slices.Equal(a.Regions, b.Regions)
	}) {
		t.Fatalf("shared family input region sets = %v; want state regions %v kept", got.RegionSets, state.RegionSets)
	}
}

func physicalRowClass(id, label string, annotations, attrs, meths []string) model.Class {
	c := model.Class{ID: id, Label: label, Annotations: annotations}
	for _, text := range attrs {
		c.Attributes = append(c.Attributes, model.Member{Text: text})
	}
	for _, text := range meths {
		c.Methods = append(c.Methods, model.Member{Text: text})
	}
	return c
}

type classRowsExpectation struct {
	rows, display [][]string
	regions       []int
}

func assertClassPhysicalRows(t *testing.T, in Input, boxIndex int, want classRowsExpectation) {
	rows, display, regions := want.rows, want.display, want.regions
	t.Helper()
	if display == nil {
		display = rows
	}
	require.Equal(t, rows, in.ClassRows[boxIndex])
	require.Equal(t, compartmentText(rows), in.Boxes[boxIndex].Text)
	assertClassRegionsDump(t, in, boxIndex, regions)
	family, _, err := classFamilyInput(in)
	require.NoError(t, err)
	require.Empty(t, family.RegionSets)
	s, _, err := Layout(in)
	require.NoError(t, err)
	assertClassCompartmentScene(t, s, in.Boxes[boxIndex].ID, display)
}

func assertClassRegionsDump(t *testing.T, in Input, boxIndex int, regions []int) {
	t.Helper()
	profile := in.Profile
	var dump strings.Builder
	if err := WriteModelDump(&dump, in); err != nil {
		t.Fatal(err)
	}
	if regions == nil {
		require.NotContains(t, dump.String(), `"regions"`, "%s", profile)
		return
	}
	want := fmt.Sprintf(`"regions":[[%d,%d,%d,%d]]`, boxIndex, regions[0], regions[1], regions[2])
	require.Contains(t, dump.String(), want, "%s", profile)
}

func assertClassCompartmentScene(t *testing.T, s scene.Scene, owner string, display [][]string) {
	t.Helper()
	b := slices.IndexFunc(s.Boxes, func(box scene.Box) bool { return box.ID == owner })
	g := slices.IndexFunc(s.Groups, func(group *scene.Group) bool { return group.Owner == owner })
	require.GreaterOrEqual(t, b, 0)
	require.GreaterOrEqual(t, g, 0)
	var texts []*scene.Text
	var dividers []int32
	for _, item := range s.Groups[g].Items {
		switch v := item.(type) {
		case *scene.Text:
			texts = append(texts, v)
		case *scene.Polyline:
			require.Equal(t, "rule", v.Style)
			require.Len(t, v.Points, 2)
			require.Equal(t, v.Points[0].Y, v.Points[1].Y)
			dividers = append(dividers, v.Points[0].Y)
		}
	}
	require.Len(t, texts, 3)
	require.Len(t, dividers, 2)
	profile := s.Options.Profile
	y := s.Boxes[b].Rect.Y
	if profile == scene.ProfileCell {
		y++
	}
	for i, text := range texts {
		require.Equal(t, i == 0, text.Role == scene.TextRoleLabel)
		require.Equal(t, display[i], classPlainLines(text))
		height := int32(max(1, len(display[i]))) * classConstant(profile, "line_h")
		require.Equal(t, y, text.Rect.Y)
		require.Equal(t, height, text.Rect.H)
		y += height
		if i < len(dividers) {
			require.Equal(t, y, dividers[i])
			y += classConstant(profile, "class.separator")
		}
	}
}

func classPlainLines(text *scene.Text) []string {
	lines := make([]string, len(text.Lines))
	for i, line := range text.Lines {
		var row strings.Builder
		for _, run := range line {
			row.WriteString(run.Text)
		}
		lines[i] = row.String()
	}
	return lines
}
