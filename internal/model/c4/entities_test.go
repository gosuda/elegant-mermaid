package c4_test

import (
	"testing"

	model "github.com/gosuda/elegant-mermaid/internal/model/c4"
)

func TestLabelsDecodeEntities(t *testing.T) {
	m := resolve(t, "C4Context\nPerson(p#35;, \"A #quot;B #9829;\")\nSystem(s, \"S #35;\", \"D #35;escr\", \"sp#35;rite\", \"ta#9829;gs\", \"li#35;nk\")\nContainer(c, \"C #9829;\", \"T #35;ech\", \"D #quot;escr\", $label=\"L #9829;ab\")\nBoundary(b, \"B #35;oundary\", \"T #9829;ype\", \"ta#35;gs\", \"li#9829;nk\") {\nRel(p#35;, s, \"R #quot;el #35;\", \"RT #9829;ech\", \"RD #35;escr\")\n}\nUpdateElementStyle(s, \"bg#35;\", \"font#quot;\")\n")
	if len(m.Elements) != 3 {
		t.Fatalf("elements %d", len(m.Elements))
	}
	assertLabelPerson(t, m.Elements[0])
	assertLabelSystemFields(t, m.Elements[1])
	assertLabelContainerFields(t, m.Elements[2])
	assertLabelC4Boundary(t, m)
	assertLabelC4Relation(t, m)
	assertLabelC4Styles(t, m.Elements[1])
}

func assertLabelPerson(t *testing.T, person model.Element) {
	t.Helper()
	if person.ID != "p#35;" {
		t.Fatalf("alias %q", person.ID)
	}
	if person.Label.Value != "A \"B \u2665" {
		t.Fatalf("label %q", person.Label.Value)
	}
}

func assertLabelSystemFields(t *testing.T, system model.Element) {
	t.Helper()
	if system.Label.Value != "S #" {
		t.Fatalf("label %q", system.Label.Value)
	}
	for _, tc := range []struct{ name, want string }{
		{"descr", "D #escr"},
		{"sprite", "sp#35;rite"},
		{"tags", "ta#9829;gs"},
		{"link", "li#35;nk"},
	} {
		if got := field(t, system.Fields, tc.name).Value; got != tc.want {
			t.Fatalf("%s %q", tc.name, got)
		}
	}
	if len(system.Attributes) < 2 || system.Attributes[1].Value.Value != "S #35;" {
		t.Fatalf("attributes %+v", system.Attributes)
	}
}

func assertLabelContainerFields(t *testing.T, container model.Element) {
	t.Helper()
	if container.Label.Value != "L \u2665ab" {
		t.Fatalf("label %q", container.Label.Value)
	}
	for _, tc := range []struct{ name, want string }{
		{"techn", "T #ech"},
		{"descr", "D \"escr"},
	} {
		if got := field(t, container.Fields, tc.name).Value; got != tc.want {
			t.Fatalf("%s %q", tc.name, got)
		}
	}
}

func assertLabelC4Boundary(t *testing.T, m *model.Model) {
	t.Helper()
	if len(m.Boundaries) != 1 {
		t.Fatalf("boundaries %d", len(m.Boundaries))
		return
	}
	boundary := m.Boundaries[0]
	if boundary.ID != "b" {
		t.Fatalf("boundary id %q", boundary.ID)
	}
	if boundary.Label.Value != "B #oundary" {
		t.Fatalf("boundary label %q", boundary.Label.Value)
	}
	for _, tc := range []struct{ name, want string }{
		{"type", "T \u2665ype"},
		{"tags", "ta#35;gs"},
		{"link", "li#9829;nk"},
	} {
		if got := field(t, boundary.Fields, tc.name).Value; got != tc.want {
			t.Fatalf("%s %q", tc.name, got)
		}
	}
}

func assertLabelC4Relation(t *testing.T, m *model.Model) {
	t.Helper()
	if len(m.Relations) != 1 {
		t.Fatalf("relations %d", len(m.Relations))
		return
	}
	relation := m.Relations[0]
	if relation.From.Value != "p#35;" || relation.To.Value != "s" {
		t.Fatalf("endpoints %q %q", relation.From.Value, relation.To.Value)
	}
	if relation.Label.Value != "R \"el #" {
		t.Fatalf("relation label %q", relation.Label.Value)
	}
	for _, tc := range []struct{ name, want string }{
		{"techn", "RT \u2665ech"},
		{"descr", "RD #escr"},
	} {
		if got := field(t, relation.Fields, tc.name).Value; got != tc.want {
			t.Fatalf("%s %q", tc.name, got)
		}
	}
}

func assertLabelC4Styles(t *testing.T, system model.Element) {
	t.Helper()
	if len(system.Styles) != 2 || system.Styles[0].Value.Value != "bg#35;" || system.Styles[1].Value.Value != "font#quot;" {
		t.Fatalf("styles %+v", system.Styles)
	}
}
