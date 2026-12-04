package c4_test

import (
	"testing"
)

func TestLabelsDecodeEntities(t *testing.T) {
	m := resolve(t, "C4Context\nPerson(p#35;, \"A #quot;B #9829;\")\nSystem(s, \"S #35;\", \"D #35;escr\", \"sp#35;rite\", \"ta#9829;gs\", \"li#35;nk\")\nContainer(c, \"C #9829;\", \"T #35;ech\", \"D #quot;escr\", $label=\"L #9829;ab\")\nBoundary(b, \"B #35;oundary\", \"T #9829;ype\", \"ta#35;gs\", \"li#9829;nk\") {\nRel(p#35;, s, \"R #quot;el #35;\", \"RT #9829;ech\", \"RD #35;escr\")\n}\nUpdateElementStyle(s, \"bg#35;\", \"font#quot;\")\n")
	if len(m.Elements) != 3 {
		t.Fatalf("elements %d", len(m.Elements))
	}
	person := m.Elements[0]
	if person.ID != "p#35;" {
		t.Fatalf("alias %q", person.ID)
	}
	if person.Label.Value != "A \"B \u2665" {
		t.Fatalf("label %q", person.Label.Value)
	}
	system := m.Elements[1]
	if system.Label.Value != "S #" {
		t.Fatalf("label %q", system.Label.Value)
	}
	if got := field(t, system.Fields, "descr").Value; got != "D #escr" {
		t.Fatalf("descr %q", got)
	}
	if got := field(t, system.Fields, "sprite").Value; got != "sp#35;rite" {
		t.Fatalf("sprite %q", got)
	}
	if got := field(t, system.Fields, "tags").Value; got != "ta#9829;gs" {
		t.Fatalf("tags %q", got)
	}
	if got := field(t, system.Fields, "link").Value; got != "li#35;nk" {
		t.Fatalf("link %q", got)
	}
	if len(system.Attributes) < 2 || system.Attributes[1].Value.Value != "S #35;" {
		t.Fatalf("attributes %+v", system.Attributes)
	}
	container := m.Elements[2]
	if container.Label.Value != "L \u2665ab" {
		t.Fatalf("label %q", container.Label.Value)
	}
	if got := field(t, container.Fields, "techn").Value; got != "T #ech" {
		t.Fatalf("techn %q", got)
	}
	if got := field(t, container.Fields, "descr").Value; got != "D \"escr" {
		t.Fatalf("descr %q", got)
	}
	if len(m.Boundaries) != 1 {
		t.Fatalf("boundaries %d", len(m.Boundaries))
	}
	boundary := m.Boundaries[0]
	if boundary.ID != "b" {
		t.Fatalf("boundary id %q", boundary.ID)
	}
	if boundary.Label.Value != "B #oundary" {
		t.Fatalf("boundary label %q", boundary.Label.Value)
	}
	if got := field(t, boundary.Fields, "type").Value; got != "T \u2665ype" {
		t.Fatalf("type %q", got)
	}
	if got := field(t, boundary.Fields, "tags").Value; got != "ta#35;gs" {
		t.Fatalf("tags %q", got)
	}
	if got := field(t, boundary.Fields, "link").Value; got != "li#9829;nk" {
		t.Fatalf("link %q", got)
	}
	if len(m.Relations) != 1 {
		t.Fatalf("relations %d", len(m.Relations))
	}
	relation := m.Relations[0]
	if relation.From.Value != "p#35;" || relation.To.Value != "s" {
		t.Fatalf("endpoints %q %q", relation.From.Value, relation.To.Value)
	}
	if relation.Label.Value != "R \"el #" {
		t.Fatalf("relation label %q", relation.Label.Value)
	}
	if got := field(t, relation.Fields, "techn").Value; got != "RT \u2665ech" {
		t.Fatalf("techn %q", got)
	}
	if got := field(t, relation.Fields, "descr").Value; got != "RD #escr" {
		t.Fatalf("descr %q", got)
	}
	if len(system.Styles) != 2 || system.Styles[0].Value.Value != "bg#35;" || system.Styles[1].Value.Value != "font#quot;" {
		t.Fatalf("styles %+v", system.Styles)
	}
}
