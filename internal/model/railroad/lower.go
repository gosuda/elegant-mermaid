package railroad

import (
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/syntax"
	syn "github.com/gosuda/elegant-mermaid/internal/syntax/railroad"
)

func (r *resolver) lowerBody(body syn.Expression) Node {
	switch v := body.(type) {
	case *syn.EbnfChoice:
		return r.ebnfChoice(v)
	case *syn.AbnfAlternation:
		return r.abnfAlternation(v)
	case *syn.PegOrderedChoice:
		return r.pegChoice(v)
	}
	return r.lowerConstructor(body)
}

func (r *resolver) lowerConstructor(body syn.Expression) Node {
	switch v := body.(type) {
	case *syn.RailroadSequenceExpr:
		return collapseSequence(r.lowerAll(v.Elements))
	case *syn.RailroadChoiceExpr:
		return collapseChoice(r.lowerAll(v.Alternatives))
	case *syn.RailroadOptionalExpr:
		return &Optional{Element: r.lowerBody(v.Element)}
	case *syn.RailroadOneOrMoreExpr:
		return &Repetition{Element: r.lowerBody(v.Element), Min: 1, Max: Unbounded}
	case *syn.RailroadZeroOrMoreExpr:
		return &Repetition{Element: r.lowerBody(v.Element), Min: 0, Max: Unbounded}
	case *syn.RailroadTerminalExpr:
		return &Terminal{Value: syntax.DecodeEntities(v.Value.Text)}
	case *syn.RailroadNonTerminalExpr:
		return &NonTerminal{Name: syntax.DecodeEntities(v.Name.Text)}
	}
	special := body.(*syn.RailroadSpecialExpr)
	return &Special{Text: syntax.DecodeEntities(special.Text.Text)}
}

func (r *resolver) lowerAll(items []syn.Expression) []Node {
	out := make([]Node, len(items))
	for i, item := range items {
		out[i] = r.lowerBody(item)
	}
	return out
}

func collapseSequence(elements []Node) Node {
	if len(elements) == 1 {
		return elements[0]
	}
	return &Sequence{Elements: elements}
}

func collapseChoice(alternatives []Node) Node {
	if len(alternatives) == 1 {
		return alternatives[0]
	}
	return &Choice{Alternatives: alternatives}
}

func (r *resolver) ebnfChoice(c *syn.EbnfChoice) Node {
	alternatives := make([]Node, len(c.Alternatives))
	for i := range c.Alternatives {
		alternatives[i] = r.ebnfSequence(&c.Alternatives[i])
	}
	return collapseChoice(alternatives)
}

func (r *resolver) ebnfSequence(s *syn.EbnfSequence) Node {
	elements := make([]Node, len(s.Elements))
	for i := range s.Elements {
		elements[i] = r.ebnfTerm(&s.Elements[i])
	}
	return collapseSequence(elements)
}

func (r *resolver) ebnfTerm(t *syn.EbnfTerm) Node {
	node := r.ebnfPrimary(t.Base)
	for _, postfix := range t.Postfixes {
		node = r.ebnfPostfix(node, postfix)
	}
	return node
}

func (r *resolver) ebnfPostfix(node Node, postfix syn.EbnfPostfix) Node {
	switch postfix.(type) {
	case *syn.EbnfOptionalPostfix:
		return &Optional{Element: node}
	case *syn.EbnfZeroOrMorePostfix:
		return &Repetition{Element: node, Min: 0, Max: Unbounded}
	case *syn.EbnfOneOrMorePostfix:
		return &Repetition{Element: node, Min: 1, Max: Unbounded}
	}
	exception := postfix.(*syn.EbnfExceptionPostfix)
	return &Sequence{Elements: []Node{node, &Terminal{Value: "-"}, r.ebnfPrimary(exception.Except)}}
}

func (r *resolver) ebnfPrimary(primary syn.EbnfPrimary) Node {
	switch v := primary.(type) {
	case *syn.EbnfTerminal:
		return &Terminal{Value: syntax.DecodeEntities(v.Value.Text)}
	case *syn.EbnfNonTerminal:
		return &NonTerminal{Name: syntax.DecodeEntities(v.Name.Text)}
	case *syn.EbnfSpecial:
		return &Special{Text: syntax.DecodeEntities(v.Text.Text)}
	case *syn.EbnfGroup:
		return r.ebnfChoice(v.Element)
	case *syn.EbnfOptional:
		return &Optional{Element: r.ebnfChoice(v.Element)}
	}
	repetition := primary.(*syn.EbnfRepetition)
	return &Repetition{Element: r.ebnfChoice(repetition.Element), Min: 0, Max: Unbounded}
}

func (r *resolver) abnfAlternation(a *syn.AbnfAlternation) Node {
	alternatives := make([]Node, len(a.Alternatives))
	for i := range a.Alternatives {
		alternatives[i] = r.abnfConcatenation(&a.Alternatives[i])
	}
	return collapseChoice(alternatives)
}

func (r *resolver) abnfConcatenation(c *syn.AbnfConcatenation) Node {
	elements := make([]Node, len(c.Elements))
	for i := range c.Elements {
		elements[i] = r.abnfElement(&c.Elements[i])
	}
	return collapseSequence(elements)
}

func (r *resolver) abnfElement(e *syn.AbnfElement) Node {
	inner := r.abnfPrimary(e.Primary)
	if e.Repeat == nil {
		return inner
	}
	lower, upper, upperText := repeatBounds(e.Repeat.Text)
	if lower == 0 && upper == 1 {
		return &Optional{Element: inner}
	}
	if upper != Unbounded {
		r.repeatNotice(*e.Repeat, upperText)
	}
	return &Repetition{Element: inner, Min: lower, Max: upper}
}

func repeatBounds(text string) (lower, upper int64, upperText string) {
	lowerDigits, upperDigits, star := strings.Cut(text, "*")
	if !star {
		n := parseCount(text)
		return n, n, trimZeros(text)
	}
	upper = Unbounded
	if upperDigits != "" {
		upper = parseCount(upperDigits)
	}
	return parseCount(lowerDigits), upper, trimZeros(upperDigits)
}

func (r *resolver) abnfPrimary(primary syn.AbnfPrimary) Node {
	switch v := primary.(type) {
	case *syn.AbnfStringLiteral:
		return &Terminal{Value: syntax.DecodeEntities(v.Value.Text)}
	case *syn.AbnfNumVal:
		return &Terminal{Value: syntax.DecodeEntities(v.Value.Text)}
	case *syn.AbnfRuleName:
		return &NonTerminal{Name: syntax.DecodeEntities(v.Name.Text)}
	case *syn.AbnfGroup:
		return r.abnfAlternation(v.Element)
	}
	optional := primary.(*syn.AbnfOptionalGroup)
	return &Optional{Element: r.abnfAlternation(optional.Element)}
}

func (r *resolver) pegChoice(c *syn.PegOrderedChoice) Node {
	alternatives := make([]Node, len(c.Alternatives))
	for i := range c.Alternatives {
		alternatives[i] = r.pegSequence(&c.Alternatives[i])
	}
	return collapseChoice(alternatives)
}

func (r *resolver) pegSequence(s *syn.PegSequence) Node {
	elements := make([]Node, len(s.Elements))
	for i := range s.Elements {
		elements[i] = r.pegPrefix(&s.Elements[i])
	}
	return collapseSequence(elements)
}

func (r *resolver) pegPrefix(p *syn.PegPrefix) Node {
	inner := r.pegSuffix(&p.Suffix)
	if p.Operator == nil {
		return inner
	}
	return &Special{Text: p.Operator.Text + label(inner)}
}

func label(node Node) string {
	switch v := node.(type) {
	case *Terminal:
		return `"` + v.Value + `"`
	case *NonTerminal:
		return v.Name
	case *Special:
		return v.Text
	}
	return "(...)"
}

func (r *resolver) pegSuffix(s *syn.PegSuffix) Node {
	inner := r.pegPrimary(s.Primary)
	if s.Operator == nil {
		return inner
	}
	switch s.Operator.Kind {
	case "?":
		return &Optional{Element: inner}
	case "*":
		return &Repetition{Element: inner, Min: 0, Max: Unbounded}
	}
	return &Repetition{Element: inner, Min: 1, Max: Unbounded}
}

func (r *resolver) pegPrimary(primary syn.PegPrimary) Node {
	switch v := primary.(type) {
	case *syn.PegLiteral:
		return &Terminal{Value: syntax.DecodeEntities(v.Value.Text)}
	case *syn.PegIdentifier:
		return &NonTerminal{Name: syntax.DecodeEntities(v.Name.Text)}
	case *syn.PegGroup:
		return r.pegChoice(v.Element)
	}
	return &Special{Text: "."}
}
