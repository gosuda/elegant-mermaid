package layout

import (
	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/layout/layered"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func layoutState(in Input) (scene.Scene, []diag.Diagnostic, error) {
	input := familyInput(in)
	for i, b := range in.Boxes {
		input.Boxes[i].Shape = b.Shape
		input.Text[i] = b.Text
	}
	options := resolveOptions(in.Options)
	options.Profile, options.Direction = in.Profile, in.Direction
	var budget bool
	s, err := layered.LayoutFamily(input, layered.Options{
		Scene:           options,
		BudgetExhausted: &budget,
		PlaceLabels: func(s *scene.Scene) error {
			refineStateGroupBoundaries(in, s)
			return nil
		},
	})
	var ds []diag.Diagnostic
	if budget {
		ds = append(ds, diag.Diagnostic{Code: "layout/budget-exhausted", Severity: diag.SeverityInfo, Message: "layout stopped at its iteration cap"})
	}
	if err != nil {
		return s, ds, err
	}
	if err := paintState(in, &s); err != nil {
		return s, ds, err
	}
	return s, ds, outlinePorts(in, &s)
}
