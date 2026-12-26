package layout_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func layoutDiagramMetrics(t *testing.T, src string, profile scene.Profile) (scene.Scene, scene.Metrics) {
	t.Helper()
	d := layout.ParseDiagram([]byte(src))
	for _, diag := range d.Diagnostics {
		if diag.Severity.String() == "error" {
			t.Fatalf("parse diagnostic %s: %s", diag.Code, diag.Message)
		}
	}
	in, err := d.Input(profile, scene.Options{})
	if err != nil {
		t.Fatalf("diagram input failed: %v", err)
	}
	s, _, err := layout.Layout(in)
	if err != nil {
		t.Fatalf("diagram layout failed: %v", err)
	}
	metrics, err := scene.MeasureMetrics(&s.Dump, 0)
	if err != nil || !metrics.HardOK {
		t.Fatalf("diagram metrics invalid: err=%v hard_ok=%v", err, metrics.HardOK)
	}
	return s, metrics
}

func layoutFlowchartMetrics(t *testing.T, src string, profile scene.Profile) (scene.Scene, scene.Metrics) {
	t.Helper()
	return layoutDiagramMetrics(t, src, profile)
}

func layoutStateMetrics(t *testing.T, src string) (scene.Scene, scene.Metrics) {
	t.Helper()
	return layoutDiagramMetrics(t, src, scene.ProfileVector)
}

func layoutSwimlaneMetrics(t *testing.T, src string) (scene.Scene, scene.Metrics) {
	t.Helper()
	return layoutDiagramMetrics(t, src, scene.ProfileVector)
}

func readCorpusFixture(t *testing.T, rel string) string {
	t.Helper()
	raw, err := os.ReadFile(filepath.Join("..", "..", rel))
	if err != nil {
		t.Fatalf("read fixture %s: %v", rel, err)
	}
	return string(raw)
}

func TestL1ReciprocalHubFixturesAndDirections(t *testing.T) {
	_, mMatrix := layoutFlowchartMetrics(t, readCorpusFixture(t, "corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_port_alignment_matrix.mmd"), scene.ProfileVector)
	if mMatrix.Crossings >= 121 || mMatrix.SoftCost > 1747 {
		t.Fatalf("port matrix regression: crossings=%d cost=%d", mMatrix.Crossings, mMatrix.SoftCost)
	}
	_, mHub := layoutFlowchartMetrics(t, readCorpusFixture(t, "corpus/flowchart/mermaid-rs-renderer/docs~comparison_sources~flowchart_hub_spoke.mmd"), scene.ProfileVector)
	if mHub.Crossings != 0 || mHub.SoftCost > 365 {
		t.Fatalf("hub spoke regression: crossings=%d cost=%d", mHub.Crossings, mHub.SoftCost)
	}
	for _, dir := range []string{"LR", "RL", "TB", "BT"} {
		src := "flowchart " + dir + "\n  H[Hub] --> A[Alpha]\n  A --> H\n  H --> B[Beta]\n  B --> H\n  H --> C[Gamma]\n  C --> H\n"
		_, m := layoutFlowchartMetrics(t, src, scene.ProfileVector)
		if m.Crossings != 0 {
			t.Fatalf("direction %s expected 0 crossings, got %d", dir, m.Crossings)
		}
	}
	_, mFan := layoutFlowchartMetrics(t, "flowchart LR\n  H --> A\n  H --> B\n  H --> C\n  H --> D\n", scene.ProfileVector)
	if mFan.Crossings != 0 {
		t.Fatalf("one-way fan crossings=%d", mFan.Crossings)
	}
	_, mCycle := layoutFlowchartMetrics(t, "flowchart LR\n  A --> B\n  B --> C\n  C --> A\n", scene.ProfileVector)
	if mCycle.Crossings != 0 {
		t.Fatalf("isolated cycle crossings=%d", mCycle.Crossings)
	}
}

func TestL2RepeatedStateCaptionsAndControl(t *testing.T) {
	s, m := layoutStateMetrics(t, readCorpusFixture(t, "corpus/state/mermaid/state-diagram-v2~nightly-check~should-render-edge-labels-correctly.mmd"))
	if m.Crossings >= 19 || m.SoftCost > 1008 {
		t.Fatalf("state edge labels regression: crossings=%d cost=%d", m.Crossings, m.SoftCost)
	}
	var repeated []scene.Label
	for _, l := range s.Labels {
		if strings.HasPrefix(l.Text, "Transition4") {
			repeated = append(repeated, l)
		}
	}
	if len(repeated) < 2 {
		t.Fatalf("expected repeated Transition4 labels, got %d", len(repeated))
	}
	for i := 1; i < len(repeated); i++ {
		if repeated[i].Owner == repeated[0].Owner && repeated[i].Rect == repeated[0].Rect {
			t.Fatalf("repeated labels collapsed onto identical owner and rect")
		}
	}
	sCtrl, _ := layoutStateMetrics(t, "stateDiagram-v2\n  state G1 {\n    A --> B\n  }\n  state G2 {\n    C --> D\n  }\n  G1 --> G2 : once\n  G2 --> G1 : back\n")
	if len(sCtrl.Routes) != 4 {
		t.Fatalf("unexpected route count %d", len(sCtrl.Routes))
	}
}

func TestL3SwimlaneBoundariesAndHeadings(t *testing.T) {
	_, mPebr := layoutSwimlaneMetrics(t, readCorpusFixture(t, "corpus/swimlane/mermaid/swimlanes~pr-check~pebr-2-edge-intrudes-lane-label.mmd"))
	if mPebr.Crossings >= 12 || mPebr.SoftCost > 399 {
		t.Fatalf("pebr-2 regression: crossings=%d cost=%d", mPebr.Crossings, mPebr.SoftCost)
	}
	sMessy, mMessy := layoutSwimlaneMetrics(t, readCorpusFixture(t, "corpus/swimlane/mermaid/swimlanes~pr-check~14-messy-layout.mmd"))
	if mMessy.Crossings != 0 {
		t.Fatalf("14-messy-layout introduced crossings: %d", mMessy.Crossings)
	}
	if countSwimlaneHeadings(sMessy) == 0 {
		t.Fatalf("expected preserved swimlane group headings")
	}
	_, mMulti := layoutSwimlaneMetrics(t, "swimlane-beta\n  subgraph L1[\"First Lane<br/>Header\"]\n    A --> B\n  end\n  subgraph L2[\"Second Lane<br/>Header\"]\n    C --> D\n  end\n  A --> C\n  B --> D\n  D --> A\n")
	if !mMulti.HardOK {
		t.Fatalf("multiline swimlane failed hard constraints")
	}
}

func TestL4MixedReturnLabelWidthsAndUniformEquivalence(t *testing.T) {
	mixed := "flowchart TB\n  A --> B\n  B --> C\n  C --> D\n  D -->|very long return transition caption here| A\n  D -->|s1| B\n  C -->|s2| A\n  B --> A\n"
	uniformLong := "flowchart TB\n  A --> B\n  B --> C\n  C --> D\n  D -->|very long return transition caption here| A\n  D -->|very long return transition caption here| B\n  C -->|very long return transition caption here| A\n  B -->|very long return transition caption here| A\n"
	swapped := "flowchart TB\n  A --> B\n  B --> C\n  C --> D\n  B --> A\n  C -->|s2| A\n  D -->|s1| B\n  D -->|very long return transition caption here| A\n"
	mixedLR := "flowchart LR\n  A --> B\n  B --> C\n  C --> D\n  D -->|very long return transition caption here| A\n  D -->|s1| B\n  C -->|s2| A\n  B --> A\n"
	for _, prof := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		sMixed, _ := layoutFlowchartMetrics(t, mixed, prof)
		sUniform, _ := layoutFlowchartMetrics(t, uniformLong, prof)
		if sMixed.Canvas.W >= sUniform.Canvas.W {
			t.Fatalf("profile %v: mixed canvas W=%d not narrower than uniform W=%d", prof, sMixed.Canvas.W, sUniform.Canvas.W)
		}
		layoutFlowchartMetrics(t, swapped, prof)
		sMixedLR, _ := layoutFlowchartMetrics(t, mixedLR, prof)
		sUniformLR, _ := layoutFlowchartMetrics(t, strings.Replace(uniformLong, "flowchart TB", "flowchart LR", 1), prof)
		if sMixedLR.Canvas.H >= sUniformLR.Canvas.H {
			t.Fatalf("profile %v LR: mixed canvas H=%d not shorter than uniform H=%d", prof, sMixedLR.Canvas.H, sUniformLR.Canvas.H)
		}
	}
}

func TestL5ParallelZeroCrossingJogStraightening(t *testing.T) {
	sBundle, mBundle := layoutFlowchartMetrics(t, readCorpusFixture(t, "corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_edges_bundle.mmd"), scene.ProfileVector)
	if mBundle.Crossings != 0 || mBundle.Bends >= 74 || mBundle.SoftCost >= 284 || len(sBundle.Routes) != 17 {
		t.Fatalf("parallel bundle regression: crossings=%d bends=%d cost=%d routes=%d", mBundle.Crossings, mBundle.Bends, mBundle.SoftCost, len(sBundle.Routes))
	}
	sStack, mStack := layoutFlowchartMetrics(t, readCorpusFixture(t, "corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_label_stack.mmd"), scene.ProfileVector)
	if mStack.Crossings != 0 || mStack.Bends >= 62 || mStack.SoftCost >= 256 || len(sStack.Routes) != 12 {
		t.Fatalf("parallel label stack regression: crossings=%d bends=%d cost=%d routes=%d", mStack.Crossings, mStack.Bends, mStack.SoftCost, len(sStack.Routes))
	}
}

func countSwimlaneHeadings(s scene.Scene) int {
	headings := 0
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleGroup {
			continue
		}
		for _, it := range g.Items {
			if txt, ok := it.(*scene.Text); ok && txt.Rect.W > 0 && txt.Rect.H > 0 {
				headings++
			}
		}
	}
	return headings
}
