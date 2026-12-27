package layout

import (
	"math"
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestClassMultiplicitiesStayNearAuthoredEndpoints(t *testing.T) {
	src := "classDiagram\n  direction LR\n  Account \"1\" --> \"0..*\" Invoice : owns\n"
	for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		in, ok := inputSourceProfile(t, []byte(src), profile)
		require.True(t, ok)
		s, _, err := Layout(in)
		require.NoError(t, err)
		valid, err := s.Check()
		require.NoError(t, err)
		require.True(t, valid)

		boxes := map[string]geom.Rect{}
		for _, b := range s.Boxes {
			boxes[b.ID] = b.Rect
		}
		labels := map[string]geom.Rect{}
		for _, l := range s.Labels {
			labels[l.Text] = l.Rect
		}
		require.Contains(t, labels, "owns")
		require.Contains(t, labels, "1")
		require.Contains(t, labels, "0..*")

		distRect := func(a, b geom.Rect) float64 {
			acx := float64(a.X) + float64(a.W)/2
			acy := float64(a.Y) + float64(a.H)/2
			bcx := float64(b.X) + float64(b.W)/2
			bcy := float64(b.Y) + float64(b.H)/2
			return math.Hypot(acx-bcx, acy-bcy)
		}
		require.Less(t, distRect(labels["1"], boxes["Account"]), distRect(labels["1"], boxes["Invoice"]), "profile=%s", profile)
		require.Less(t, distRect(labels["0..*"], boxes["Invoice"]), distRect(labels["0..*"], boxes["Account"]), "profile=%s", profile)

		if profile == scene.ProfileCell {
			out, err := cells.Render(s, cells.Options{})
			require.NoError(t, err)
			require.Zero(t, out.RefusedClusters, "%s", out.Text)
			txt := string(out.Text)
			require.Contains(t, txt, "owns")
			require.Contains(t, txt, "0..*")
		}
	}
}

func requireClassMultiplicityCase(t *testing.T, src string, wants []string, profile scene.Profile) {
	t.Helper()
	in, ok := inputSourceProfile(t, []byte(src), profile)
	require.True(t, ok)
	s, _, err := Layout(in)
	require.NoError(t, err)
	valid, err := s.Check()
	require.NoError(t, err)
	require.True(t, valid, "profile=%s dump=%+v", profile, s.Dump)
	var found []string
	for _, l := range s.Labels {
		found = append(found, l.Text)
	}
	for _, w := range wants {
		require.Contains(t, found, w, "profile=%s", profile)
	}
	if profile != scene.ProfileCell {
		return
	}
	out, err := cells.Render(s, cells.Options{})
	require.NoError(t, err)
	require.Zero(t, out.RefusedClusters, "%s", out.Text)
	for _, w := range wants {
		require.True(t, strings.Contains(string(out.Text), w), "cell missing %q:\n%s", w, out.Text)
	}
}

func TestClassMultiplicitiesCoverOneSidedLoopsParallelReversed(t *testing.T) {
	cases := []struct {
		name  string
		src   string
		wants []string
	}{
		{
			name:  "one-sided",
			src:   "classDiagram\n  A \"1\" --> B\n  B --> \"*\" C\n",
			wants: []string{"1", "*"},
		},
		{
			name:  "loop",
			src:   "classDiagram\n  Node \"1\" --> \"0..*\" Node : parent\n",
			wants: []string{"1", "0..*", "parent"},
		},
		{
			name:  "parallel",
			src:   "classDiagram\n  direction LR\n  User \"1\" --> \"0..*\" Ticket : opens\n  User \"0..1\" --> \"1..*\" Ticket : reviews\n",
			wants: []string{"1", "0..*", "0..1", "1..*", "opens", "reviews"},
		},
		{
			name:  "reversed-rank",
			src:   "classDiagram\n  direction LR\n  First --> Second\n  Second \"1\" --> \"many\" First : back\n",
			wants: []string{"1", "many", "back"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
				requireClassMultiplicityCase(t, tc.src, tc.wants, profile)
			}
		})
	}
}

func TestClassMultiplicityZeroCountControl(t *testing.T) {
	ctrl := "classDiagram\n  A --> B : plain\n"
	inCtrl, ok := inputSourceProfile(t, []byte(ctrl), scene.ProfileVector)
	require.True(t, ok)
	require.False(t, hasAnyClassMult(inCtrl))
	sCtrl, _, err := Layout(inCtrl)
	require.NoError(t, err)
	require.Len(t, sCtrl.Labels, 1)
	require.Equal(t, "e0.label", sCtrl.Labels[0].ID)
}

func TestClassMultiplicityGutterSkipsTallLabels(t *testing.T) {
	s := &scene.Scene{Dump: scene.Dump{
		Canvas: geom.Size{W: 20, H: 40},
		Labels: []scene.Label{{
			ID: "tall", Owner: "e0", Text: "tall",
			Rect: geom.Rect{X: 21, Y: 10, W: 10, H: 8},
		}},
	}}
	chosen, err := chooseClassMultRect(scene.ProfileCell, s,
		geom.Point{X: 0, Y: 10}, geom.Point{X: -1, Y: 10}, "", 2, 1, 1)
	require.NoError(t, err)
	require.Equal(t, geom.Rect{X: 21, Y: 18, W: 2, H: 1}, chosen)
}

func TestClassMultiplicityAdvancedLabelsClearRoutes(t *testing.T) {
	src := "classDiagram\n  class A\n  class B\n  class C\n  class D\n  class Client\n  class IService\n  class Impl\n\n  A *--o B\n  A o--* C\n  A o--o D\n  A *--* C\n  Client --() IService\n  IService ()-- Impl\n\n  A \"1\" -- \"many\" B\n  A \"0..1\" ..> \"1\" C\n\n  Client ..|> IService\n"
	requireClassMultiplicityCase(t, src, []string{"1", "many", "0..1"}, scene.ProfileCell)
	in, ok := inputSourceProfile(t, []byte(src), scene.ProfileVector)
	require.True(t, ok)
	s, _, err := Layout(in)
	require.NoError(t, err)
	valid, err := s.Check()
	require.NoError(t, err)
	require.True(t, valid)
	require.Len(t, s.Routes, 9)
	texts := map[string]int{}
	var mults []scene.Label
	for _, l := range s.Labels {
		if strings.HasSuffix(l.ID, ".start") || strings.HasSuffix(l.ID, ".end") {
			mults = append(mults, l)
			texts[l.Text]++
		}
	}
	require.Equal(t, map[string]int{"1": 2, "many": 1, "0..1": 1}, texts)
	for _, l := range mults {
		x, y := int64(l.Rect.X), int64(l.Rect.Y)
		x1, y1 := x+int64(l.Rect.W), y+int64(l.Rect.H)
		for _, r := range s.Routes {
			for i := 1; i < len(r.Points); i++ {
				a, b := r.Points[i-1], r.Points[i]
				sx0, sx1 := int64(min(a.X, b.X)), int64(max(a.X, b.X))
				sy0, sy1 := int64(min(a.Y, b.Y)), int64(max(a.Y, b.Y))
				require.False(t, sx1 >= x && x1 >= sx0 && sy1 >= y && y1 >= sy0,
					"label %s %q crosses route %s segment %v-%v", l.ID, l.Text, r.ID, a, b)
			}
		}
	}
}
