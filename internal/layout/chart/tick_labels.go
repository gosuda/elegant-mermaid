package chart

import (
	"cmp"
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
)

type tickSelection struct {
	rects    []geom.Rect
	shown    []bool
	blockers []geom.Rect
}

func (s tickSelection) selectAxis(axis geom.Axis, indices []int) error {
	keep := indices[:0]
	for _, i := range indices {
		if !s.shown[i] {
			continue
		}
		ok, err := s.eligible(s.rects[i])
		if err != nil {
			return err
		}
		s.shown[i] = ok
		if ok {
			keep = append(keep, i)
		}
	}
	if len(keep) > 1 {
		s.space(axis, keep)
	}
	return nil
}

func (s tickSelection) eligible(r geom.Rect) (bool, error) {
	for _, title := range s.blockers {
		if overlaps, err := geom.Intersects(r, title); err != nil || overlaps {
			return false, err
		}
	}
	return r.W > 0 && r.H > 0, nil
}

func (s tickSelection) space(axis geom.Axis, indices []int) {
	span := func(i int) (int64, int64) {
		r := s.rects[i]
		if axis == geom.AxisY {
			return int64(r.Y), int64(r.Y) + int64(r.H)
		}
		return int64(r.X), int64(r.X) + int64(r.W)
	}
	slices.SortFunc(indices, func(i, j int) int {
		a, b := span(i)
		c, d := span(j)
		return cmp.Or(cmp.Compare(a+b, c+d), cmp.Compare(i, j))
	})
	var gap int64
	if axis == geom.AxisX {
		gap = 4 * 64
	}
	_, end := span(indices[0])
	limit, _ := span(indices[len(indices)-1])
	reserve := end+gap <= limit
	if reserve {
		indices = indices[:len(indices)-1]
	}
	for _, i := range indices[1:] {
		a, b := span(i)
		if a < end+gap || (reserve && b+gap > limit) {
			s.shown[i] = false
		} else {
			end = b
		}
	}
}
