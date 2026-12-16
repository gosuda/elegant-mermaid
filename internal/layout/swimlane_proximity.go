package layout

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

type captionSearch struct {
	scene *scene.Scene
	label *scene.Label
	owner *scene.Route
	gap   int32
	best  geom.Rect
	cost  int64
}

func improveLaneLabels(s *scene.Scene, slot int64) error {
	if s.Options.Profile != scene.ProfileVector {
		return nil
	}
	gap, err := laneNarrow(max(1, slot/3))
	if err != nil {
		return err
	}
	for i := range s.Labels {
		label := &s.Labels[i]
		if label.Rect.W <= 0 || label.Rect.H <= 0 {
			continue
		}
		owner := slices.IndexFunc(s.Routes, func(r scene.Route) bool { return r.ID == label.Owner })
		if owner < 0 {
			continue
		}
		search := captionSearch{scene: s, label: label, owner: &s.Routes[owner], gap: gap}
		search.place()
	}
	return nil
}

func (c *captionSearch) place() {
	before := c.label.Rect
	if !laneRouteClear(c.owner.Points, before, int64(c.gap)+1) {
		return
	}
	for i := 1; i < len(c.owner.Points); i++ {
		c.segment(c.owner.Points[i-1], c.owner.Points[i])
	}
	if c.cost != 0 {
		c.label.Rect = c.best
		moveCaption(c.scene, labelRelocation{owner: c.owner.ID, before: before, after: c.best})
	}
}

func (c *captionSearch) segment(a, b geom.Point) {
	along, cross := laneAxisX, laneAxisY
	if a.X == b.X {
		along, cross = cross, along
	} else if a.Y != b.Y {
		return
	}
	gap := int64(c.gap)
	start, end := int64(*along.point(&a)), int64(*along.point(&b))
	lo := min(start, end) + gap
	hi := max(start, end) - gap - int64(*along.length(&c.label.Rect))
	if hi < lo {
		return
	}
	origin := int64(*along.start(&c.label.Rect))
	line := int64(*cross.point(&a))
	clamped := min(hi, max(lo, origin))
	for i, pos := range [...]int64{clamped, lo + (hi-lo)/2} {
		if i > 0 && pos == clamped {
			continue
		}
		for _, side := range [...]int64{line + gap, line - gap - int64(*cross.length(&c.label.Rect))} {
			c.consider(along.withCoordinates(pos, side))
		}
	}
}

func (axis laneAxis) withCoordinates(along, cross int64) (int64, int64) {
	if axis == laneAxisY {
		return cross, along
	}
	return along, cross
}

func (c *captionSearch) consider(x, y int64) {
	r := c.label.Rect
	cost := abs64(x-int64(r.X)) + abs64(y-int64(r.Y))
	if c.cost != 0 && cost >= c.cost {
		return
	}
	gap := int64(c.gap)
	if x < gap || y < gap || x+int64(r.W)+gap > int64(c.scene.Canvas.W) || y+int64(r.H)+gap > int64(c.scene.Canvas.H) {
		return
	}
	r.X, r.Y = int32(x), int32(y)
	padded, err := geom.Inflate(r, c.gap)
	if err == nil && c.unoccupied(padded) && c.clearOfWires(r) {
		c.best, c.cost = r, cost
	}
}

func (c *captionSearch) unoccupied(padded geom.Rect) bool {
	if !captionClearsBoxes(c.scene.Boxes, padded) {
		return false
	}
	for i := range c.scene.Labels {
		other := &c.scene.Labels[i]
		if other != c.label && meetsInterior(other.Rect, padded) {
			return false
		}
	}
	return laneTitlesClear(c.scene.Groups, padded)
}

func captionClearsBoxes(boxes []scene.Box, padded geom.Rect) bool {
	for i := range boxes {
		box := &boxes[i]
		if !meetsInterior(box.Rect, padded) {
			continue
		}
		if box.Role != scene.RoleGroup || box.Exclusive {
			return false
		}
		if inside, err := geom.Contains(box.Rect, padded); err != nil || !inside {
			return false
		}
	}
	return true
}

func laneTitlesClear(groups []*scene.Group, rect geom.Rect) bool {
	for _, group := range groups {
		if group.Role != scene.GroupRoleGroup {
			continue
		}
		for _, item := range group.Items {
			if text, ok := item.(*scene.Text); ok && meetsInterior(text.Rect, rect) {
				return false
			}
		}
	}
	return true
}

func (c *captionSearch) clearOfWires(rect geom.Rect) bool {
	for i := range c.scene.Routes {
		route := &c.scene.Routes[i]
		need := int64(c.gap)
		if route != c.owner {
			need *= 2
		}
		if !laneRouteClear(route.Points, rect, need) {
			return false
		}
	}
	return true
}

func laneRouteClear(points []geom.Point, rect geom.Rect, need int64) bool {
	right := int64(rect.X) + int64(rect.W)
	bottom := int64(rect.Y) + int64(rect.H)
	for i := 1; i < len(points); i++ {
		a, b := points[i-1], points[i]
		if a == b {
			continue
		}
		gap := max(int64(min(a.X, b.X))-right, int64(rect.X)-int64(max(a.X, b.X)),
			int64(min(a.Y, b.Y))-bottom, int64(rect.Y)-int64(max(a.Y, b.Y)))
		if gap < need {
			return false
		}
	}
	return true
}
