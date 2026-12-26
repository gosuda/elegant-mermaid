#![expect(clippy::expect_used, reason = "fixed contrast fixtures must render")]

use crate::geom::{Point, Rect};
use crate::scene::{
    Align, Group, GroupRole, Item, PathCommand, PathItem, PolylineItem, RectItem, RoundRectItem,
    Run, Shape, ShapeStyle, TextItem, TextRole, TextStyle, Width,
};

use super::{Colour, Token, contrast, resolve};

fn label_item(rect: Rect, text: &str) -> Item {
    Item::Text(TextItem {
        rect,
        role: TextRole::Label,
        size: 14,
        align: Align::Middle,
        style: TextStyle::Text,
        series: 0,
        lines: vec![vec![Run {
            text: text.to_owned(),
            bold: false,
            italic: false,
        }]],
    })
}

fn centerline_ribbon(series: u8, width: i32) -> Item {
    let mut shape = Shape::plain(ShapeStyle::SeriesFlow).with_series(series);
    shape.width = Width::Units(width);
    Item::Path(PathItem {
        shape,
        commands: vec![
            PathCommand::Move(Point { x: 640, y: 1000 }),
            PathCommand::Curve {
                c1: Point { x: 3200, y: 1000 },
                c2: Point { x: 3200, y: 2000 },
                to: Point { x: 5760, y: 2000 },
            },
            PathCommand::Line(Point {
                x: 5760,
                y: 2000 + width,
            }),
            PathCommand::Curve {
                c1: Point {
                    x: 3200,
                    y: 2000 + width,
                },
                c2: Point {
                    x: 3200,
                    y: 1000 + width,
                },
                to: Point {
                    x: 640,
                    y: 1000 + width,
                },
            },
            PathCommand::Close,
        ],
    })
}

#[test]
fn flow_centerline_fallback_uses_actual_canvas_contrast() {
    let dark = resolve("elegant-dark").expect("dark");
    let canvas = Colour::parse_hex("#a0a0a0").expect("canvas");
    let center = dark
        .flow_centerline(&centerline_ribbon(0, 65), canvas)
        .expect("fallback centerline");
    assert!(
        contrast(center.stroke, canvas, 30),
        "fallback stroke failed 3:1 against canvas"
    );
}

#[test]
fn tint_plate_finds_branch_card_after_leading_line() {
    let lane = Item::Polyline(PolylineItem {
        shape: Shape::plain(ShapeStyle::SeriesLine).with_series(0),
        points: vec![Point { x: 1280, y: 2560 }, Point { x: 12800, y: 2560 }],
        corner: 0,
    });
    let card = Item::RoundRect(RoundRectItem {
        shape: Shape::plain(ShapeStyle::SeriesTint).with_series(0),
        rect: Rect {
            x: 640,
            y: 640,
            w: 5120,
            h: 1920,
        },
        r: 256,
    });
    let label_rect = Rect {
        x: 1280,
        y: 960,
        w: 3840,
        h: 1280,
    };
    let label = label_item(label_rect, "main");
    let outside = label_item(
        Rect {
            x: 7680,
            y: 960,
            w: 2560,
            h: 1280,
        },
        "commit",
    );
    let group =
        Group::new(GroupRole::Group, "branch-0").with_items(vec![lane, card, label, outside]);

    let nord = resolve("nord").expect("nord resolves");
    let nord_bg = nord.colour(Token::Background);
    let plate = nord.tint_plate(&group, &group.items[2], nord_bg);
    assert_eq!(
        plate,
        Some(Item::Rect(RectItem {
            shape: Shape::plain(ShapeStyle::Plate),
            rect: label_rect,
        }))
    );
    assert_eq!(nord.tint_plate(&group, &group.items[3], nord_bg), None);

    let light = resolve("elegant-light").expect("elegant-light resolves");
    let light_bg = light.colour(Token::Background);
    assert_eq!(light.tint_plate(&group, &group.items[2], light_bg), None);
}

#[test]
fn tint_plate_renders_for_gitgraph_release_history_in_nord_without_changing_light_control() {
    let source = "gitGraph\n  commit id: \"init\"\n  branch develop\n  checkout develop\n  commit id: \"feat\"\n";
    let doc = crate::parse(source);
    let light_svg = crate::render_svg(
        &doc,
        &crate::SvgOptions {
            layout: crate::LayoutOptions {
                theme: "elegant-light".into(),
                ..Default::default()
            },
            ..Default::default()
        },
    )
    .expect("light svg");
    assert!(
        !light_svg.contains("emd-s-plate"),
        "elegant-light gitGraph control should not emit a contrast plate"
    );

    let nord_svg = crate::render_svg(
        &doc,
        &crate::SvgOptions {
            layout: crate::LayoutOptions {
                theme: "nord".into(),
                ..Default::default()
            },
            ..Default::default()
        },
    )
    .expect("nord svg");
    assert!(
        nord_svg.contains("emd-s-plate"),
        "Nord gitGraph branch 0 should emit a contrast plate before the label"
    );
}

#[test]
fn flow_centerline_covers_faint_ribbons_in_light_and_dark_themes() {
    let ribbon_for = |series: u8, width: i32| {
        let mut shape = Shape::plain(ShapeStyle::SeriesFlow).with_series(series);
        shape.width = Width::Units(width);
        Item::Path(PathItem {
            shape,
            commands: vec![
                PathCommand::Move(Point { x: 640, y: 1000 }),
                PathCommand::Curve {
                    c1: Point { x: 3200, y: 1000 },
                    c2: Point { x: 3200, y: 2000 },
                    to: Point { x: 5760, y: 2000 },
                },
                PathCommand::Line(Point {
                    x: 5760,
                    y: 2000 + width,
                }),
                PathCommand::Curve {
                    c1: Point {
                        x: 3200,
                        y: 2000 + width,
                    },
                    c2: Point {
                        x: 3200,
                        y: 1000 + width,
                    },
                    to: Point {
                        x: 640,
                        y: 1000 + width,
                    },
                },
                PathCommand::Close,
            ],
        })
    };

    let light = resolve("elegant-light").expect("light");
    let light_bg = light.colour(Token::Background);
    for s in 0..12u8 {
        assert!(
            light
                .flow_centerline(&ribbon_for(s, 65), light_bg)
                .is_some()
        );
        let ink = light.colour(light.stroke(Token::ALL[Token::Series0 as usize + usize::from(s)]));
        assert!(contrast(ink, light_bg, 30));
    }

    let dark = resolve("elegant-dark").expect("dark");
    let dark_bg = dark.colour(Token::Background);
    let count = (0..12u8)
        .filter(|&s| dark.flow_centerline(&ribbon_for(s, 64), dark_bg).is_some())
        .count();
    assert_eq!(count, 11);
    assert!(light.flow_centerline(&ribbon_for(0, 0), light_bg).is_none());
}
