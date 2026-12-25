use crate::geom::{Align, Point, Rect};
use crate::scene::{
    Group, GroupRole, Item, PolylineItem, RectItem, RoundRectItem, Run, Shape, ShapeStyle,
    TextItem, TextRole, TextStyle,
};

use super::{Token, resolve};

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
    let group = Group::new(GroupRole::Group, "branch-0")
        .with_items(vec![lane, card, label, outside]);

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
            theme: "elegant-light".into(),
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
            theme: "nord".into(),
            ..Default::default()
        },
    )
    .expect("nord svg");
    assert!(
        nord_svg.contains("emd-s-plate"),
        "Nord gitGraph branch 0 should emit a contrast plate before the label"
    );
}
