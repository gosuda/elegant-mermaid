#![expect(clippy::expect_used, reason = "fixed contrast fixtures must render")]

use crate::geom::{Point, Size};
use crate::scene::{
    Dump, DumpOptions, Group, GroupRole, Item, PathCommand, PathItem, Scene, Shape, ShapeStyle,
    Width,
};
use crate::theme::{Colour, Token, contrast, resolve};

use super::{PngOptions, rgba};

fn thin_ribbon_scene() -> Scene {
    let width = 64;
    let mut shape = Shape::plain(ShapeStyle::SeriesFlow).with_series(0);
    shape.width = Width::Units(width);
    let ribbon = Item::Path(PathItem {
        shape,
        commands: vec![
            PathCommand::Move(Point { x: 640, y: 1280 }),
            PathCommand::Curve {
                c1: Point { x: 1920, y: 1280 },
                c2: Point { x: 1920, y: 1280 },
                to: Point { x: 3200, y: 1280 },
            },
            PathCommand::Line(Point {
                x: 3200,
                y: 1280 + width,
            }),
            PathCommand::Curve {
                c1: Point {
                    x: 1920,
                    y: 1280 + width,
                },
                c2: Point {
                    x: 1920,
                    y: 1280 + width,
                },
                to: Point {
                    x: 640,
                    y: 1280 + width,
                },
            },
            PathCommand::Close,
        ],
    });
    Scene::new(
        Size { w: 3840, h: 2560 },
        Dump::new("sankey", DumpOptions::default()),
        vec![Group::new(GroupRole::Edge, "l0").with_items(vec![ribbon])],
    )
}

#[test]
fn sankey_thin_ribbon_reaches_three_to_one_contrast_without_widening() {
    let scene = thin_ribbon_scene();
    let opts = PngOptions {
        scale: 1,
        background: String::new(),
    };
    for theme_name in ["elegant-light", "elegant-dark"] {
        let img = rgba(&scene, &opts, theme_name).expect("sankey rgba");
        let pixel_at = |x: u32, y: u32| -> Colour {
            let idx = ((y * img.width + x) * 4) as usize;
            Colour {
                r: img.pixels[idx],
                g: img.pixels[idx + 1],
                b: img.pixels[idx + 2],
            }
        };
        let palette = resolve(theme_name).expect("theme");
        let bg = palette.colour(Token::Background);
        let center = pixel_at(30, 20);
        assert!(
            contrast(center, bg, 30),
            "{theme_name}: thin Sankey ribbon center pixel failed 3:1 against canvas"
        );
        let bg_pixel = pixel_at(0, 0);
        assert_eq!(pixel_at(30, 18), bg_pixel);
        assert_eq!(pixel_at(30, 22), bg_pixel);
        assert_eq!(pixel_at(8, 20), bg_pixel);
        assert_eq!(pixel_at(52, 20), bg_pixel);
    }
}

#[test]
fn sankey_fallback_centerline_reaches_three_to_one_on_custom_canvas() {
    let img = rgba(
        &thin_ribbon_scene(),
        &PngOptions {
            scale: 1,
            background: "#60646c".into(),
        },
        "elegant-light",
    )
    .expect("sankey rgba");
    let idx = ((20 * img.width + 30) * 4) as usize;
    let center = Colour {
        r: img.pixels[idx],
        g: img.pixels[idx + 1],
        b: img.pixels[idx + 2],
    };
    let canvas = Colour::parse_hex("#60646c").expect("canvas");
    assert!(
        contrast(center, canvas, 30),
        "custom canvas center pixel failed 3:1"
    );
}
