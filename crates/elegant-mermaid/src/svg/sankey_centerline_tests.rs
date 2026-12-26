#![expect(clippy::expect_used, reason = "fixed contrast fixtures must render")]

use crate::theme::{Colour, Token, contrast, resolve};

#[test]
fn sankey_svg_clips_contrasting_centerline_and_prefixes_clip_ids() {
    let doc =
        crate::parse("sankey\nLeads,Qualified,100\nLeads,Thin,1\nQualified,Paid,60\nThin,Paid,1\n");
    for theme_name in ["elegant-light", "elegant-dark"] {
        let svg = crate::render_svg(
            &doc,
            &crate::SvgOptions {
                layout: crate::LayoutOptions {
                    theme: theme_name.into(),
                    ..Default::default()
                },
                id_prefix: "sankey_".into(),
                ..Default::default()
            },
        )
        .expect("sankey svg");
        assert!(
            svg.contains("<clipPath id='sankey_fc") && svg.contains("clip-path='url(#sankey_fc"),
            "{theme_name}: expected prefixed clipPath and clipped centerline"
        );

        let palette = resolve(theme_name).expect("theme");
        let bg = palette.colour(Token::Background);
        let mut checked = 0;
        for line in svg.lines() {
            let selector = line.split_whitespace().last().unwrap_or(line);
            if let Some(rest) = selector.strip_prefix(".emd-s-series-line-")
                && let Some((_, stroke_part)) = rest.split_once(";stroke:")
            {
                let hex = &stroke_part[..7];
                let col = Colour::parse_hex(hex).expect("hex");
                assert!(
                    contrast(col, bg, 30),
                    "{theme_name}: centerline stroke {hex} must reach 3:1 against canvas"
                );
                checked += 1;
            }
        }
        assert!(checked > 0, "{theme_name}: expected series-line rule");
    }
}

#[test]
fn sankey_svg_fallback_centerline_reaches_three_to_one_on_custom_canvas() {
    let doc = crate::parse("sankey\nA,B,100\nA,C,1\nB,D,60\nC,D,1\n");
    let svg = crate::render_svg(
        &doc,
        &crate::SvgOptions {
            layout: crate::LayoutOptions {
                theme: "elegant-light".into(),
                ..Default::default()
            },
            background: "#60646c".into(),
            ..Default::default()
        },
    )
    .expect("sankey svg");
    let canvas = Colour::parse_hex("#60646c").expect("canvas");
    let clipped = svg
        .lines()
        .find(|line| line.contains("clip-path='url(#fc"))
        .expect("clipped centerline");
    let inline = clipped
        .split("style='stroke:")
        .nth(1)
        .and_then(|rest| rest.get(..7));
    let stroke_hex = inline.unwrap_or_else(|| {
        let class = clipped
            .split("class='emd-s-")
            .nth(1)
            .and_then(|rest| rest.split('\'').next())
            .expect("centerline class");
        let prefix = format!(".emd-s-{class}");
        svg.lines()
            .find(|line| {
                line.split_whitespace()
                    .last()
                    .is_some_and(|selector| selector.starts_with(&prefix))
            })
            .and_then(|line| line.split(";stroke:").nth(1))
            .and_then(|rest| rest.get(..7))
            .expect("centerline stylesheet stroke")
    });
    let stroke = Colour::parse_hex(stroke_hex).expect("stroke");
    assert!(
        contrast(stroke, canvas, 30),
        "centerline stroke {stroke_hex} failed 3:1 against custom canvas"
    );
}
