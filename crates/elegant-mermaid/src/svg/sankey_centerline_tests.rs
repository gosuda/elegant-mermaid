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
            if let Some(rest) = line.strip_prefix(".emd-s-series-line-")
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
