use super::{decode_entities, plain_text};

#[test]
fn decode_entities_cases() {
    let cases = [
        ("say #quot;hi#quot; #amp;", "say \"hi\" &"),
        ("#35; #9829; #0035;", "# \u{2665} #"),
        ("&quot;x&quot; &amp; &lt;b&gt; &nbsp;", "\"x\" & <b> \u{a0}"),
        ("&#35; &#9829; &#0035;", "# \u{2665} #"),
        ("&#x2665; &#X23; &#x00e9;", "\u{2665} # \u{e9}"),
        (
            "#NotEqualTilde; &NotEqualTilde;",
            "\u{2242}\u{338} \u{2242}\u{338}",
        ),
        (
            "#foo; &foo; #a_b; #fff; #x23;",
            "#foo; &foo; #a_b; #fff; #x23;",
        ),
        (
            "#0; &#0; &#55296; &#x110000; #99999999999;",
            "#0; &#0; &#55296; &#x110000; #99999999999;",
        ),
        ("#quot &quot &#35 &#x23 #35", "#quot &quot &#35 &#x23 #35"),
        ("#; &; &#; &#x; &#X;", "#; &; &#; &#x; &#X;"),
        ("&#xZZ; &#3a;", "&#xZZ; &#3a;"),
        (
            "#35;quot; &amp;quot; #38;#35; &#35;35;",
            "#quot; &quot; &# #35;",
        ),
        ("&#quot; &#foo;", "&\" &#foo;"),
        (r"\#quot; a\&amp; \\#35;", r#"\" a\& \\#"#),
        ("A & B #1 R&D;", "A & B #1 R&D;"),
        (
            "#42;b#42; &#95;i&#95;",
            "\u{fdd0}*b\u{fdd0}* \u{fdd0}_i\u{fdd0}_",
        ),
        ("#36;#36;x#36;#36;", "\u{fdd0}$\u{fdd0}$x\u{fdd0}$\u{fdd0}$"),
        (
            "&lt;br&gt;x &lt;br/>y #lt;BR />z",
            "\u{fdd0}<br>x \u{fdd0}<br/>y \u{fdd0}<BR />z",
        ),
        (
            "A<br&gt;B A<&#98;r>B A<#98;r>B A<b&#114;/>B A<br &#47;>B A<BR#62;B",
            "A\u{fdd0}<br>B A\u{fdd0}<br>B A\u{fdd0}<br>B A\u{fdd0}<br/>B A\u{fdd0}<br />B A\u{fdd0}<BR>B",
        ),
        ("#42;<br>&amp;<br/>", "\u{fdd0}*<br>&<br/>"),
        ("$#36;x$$ *#42;y**", "$\u{fdd0}$x$$ *\u{fdd0}*y**"),
        (
            "&lt;b&gt; &lt;&lt;interface&gt;&gt; &lt;",
            "<b> <<interface>> <",
        ),
        (r"#92;*s* \*", "\u{fdd0}\\*s* \\*"),
        ("a\u{fdd0}b #64976;", "a\u{fdd0}\u{fdd0}b \u{fdd0}\u{fdd0}"),
    ];
    for (input, want) in cases {
        assert_eq!(decode_entities(input), want, "input {input:?}");
    }
}

#[test]
fn plain_text_drops_marks() {
    assert_eq!(
        plain_text(&decode_entities("#42;b#42; &lt;br&gt;x \u{fdd0} end")),
        "*b* <br>x \u{fdd0} end"
    );
    assert_eq!(plain_text("plain"), "plain");
    assert_eq!(plain_text("x\u{fdd0}"), "x");
}
