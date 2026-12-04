use super::decode_entities;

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
    ];
    for (input, want) in cases {
        assert_eq!(decode_entities(input), want, "input {input:?}");
    }
}
