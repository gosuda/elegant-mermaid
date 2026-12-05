package syntax

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestDecodeEntities(t *testing.T) {
	cases := []struct{ name, in, want string }{
		{"mermaid named", "say #quot;hi#quot; #amp;", "say \"hi\" &"},
		{"mermaid decimal", "#35; #9829; #0035;", "# \u2665 #"},
		{"html named", "&quot;x&quot; &amp; &lt;b&gt; &nbsp;", "\"x\" & <b> \u00a0"},
		{"html decimal", "&#35; &#9829; &#0035;", "# \u2665 #"},
		{"html hex", "&#x2665; &#X23; &#x00e9;", "\u2665 # \u00e9"},
		{"several code points", "#NotEqualTilde; &NotEqualTilde;", "\u2242\u0338 \u2242\u0338"},
		{"unknown name", "#foo; &foo; #a_b; #fff; #x23;", "#foo; &foo; #a_b; #fff; #x23;"},
		{"no scalar", "#0; &#0; &#55296; &#x110000; #99999999999;", "#0; &#0; &#55296; &#x110000; #99999999999;"},
		{"missing semicolon", "#quot &quot &#35 &#x23 #35", "#quot &quot &#35 &#x23 #35"},
		{"empty body", "#; &; &#; &#x; &#X;", "#; &; &#; &#x; &#X;"},
		{"bad digits", "&#xZZ; &#3a;", "&#xZZ; &#3a;"},
		{"decoded text is not read again", "#35;quot; &amp;quot; #38;#35; &#35;35;", "#quot; &quot; &# #35;"},
		{"ampersand before mermaid code", "&#quot; &#foo;", "&\" &#foo;"},
		{"backslash stays", `\#quot; a\&amp; \\#35;`, `\" a\& \\#`},
		{"plain text", "A & B #1 R&D;", "A & B #1 R&D;"},
		{"decoded emphasis is marked", "#42;b#42; &#95;i&#95;", "\ufdd0*b\ufdd0* \ufdd0_i\ufdd0_"},
		{"decoded math is marked", "#36;#36;x#36;#36;", "\ufdd0$\ufdd0$x\ufdd0$\ufdd0$"},
		{"decoded break tag is marked", "&lt;br&gt;x &lt;br/>y #lt;BR />z", "\ufdd0<br>x \ufdd0<br/>y \ufdd0<BR />z"},
		{"break tag that holds a decoded character is marked", "A<br&gt;B A<&#98;r>B A<#98;r>B A<b&#114;/>B A<br &#47;>B A<BR#62;B", "A\ufdd0<br>B A\ufdd0<br>B A\ufdd0<br>B A\ufdd0<br/>B A\ufdd0<br />B A\ufdd0<BR>B"},
		{"source break tag beside decoded text is not marked", "#42;<br>&amp;<br/>", "\ufdd0*<br>&<br/>"},
		{"two-character syntax with a decoded half is marked", "$#36;x$$ *#42;y**", "$\ufdd0$x$$ *\ufdd0*y**"},
		{"other decoded less-than is not marked", "&lt;b&gt; &lt;&lt;interface&gt;&gt; &lt;", "<b> <<interface>> <"},
		{"decoded backslash is marked", `#92;*s* \*`, "\ufdd0\\*s* \\*"},
		{"marks are marked", "a\ufdd0b #64976;", "a\ufdd0\ufdd0b \ufdd0\ufdd0"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			require.Equal(t, c.want, DecodeEntities(c.in))
		})
	}
}

func TestPlainTextDropsMarks(t *testing.T) {
	require.Equal(t, "*b* <br>x \ufdd0 end", PlainText(DecodeEntities("#42;b#42; &lt;br&gt;x \ufdd0 end")))
	require.Equal(t, "plain", PlainText("plain"))
	require.Equal(t, "x", PlainText("x\ufdd0"))
}
