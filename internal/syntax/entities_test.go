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
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			require.Equal(t, c.want, DecodeEntities(c.in))
		})
	}
}
