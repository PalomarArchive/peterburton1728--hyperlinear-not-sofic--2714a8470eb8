#!/usr/bin/env python3
"""Convert the note from its restricted Markdown source to HTML (KaTeX) and to LaTeX.

usage: note_convert.py SOURCE.md OUT.html OUT.tex

Source format: a `# title` line; lines `AUTHOR:`, `DATE:`, `NOTICE:`, `ABSTRACT:`; headings `## `;
paragraphs separated by blank lines; list items `- ` or `N. `; display math between lines `$$`;
inline `$math$`, `**bold**`, `*italic*`, `` `code` ``.
"""
import html, re, sys

src, out_html, out_tex = sys.argv[1:4]
lines = open(src, encoding='utf-8').read().split('\n')

# ---- parse into blocks -------------------------------------------------
blocks = []; meta = {}; title = None
i = 0
while i < len(lines):
    l = lines[i]
    if not l.strip():
        i += 1; continue
    if l.startswith('# '):
        title = l[2:].strip(); i += 1; continue
    m = re.match(r'^(AUTHOR|DATE|NOTICE|ABSTRACT):\s*(.*)$', l)
    if m:
        meta[m.group(1)] = m.group(2).strip(); i += 1; continue
    if l.startswith('## '):
        blocks.append(('h', l[3:].strip())); i += 1; continue
    if l.strip() == '$$':
        j = i + 1; body = []
        while lines[j].strip() != '$$':
            body.append(lines[j]); j += 1
        blocks.append(('math', '\n'.join(body))); i = j + 1; continue
    if re.match(r'^(- |\d+\. )', l):
        kind = 'ul' if l.startswith('- ') else 'ol'
        items = []
        while i < len(lines) and re.match(r'^(- |\d+\. )', lines[i]):
            items.append(re.sub(r'^(- |\d+\. )', '', lines[i])); i += 1
        blocks.append((kind, items)); continue
    para = []
    while i < len(lines) and lines[i].strip() and not lines[i].startswith('## ') and lines[i].strip() != '$$' \
            and not re.match(r'^(- |\d+\. )', lines[i]):
        para.append(lines[i]); i += 1
    blocks.append(('p', ' '.join(para)))

TOKEN = re.compile(r'(\$[^$]+\$|`[^`]+`)')


def inline_html(t):
    out = []
    parts = TOKEN.split(t)
    for n, part in enumerate(parts):
        if part.startswith('$') and part.endswith('$') and len(part) > 1:
            # keep a following punctuation mark on the same line as the formula
            nxt = parts[n + 1] if n + 1 < len(parts) else ''
            mp = re.match(r'^[.,;:)]+', nxt)
            if mp:
                parts[n + 1] = nxt[mp.end():]
                out.append('<span style="white-space:nowrap">' + html.escape(part, quote=False) +
                           html.escape(mp.group(0), quote=False) + '</span>')
            else:
                out.append(html.escape(part, quote=False))
        elif part.startswith('`') and part.endswith('`') and len(part) > 1:
            out.append('<code>' + html.escape(part[1:-1], quote=False) + '</code>')
        else:
            s = html.escape(part, quote=False)
            s = re.sub(r'\*\*([^*]+)\*\*', r'<b>\1</b>', s)
            s = re.sub(r'\*([^*]+)\*', r'<i>\1</i>', s)
            out.append(s)
    return ''.join(out)


def tex_escape(s):
    s = s.replace('\\', r'\textbackslash{}')
    for ch in '&%#_{}':
        s = s.replace(ch, '\\' + ch)
    s = s.replace('~', r'\textasciitilde{}').replace('^', r'\textasciicircum{}')
    s = re.sub(r'"([^"]*)"', r"``\1''", s)
    return s


def inline_tex(t):
    out = []
    for part in TOKEN.split(t):
        if part.startswith('$') and part.endswith('$') and len(part) > 1:
            out.append(part)
        elif part.startswith('`') and part.endswith('`') and len(part) > 1:
            out.append(r'\texttt{' + tex_escape(part[1:-1]).replace('/', r'/\allowbreak{}').replace('.', r'.\allowbreak{}') + '}')
        else:
            s = tex_escape(part)
            s = re.sub(r'\*\*([^*]+)\*\*', r'\\textbf{\1}', s)
            s = re.sub(r'\*([^*]+)\*', r'\\emph{\1}', s)
            out.append(s)
    return ''.join(out)


# ---- HTML ----------------------------------------------------------------
H = []
H.append('''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<title>%s</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"></script>
<script>
document.addEventListener("DOMContentLoaded", function () {
  renderMathInElement(document.body, {delimiters: [
    {left: "$$", right: "$$", display: true}, {left: "$", right: "$", display: false}], throwOnError: true});
});
</script>
<style>
@page { size: Letter; margin: 0.95in 1.05in; }
body { font-family: KaTeX_Main, "Times New Roman", serif; font-size: 11pt; line-height: 1.38; color: #000; }
h1 { font-size: 19pt; text-align: center; margin: 0 0 6pt 0; font-weight: bold; }
.author, .date { text-align: center; margin: 2pt 0; }
.notice { border: 0.6pt solid #555; padding: 6pt 9pt; margin: 12pt 0; font-size: 9.6pt; }
.abstract { margin: 10pt 0.45in 14pt 0.45in; font-size: 10pt; }
h2 { font-size: 13.5pt; margin: 16pt 0 5pt 0; break-after: avoid; }
p { margin: 0 0 6.5pt 0; text-align: justify; hyphens: auto; }
ul, ol { margin: 0 0 6.5pt 0; padding-left: 1.5em; }
li { margin-bottom: 2.5pt; text-align: justify; }
code { font-family: KaTeX_Typewriter, Menlo, monospace; font-size: 9.6pt; overflow-wrap: anywhere; }
.katex { font-size: 1em; }
.katex-display { margin: 7pt 0; }
.refs li { font-size: 10pt; text-align: left; }
</style></head><body>
''' % html.escape(title))
H.append('<h1>%s</h1>' % inline_html(title))
H.append('<div class="author">%s</div>' % inline_html(meta['AUTHOR']))
H.append('<div class="date">%s</div>' % inline_html(meta['DATE']))
H.append('<div class="notice">%s</div>' % inline_html(meta['NOTICE']))
H.append('<div class="abstract"><b>Abstract.</b> %s</div>' % inline_html(meta['ABSTRACT']))
in_refs = False
for kind, val in blocks:
    if kind == 'h':
        in_refs = val.lower().startswith('references')
        H.append('<h2>%s</h2>' % inline_html(val))
    elif kind == 'p':
        H.append('<p>%s</p>' % inline_html(val))
    elif kind == 'math':
        H.append('<p>$$%s$$</p>' % html.escape(val, quote=False))
    else:
        cls = ' class="refs"' if in_refs else ''
        H.append('<%s%s>' % (kind, cls) + ''.join('<li>%s</li>' % inline_html(x) for x in val) + '</%s>' % kind)
H.append('</body></html>\n')
open(out_html, 'w', encoding='utf-8').write('\n'.join(H))

# ---- LaTeX ---------------------------------------------------------------
T = []
T.append(r'''% This file was generated from hyperlinear-not-sofic.md by note_convert.py.
% It has NOT been compiled: the machine on which it was written has no TeX installation.
% The PDF of the note was typeset from the same source with KaTeX.
\documentclass[11pt]{article}
\usepackage[letterpaper,hmargin=1.05in,vmargin=0.95in]{geometry}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\usepackage{microtype}
\setlength{\parindent}{0pt}
\setlength{\parskip}{6pt}
\begin{document}
''')
T.append(r'\begin{center}{\LARGE\bfseries %s}\\[8pt] %s\\[3pt] %s\end{center}' %
         (inline_tex(title), inline_tex(meta['AUTHOR']), inline_tex(meta['DATE'])))
T.append('\n\\medskip\\noindent\\fbox{\\parbox{0.97\\linewidth}{\\small %s}}\n' % inline_tex(meta['NOTICE']))
T.append('\\begin{quote}\\small\\textbf{Abstract.} %s\\end{quote}\n' % inline_tex(meta['ABSTRACT']))
for kind, val in blocks:
    if kind == 'h':
        T.append('\\section*{%s}\n' % inline_tex(val))
    elif kind == 'p':
        T.append(inline_tex(val) + '\n')
    elif kind == 'math':
        T.append('\\[\n%s\n\\]\n' % val)
    else:
        env = 'itemize' if kind == 'ul' else 'enumerate'
        T.append('\\begin{%s}\n' % env + ''.join('\\item{} %s\n' % inline_tex(x) for x in val) + '\\end{%s}\n' % env)
T.append('\\end{document}\n')
open(out_tex, 'w', encoding='utf-8').write('\n'.join(T))
print('blocks:', len(blocks), '| html bytes:', len('\n'.join(H)), '| tex bytes:', len('\n'.join(T)))
