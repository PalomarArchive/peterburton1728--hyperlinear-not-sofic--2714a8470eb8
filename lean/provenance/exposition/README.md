# Sources of the expository note

`../../../hyperlinear-not-sofic.pdf` is the note. It was written by Claude Fable 5.2
(Anthropic) from the Lean development and has not been checked by a human.

- `hyperlinear-not-sofic.md`: the source, in a restricted Markdown with LaTeX formulas.
- `note_convert.py`: converts the source to HTML and to LaTeX.
- `hyperlinear-not-sofic.html`: the HTML, typeset with KaTeX 0.16.11. The PDF is this page
  printed with headless Chrome.
- `hyperlinear-not-sofic.tex`: the LaTeX version of the same text. It has not been
  compiled: the machine on which the note was written has no TeX installation.

```sh
python3 note_convert.py hyperlinear-not-sofic.md hyperlinear-not-sofic.html hyperlinear-not-sofic.tex
```
