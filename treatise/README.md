# Universal DATG Treatise (`Directed Arithmetic Tensor Geometry`)

- `datg.tex` — Master LaTeX entry point (`amsart`, TikZ)
- `sections/` — Modular chapter/part `.tex` files (`Parts I–VII` + appendices & references; extensible with new `\datgpart` entries as new targets are added)
- `datg.pdf` — Current compiled PDF snapshot (`270` pp baseline from `lean-ch`, ready for Wave #1–#2 multi-target elevation)

### Local Build
```bash
cd treatise
pdflatex -interaction=nonstopmode -halt-on-error datg.tex
pdflatex -interaction=nonstopmode -halt-on-error datg.tex
```
Or invoke on demand via GitHub Actions: `gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false`.
