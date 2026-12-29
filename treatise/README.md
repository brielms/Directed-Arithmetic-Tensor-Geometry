# Universal DATG Treatise (`treatise/`)

An expository `amsart` monograph presenting the Directed Arithmetic Tensor Geometry framework in one continuous volume.

- **[`datg.pdf`](datg.pdf)** — Compiled PDF (`314` pages, zero LaTeX errors or undefined references).
- **[`datg.tex`](datg.tex)** — Master LaTeX entry point (compatible with both `tectonic` and `pdflatex`).
- **`sections/`** — Modular chapter sources (Parts I–IX, appendices, and bibliography).

> **Note on coverage:** `datg.pdf` reflects an earlier **28-module** snapshot of `DATG/Core/` across six target problems. Newer Lean formalizations (bringing the library to 48 core modules and adding Bermond–Thomassen as a seventh target domain) are documented in the root [`README.md`](../README.md) and [`DATG/CATALOG.md`](../DATG/CATALOG.md). For self-contained journal-length articles on individual results, see [`papers/README.md`](../papers/README.md).

---

## Building Locally

```bash
cd treatise
tectonic --print datg.tex
```

With `pdflatex`, run up to three passes until cross-references stabilize:

```bash
cd treatise
pdflatex -interaction=nonstopmode -halt-on-error datg.tex
pdflatex -interaction=nonstopmode -halt-on-error datg.tex
pdflatex -interaction=nonstopmode -halt-on-error datg.tex
```

To build all PDFs (treatise + all six standalone papers) via GitHub Actions:

```bash
gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false
```
