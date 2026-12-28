# Audited Research Studies & Zero-Float Verifiers

Extensible organization separating core field work from plug-in target domains:
- `core/` — Unified meta-calculus (DPCG operads, Hole-Rotation, `Test LBW`, Ehrhart dilation, literature referee audit)
- `targets/ch/` — All-$q$ Caccetta–Häggkvist
- `targets/es/` — Erdős–Székely small quasi-kernels
- `targets/woodall/` — Woodall dicut–dijoin packing
- `targets/nl/` — Neumann-Lara planar dichromatic & stability
- `targets/tuza/` — Tuza triangle packing–covering
- `targets/snc/` — Seymour's Second Neighborhood Theorem (settled benchmark; zero-blowup real-weighted proof)
- `targets/<next>/` — Add any new conjecture or theorem family directly as a sibling directory

Historical logs: `ROADMAP.md` tracks the active DATG research & formalization roadmap; `LEADS_LEDGER.md` is preserved as the frozen historical archive of the legacy 69-module `LeanCH` corpus & Waves #1–#5 (superseded for live accounting by [`DATG/CATALOG.md`](../DATG/CATALOG.md) and [`treatise/datg.pdf`](../treatise/datg.pdf)).

Every `verify_*.py` script under `studies/` is executed and audited via `python3 tools/audit_zero_float.py studies/` (and all remaining `*.py` scripts are AST-audited in CI with `--ast-only`).
