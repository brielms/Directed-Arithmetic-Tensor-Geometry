# Research Studies & Exact-Rational Verifiers (`studies/`)

This directory holds working mathematical reports (`report.md`) and standalone exact-rational Python verification scripts (`verify_*.py`) produced during proof discovery and counterexample search, before results are formalized in Lean 4.35.

## Directory Structure

- `core/` — Cross-cutting general methods (minimax, discharging, profile automata, nibble/rounding, literature audits)
- `targets/ch/` — Caccetta–Häggkvist conjecture
- `targets/tuza/` — Tuza's triangle packing–covering conjecture (oriented and undirected)
- `targets/es/` — Erdős–Székely small quasi-kernel conjecture
- `targets/nl/` — Neumann–Lara dichromatic conjecture
- `targets/woodall/` — Woodall's dicut–dijoin packing conjecture
- `targets/snc/` — Seymour's second neighborhood and Sullivan's conjectures
- `targets/bt/` — Bermond–Thomassen conjecture

Historical planning documents (`ROADMAP.md`, `LEADS_LEDGER.md`) are kept here for archival reference; for the current verified theorem inventory, see [`DATG/CATALOG.md`](../DATG/CATALOG.md).

---

## Exact-Rational Audit Policy

Every Python script under `studies/` uses only Python's standard library with exact `int` and `fractions.Fraction` arithmetic — **no floating-point literals, no raw `/` divisions, and no numerical solver tolerances**.

Run the full AST audit and replay every `verify_*.py` suite from the repository root:

```bash
python3 -u -B -W error tools/audit_zero_float.py studies/
```
