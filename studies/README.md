# Audited Research Studies & Zero-Float Verifiers

Extensible organization separating core field work from plug-in target domains:
- `core/` — Unified meta-calculus (DPCG operads, Hole-Rotation, `Test LBW`, Ehrhart dilation)
- `targets/ch/` — All-$q$ Caccetta–Häggkvist
- `targets/es/` — Erdős–Székely small quasi-kernels
- `targets/woodall/` — Woodall dicut–dijoin packing
- `targets/nl/` — Neumann-Lara planar dichromatic & stability
- `targets/tuza/` — Tuza triangle packing–covering
- `targets/<next>/` — Add any new conjecture or theorem family directly as a sibling directory

Every `verify_*.py` script under `studies/` is audited via `python3 tools/audit_zero_float.py studies/`.
