#!/usr/bin/env python3
"""Pure-stdlib AST zero-float & runtime auditor for DATG verify_*.py scripts.

Enforces:
  1. Standard-library-only imports (zero third-party/numerical solvers).
  2. Zero float literals, zero complex literals, zero float()/complex() calls.
  3. Zero raw `/` division operators (ast.Div); use fractions.Fraction(a, b) or `//`.
  4. Clean execution under `OMP_NUM_THREADS=1 python -u -B -W error` with exit 0
     and zero __pycache__ artifacts created.
"""

import ast
import os
import pathlib
import subprocess
import sys

STDLIB_NAMES = getattr(sys, "stdlib_module_names", frozenset({
    "ast", "bisect", "collections", "copy", "dataclasses", "enum", "fractions",
    "functools", "hashlib", "heapq", "itertools", "json", "math", "numbers",
    "operator", "os", "pathlib", "random", "re", "statistics", "string",
    "subprocess", "sys", "time", "typing", "unittest",
}))


def audit_ast(path: pathlib.Path, seen: set[pathlib.Path] | None = None) -> tuple[int, list[str]]:
    resolved = path.resolve()
    if seen is None:
        seen = set()
    if resolved in seen:
        return 0, []
    seen.add(resolved)

    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    errors: list[str] = []
    node_count = 0
    sibling_imports: list[pathlib.Path] = []

    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                errors.append(f"{path}:{node.lineno}: float literal {node.value!r}")
            elif isinstance(node.value, complex):
                errors.append(f"{path}:{node.lineno}: complex literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            errors.append(f"{path}:{node.lineno}: raw `/` division operator (use Fraction or `//`)")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            errors.append(f"{path}:{node.lineno}: raw `/=` division operator")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                errors.append(f"{path}:{node.lineno}: forbidden `{node.func.id}()` call")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                sib = path.parent.joinpath(f"{root}.py")
                if root in STDLIB_NAMES:
                    continue
                elif sib.is_file():
                    sibling_imports.append(sib)
                else:
                    errors.append(f"{path}:{node.lineno}: non-stdlib import `{alias.name}`")
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module:
                root = node.module.split(".")[0]
                sib = path.parent.joinpath(f"{root}.py")
                if root in STDLIB_NAMES:
                    continue
                elif sib.is_file():
                    sibling_imports.append(sib)
                else:
                    errors.append(f"{path}:{node.lineno}: non-stdlib import `{node.module}`")

    for sib in sibling_imports:
        sib_nodes, sib_errs = audit_ast(sib, seen)
        node_count += sib_nodes
        errors.extend(sib_errs)

    return node_count, errors


def collect_targets(args: list[str]) -> list[pathlib.Path]:
    targets: list[pathlib.Path] = []
    for raw in args:
        p = pathlib.Path(raw)
        if p.is_file():
            targets.append(p)
        elif p.is_dir():
            targets.extend(sorted(p.rglob("verify_*.py")))
        else:
            raise FileNotFoundError(f"Path not found: {raw}")
    return targets


def main(argv: list[str]) -> int:
    if not __debug__:
        print("Refusing to run audit_zero_float.py under Python optimization (-O / PYTHONOPTIMIZE).", file=sys.stderr)
        return 2

    run_scripts = True
    paths: list[str] = []
    for arg in argv[1:]:
        if arg == "--ast-only":
            run_scripts = False
        else:
            paths.append(arg)

    if not paths:
        print("Usage: audit_zero_float.py [--ast-only] <file_or_dir> [...]", file=sys.stderr)
        return 2

    targets = collect_targets(paths)
    if not targets:
        print("No target Python scripts found — failing closed (0 files).", file=sys.stderr)
        return 1

    all_ok = True
    for script in targets:
        nodes, errs = audit_ast(script)
        if errs:
            all_ok = False
            for e in errs:
                print(f"[AST FAIL] {e}", file=sys.stderr)
            continue
        print(f"[AST PASS] {script} ({nodes} AST nodes, 0 floats, 0 `/`, stdlib-only)")

        if run_scripts:
            env = dict(os.environ)
            env["OMP_NUM_THREADS"] = "1"
            env.pop("PYTHONOPTIMIZE", None)
            pre_pycache = set(script.parent.rglob("__pycache__"))
            proc = subprocess.run(
                [sys.executable, "-u", "-B", "-W", "error", str(script)],
                env=env,
                check=False,
            )
            post_pycache = set(script.parent.rglob("__pycache__"))
            new_pycache = sorted(post_pycache - pre_pycache)
            if proc.returncode != 0:
                all_ok = False
                print(f"[RUN FAIL] {script} exited with code {proc.returncode}", file=sys.stderr)
            elif new_pycache or post_pycache:
                all_ok = False
                print(f"[HYGIENE FAIL] {script} has __pycache__ artifacts: {sorted(post_pycache)}", file=sys.stderr)
            else:
                print(f"[RUN PASS] {script} (exit 0, 0 warnings, 0 __pycache__)")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
