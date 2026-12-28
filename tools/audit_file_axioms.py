#!/usr/bin/env python3
"""Independent Lean 4.35 kernel axiom verifier using Lean.collectAxioms.

Inspects every non-private theorem in the target namespace directly from the Lean kernel
environment after elaborating the file, enforcing axioms ⊆ {propext, Classical.choice, Quot.sound}.
"""

import os
import pathlib
import subprocess
import sys
import tempfile

AUDIT_EPILOG = r'''
section IndependentKernelAxiomAudit
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let prefixStr := "{NS}."
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut checkedAll : Nat := 0
  let mut used : List Name := []
  let mut bad : List String := []
  for (n, info) in env.constants.map₂ do
    match info with
    | .axiomInfo _ =>
      bad := bad ++ [s!"local axiom declaration {n}"]
    | .thmInfo _ =>
      let axs ← Lean.collectAxioms n
      checkedAll := checkedAll + 1
      let s := n.toString
      if s.startsWith prefixStr && !n.isInternalDetail && !isPrivateName n then
        checked := checked + 1
      for ax in axs do
        if !used.contains ax then
          used := used ++ [ax]
        if !allowed.contains ax then
          bad := bad ++ [s!"{n} uses forbidden axiom {ax}"]
    | _ => pure ()
  IO.println s!"[KERNEL AXIOM AUDIT] prefix={prefixStr} public_thms={checked} all_local_thms={checkedAll} used={used} bad={bad.length}"
  if checked == 0 then
    throwError "No public theorems found under prefix {prefixStr}"
  if !bad.isEmpty then
    for b in bad.take 10 do
      IO.println s!"  BAD: {b}"
    throwError "Forbidden axioms detected!"
end IndependentKernelAxiomAudit
'''


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print("Usage: audit_file_axioms.py <lean_file> <namespace>", file=sys.stderr)
        return 2
    lean_path = pathlib.Path(argv[1]).resolve()
    ns = argv[2]
    if not all(part.isidentifier() for part in ns.split(".")):
        print(f"Invalid namespace: {ns!r}", file=sys.stderr)
        return 2
    src = lean_path.read_text(encoding="utf-8")
    epilog = AUDIT_EPILOG.replace("{NS}", ns)
    combined = "import Lean\n" + src + "\n" + epilog

    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir="/tmp", delete=False, encoding="utf-8") as tf:
        tf.write(combined)
        tmp_path = pathlib.Path(tf.name)

    try:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        default_wsl = pathlib.Path("/home/brielms/code/datg-check")
        if "DATG_CHECK_DIR" in os.environ:
            work_dir = os.environ["DATG_CHECK_DIR"]
        elif repo_root.joinpath(".lake", "build").is_dir():
            work_dir = str(repo_root)
        elif default_wsl.is_dir():
            work_dir = str(default_wsl)
        else:
            work_dir = str(repo_root)
        lock_file = os.environ.get("DATG_LEAN_LOCK", "/tmp/datg_lean.lock")
        print(f"[KERNEL AXIOM AUDIT] work_dir={work_dir} file={lean_path} ns={ns}")
        cmd = (
            'export PATH="$HOME/.elan/bin:$PATH"; '
            f'exec 9>"{lock_file}"; flock 9; '
            f'lake env lean -DwarningAsError=true "{tmp_path}"'
        )
        proc = subprocess.run(
            ["bash", "-lc", cmd],
            cwd=work_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.stdout:
            print(proc.stdout.strip())
        if proc.stderr:
            print(proc.stderr.strip(), file=sys.stderr)
        return proc.returncode
    finally:
        tmp_path.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
