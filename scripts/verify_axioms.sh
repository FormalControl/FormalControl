#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -B - "$@" <<'PY'
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, "scripts")
from check_repo import AuditError, REGISTRY, identifier, load_registry

parser = argparse.ArgumentParser(prog="verify_axioms.sh")
mode = parser.add_mutually_exclusive_group(required=True)
mode.add_argument("--profile", choices=["standard_only", "megatheorems"])
mode.add_argument("--check-statement", action="store_true")
parser.add_argument("--registry", type=Path, default=REGISTRY)
parser.add_argument("--no-build", action="store_true")
parser.add_argument("module")
parser.add_argument("decl", nargs="+")
args = parser.parse_args()

try:
    for name in [args.module, *args.decl]:
        identifier(name, "module/declaration")
    if len(args.decl) != len(set(args.decl)):
        raise AuditError("duplicate declaration")
    registry = load_registry(args.registry)
except (AuditError, OSError) as exc:
    parser.error(str(exc))

def lean_strings(names):
    return json.dumps(names, ensure_ascii=False)

# Strings become Lean Names at runtime. Only the import needs identifier syntax.
module_import = ".".join("«" + part + "»" for part in args.module.split("."))
active = [(name, mod) for name, mod in registry.items() if args.profile == "megatheorems"]
pairs = ", ".join(f'({json.dumps(name, ensure_ascii=False)}, {json.dumps(mod, ensure_ascii=False)})'
                  for name, mod in active)
source = f"""import Lean
import {module_import}
open Lean
run_cmd do
  let env ← getEnv
  let origin := fun (name : Name) => (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!)
  let registered : List (String × String) := [{pairs}]
  let some outfile ← IO.getEnv "FORMALCONTROL_AUDIT_OUTPUT" | throwError "missing output path"
  let handle ← IO.FS.Handle.mk outfile .write
  for text in ({lean_strings(args.decl)} : List String) do
    let name := text.toName
    let some info := env.find? name | throwError "missing declaration {{name}}"
    unless origin name == some {json.dumps(args.module, ensure_ascii=False)}.toName do
      throwError "wrong defining module for {{name}}"
    if {str(not args.check_statement).lower()} then
      unless info matches .thmInfo _ do
        throwError "expected a theorem: {{name}}"
      for ax in ← Lean.collectAxioms name do
        if [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler].contains ax then
          throwError "forbidden axiom {{ax}} in {{name}}"
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          let allowed := registered.any fun (n, m) => ax == n.toName && origin ax == some m.toName
          unless allowed do throwError "unapproved axiom {{ax}} in {{name}}"
    handle.putStrLn text
"""

if not args.no_build:
    subprocess.run(["lake", "build", "+" + args.module], check=True)
with tempfile.TemporaryDirectory() as tmp:
    expected, actual = Path(tmp, "expected"), Path(tmp, "verified")
    expected.write_text("".join(name + "\n" for name in args.decl))
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                            env={**os.environ, "FORMALCONTROL_AUDIT_OUTPUT": str(actual)})
    if result.returncode:
        sys.exit(result.returncode)
    sys.exit(subprocess.run(["cmp", expected, actual]).returncode)
PY
