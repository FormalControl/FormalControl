#!/usr/bin/env python3
"""Run each audit control in an independent temporary Git repository."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

try:
    import yaml
except ImportError:
    sys.exit("PyYAML is required to run CI self-tests")

from check_repo import DOMAINS

ROOT = Path(__file__).resolve().parent.parent
STATEMENT = "Papers/Example/Statement.lean"
PROOF = "Papers/Example/Proof.lean"
CORE = "ControlPaperLib/Example.lean"
MEGA = "ControlPaperLib/Megatheorems/Example.lean"
REGISTRY = "ControlPaperLib/Megatheorems/registry.yaml"
DECL = "Example.clean"
CORE_SOURCE = '''/- outer /- axiom -/ sorry -/
-- native_decide
def «unsafe» := "set_option autoImplicit true"
def raw := r##"text "# axiom native_decide"##
def message := s!"sorry {1 + 1}"
'''


def write(root, name, data):
    path = root / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data)


def fixture(root):
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    (root / "scripts").mkdir()
    for name in ("check_repo.py", "verify_axioms.sh"):
        shutil.copy2(ROOT / "scripts" / name, root / "scripts" / name)
    write(root, "annotations/schema.yaml", (ROOT / "annotations/schema.yaml").read_text())
    write(root, REGISTRY, "schema_version: 1\naxioms: []\n")
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    write(root, "lean-toolchain", toolchain + "\n")
    write(root, CORE, CORE_SOURCE)
    write(root, STATEMENT, "def Example.target : Prop := True\n")
    write(root, PROOF, "theorem Example.clean : True := True.intro\n")
    digest = hashlib.sha256((root / STATEMENT).read_bytes()).hexdigest()
    write(root, "scripts/statement_hashes.json", json.dumps({STATEMENT: digest}))
    entry = dict(id="fixture", title="Example", kind="paper", domain="Meta", path=STATEMENT,
                 proof_path=PROOF, status="proved", axioms="standard_only", verified_declarations=[DECL],
                 annotation="annotations/example.yaml")
    sidecar = dict(entry_id="fixture", background="fixture", physical_assumptions=[],
                   digital_assumptions=[], premise_gaps=[], references=[], overlap_notes="fixture")
    write(root, entry["annotation"], yaml.safe_dump(sidecar))
    data = dict(schema_version="0.4", project="FormalControl", core_library="ControlPaperLib",
                alpha_library="ControlPaperLibAlpha", license="Apache-2.0", toolchain=toolchain,
                lean_version=toolchain.split(":v")[1], domains=DOMAINS, annotations_dir="annotations",
                entries=[entry])
    write(root, "formalization.yaml", yaml.safe_dump(data))
    write(root, "STATEMENTS.md", "| ID | Domain | Statement / Target | Status | Path |\n"
          f"|---|---|---|---|---|\n| fixture | Meta | Example | proved | {STATEMENT} |\n")
    write(root, "PROOFS.md", "| ID | Domain | Path | Verified Theorems | Axioms |\n"
          f"|---|---|---|---|---|\n| fixture | Meta | {PROOF} | {DECL} | standard_only |\n")


def check(name, root, command, markers=()):
    result = subprocess.run(command, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    success = result.returncode == 0 if not markers else (
        result.returncode != 0 and all(marker in result.stdout for marker in markers))
    if not success:
        raise RuntimeError(f"{name}: exit {result.returncode}, expected {markers or 'success'}\n{result.stdout}")
    print(f"PASS {name}", flush=True)


# Split private-data fixtures so the repository scanner can audit this script too.
LEAKS = ("Loose fixtures: " + "/home/" + "example/project " + "D:" + "\\Users\\" + "example\\project "
         + "t3-thread" + "://example " + "mcp:" + "launch:example " + "gh" + "p_" + "testvalue "
         + "github_" + "pat_" + "testvalue " + "sk" + "-testvalue " + "-----BEGIN " + "PRIVATE KEY-----")


def static_cases():
    return [
        ("static_control", {}, ()),
        ("tampered_statement", {STATEMENT: "def Example.target := False\n"}, ("[statement-hash]",)),
        ("sorry_in_proved", {PROOF: "theorem Example.clean : True := by sorry\n"}, ("[sorry]",)),
        ("custom_axiom_outside_mega", {CORE: "axiom premise : True"}, ("[axiom]",)),
        ("native_decide_ban", {CORE: "theorem t : True := by native_decide"}, ("[native_decide]",)),
        ("dangerous_set_option", {CORE: "set_option autoImplicit true\nset_option debug.skipKernelTC true"},
         (f"[set-option] {CORE}:1", f"[set-option] {CORE}:2")),
        ("alpha_reverse_import", {CORE: "import ControlPaperLibAlpha.Foo"}, ("[import-boundary]",)),
        ("private_path_and_file_leak", {"DECISIONS.md": LEAKS},
         ("[privacy-filename]", ": local path", ": session link", ": token", ": private key")),
        ("unregistered_and_missing_statement", {STATEMENT: None, "Conjectures/Extra.lean": ""},
         ("<unregistered>", "<missing>")),
        ("interpolated_term", {CORE: 'def s := s!"value {by /- note -/ sorry}"'}, ("[sorry]",)),
        ("unsafe_and_attributes", {CORE: "unsafe def x := 1\n@[csimp] theorem t : True := trivial\n"
                                  'attribute [extern "x"] x\n@[implemented_by x] def y := 1'},
         ("[unsafe]", "[csimp]", "[extern]", "[implemented_by]")),
        ("import_all", {CORE: "public meta import all Papers.Example"}, ("[import-all]", "[import-boundary]")),
        ("mega_global_attributes", {MEGA: "@[simp] axiom a : True\naxiom b : True",
                                    CORE: "attribute [local simp, grind] b"},
         (f"[mega-automation] {MEGA}", f"[mega-automation] {CORE}")),
        ("mega_local_attribute", {MEGA: "@[local simp] axiom a : True\nattribute [scoped grind] a"}, ()),
        ("duplicate_json_key", {"scripts/statement_hashes.json": '{"a":"1","a":"2"}'}, ("duplicate key",)),
        ("duplicate_yaml_key", {REGISTRY: "schema_version: 1\naxioms: []\naxioms: []"}, ("duplicate key",)),
        ("symlink_target_leak", {}, ("[privacy-content]", "[privacy-symlink]")),
        ("annotation_wrong_entry", {"annotations/example.yaml": yaml.safe_dump(dict(
            entry_id="other", background="fixture", physical_assumptions=[], digital_assumptions=[],
            premise_gaps=[], references=[], overlap_notes="fixture"))}, ("entry_id mismatch",)),
        ("proof_table_drift", {"PROOFS.md": "| ID | Domain | Path | Verified Theorems | Axioms |\n"
                               "|---|---|---|---|---|\n"}, ("[index]",)),
        ("false_set_options", {CORE: "set_option relaxedAutoImplicit true\nset_option linter.all false\n"
                               "set_option sorryAsError false\nset_option custom.skipKernelCheck true"},
         tuple(f"[set-option] {CORE}:{n}" for n in range(1, 5))),
    ]


def kernel_cases(root):
    # Only Lean core is needed. The package and all its Lake outputs live in this temporary directory.
    write(root, "lakefile.toml", 'name = "AuditFixture"\nallowNonModules = true\n[[lean_lib]]\nname = "AuditFixture"\n'
          '[[lean_lib]]\nname = "ControlPaperLib"\nglobs = ["ControlPaperLib.+"]\n')
    write(root, MEGA, "axiom ControlPaperLib.Megatheorems.premise : True\n")
    prefix = "ControlPaperLib.Megatheorems"
    entry = dict(name=prefix + ".premise", module=prefix + ".Example", reference="fixture",
                 justification="fixture", review_record="fixture", discharge_status="pending")
    write(root, REGISTRY, yaml.safe_dump(dict(schema_version=1, axioms=[entry])))
    write(root, "AuditFixture.lean", f"import {prefix}.Example\n"
          "axiom Fixture.extra : True\n"
          "theorem Fixture.clean : True := True.intro\n"
          "theorem Fixture.intermediate : True := Fixture.extra\n"
          "theorem Fixture.bad : True := Fixture.intermediate\n"
          f"theorem Fixture.registered : True := {prefix}.premise\n"
          "def Fixture.value := 1\n")
    verify = ["scripts/verify_axioms.sh"]
    standard = [*verify, "--profile", "standard_only", "AuditFixture"]
    mega = [*verify, "--no-build", "--profile", "megatheorems", "AuditFixture"]
    check("kernel_clean", root, [*standard, "Fixture.clean"])
    check("kernel_transitive_axiom", root, [*standard, "Fixture.bad"], ("unapproved axiom Fixture.extra",))
    check("kernel_theorem_kind", root, [*standard, "Fixture.value"], ("expected a theorem",))
    check("kernel_statement", root, [*verify, "--no-build", "--check-statement", "AuditFixture", "Fixture.value"])
    check("kernel_ownership", root, [*standard, "True.intro"], ("wrong defining module",))
    check("kernel_registered_profile", root, [*mega, "Fixture.registered"])
    check("kernel_standard_profile", root, [*standard, "Fixture.registered"], ("unapproved axiom",))
    entry["discharge_status"] = "discharged"
    write(root, REGISTRY, yaml.safe_dump(dict(schema_version=1, axioms=[entry])))
    check("kernel_discharged", root, [*mega, "Fixture.registered"], ("unapproved axiom",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true")
    args = parser.parse_args()
    cases = static_cases()
    for name, changes, markers in cases:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture(root)
            for path, content in changes.items():
                if content is None:
                    (root / path).unlink()
                else:
                    write(root, path, content)
            if name == "symlink_target_leak":
                os.symlink("/home/" + "example/private", root / "link")
            check(name, root, [sys.executable, "-B", "scripts/check_repo.py", "--skip-kernel"], markers)
    if not args.fast:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture(root)
            kernel_cases(root)
    print(f"{len(cases)} static cases passed. Kernel cases {'skipped' if args.fast else 'passed'}.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
