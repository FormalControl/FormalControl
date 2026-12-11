#!/usr/bin/env python3
"""Audit the catalog, repository sources and claimed Lean declarations."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

try:
    import yaml
except ImportError:
    sys.exit("PyYAML is required to run the repository audit")

REGISTRY = Path("ControlPaperLib/Megatheorems/registry.yaml")
MEGA = "ControlPaperLib.Megatheorems."
DOMAINS = ("Foundations Stability Composition Safety OptimalControl RobustAndAdaptive Estimation "
           "CertificateCheckers DigitalImplementation Applications Megatheorems Meta").split()
KINDS = {"core_library", "alpha_library", "paper", "conjecture", "comparator"}
STATUSES = {"planned", "in_progress", "statement_audited", "proved"}
PROFILES = {"standard_only", "megatheorems", "pending_proof"}
# Character classes used by Lean.isIdFirst/isIdRest in Init.Meta.Defs.
LETTERS = ("A-Za-z_α-κμ-ωΑ-ΟΡΤ-Ωϊ-ϻἀ-῾℀-⅏𝒜-𝖟"
           "À-ÖØ-öø-ÿĀ-ſ")
PART = f"[{LETTERS}][{LETTERS}0-9'!?₀-₉ₐ-ₜᵢ-ᵪⱼ]*"
IDENT = re.compile(PART + "(?:\\." + PART + ")*")
STATEMENT_GLOBS = ("Conjectures/*.lean", "ComparatorChallenges/*.lean", "Papers/*/Statement.lean")


class AuditError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise AuditError(message)


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(isinstance(key, str), "mapping keys must be strings")
        require(key not in result, f"duplicate key {key!r}")
        result[key] = value
    return result


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        self.flatten_mapping(node)
        return unique_pairs(self.construct_pairs(node, deep=deep))


def load_yaml(path):
    try:
        doc = yaml.load(path.read_text(), Loader=UniqueLoader)
    except (yaml.YAMLError, AuditError) as exc:
        raise AuditError(f"{path}: {exc}") from exc
    require(isinstance(doc, dict), f"{path}: expected a mapping")
    return doc


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def string_list(value, label):
    require(isinstance(value, list) and all(nonempty(s) for s in value), f"{label}: expected list of strings")
    return value


def fields(record, required, label):
    require(isinstance(record, dict), f"{label}: expected a mapping")
    missing = set(required) - record.keys()
    require(not missing, f"{label}: missing fields {sorted(missing)}")


def identifier(value, label):
    require(nonempty(value) and IDENT.fullmatch(value), f"{label}: invalid Lean identifier")
    return value


def relative_path(value, label):
    require(nonempty(value) and not re.search(r"[\\:\x00-\x1f\x7f]", value), f"{label}: invalid path")
    path = Path(value)
    require(not path.is_absolute() and all(p not in ("", ".", "..") for p in value.split("/")),
            f"{label}: expected a repository-relative POSIX path")
    require(path.resolve().is_relative_to(Path.cwd()), f"{label}: path escapes repository")
    return path


def load_registry(path):
    doc = load_yaml(path)
    require(type(doc.get("schema_version")) is int and doc["schema_version"] == 1, f"{path}: schema_version")
    require(isinstance(doc.get("axioms"), list), f"{path}: expected axioms list")
    active = {}
    seen = set()
    for record in doc["axioms"]:
        required = ("name", "module", "reference", "justification", "review_record", "discharge_status")
        fields(record, required, path)
        name = identifier(record["name"], path)
        module = identifier(record["module"], path)
        require(name.startswith(MEGA) and module.startswith(MEGA), f"{path}: invalid megatheorem prefix")
        require(name not in seen, f"{path}: duplicate axiom {name}")
        seen.add(name)
        require(all(nonempty(record[k]) for k in required), f"{path}: incomplete {name}")
        if record["discharge_status"] != "discharged":
            active[name] = module
    return active


def statement_hashes():
    locked = json.loads(Path("scripts/statement_hashes.json").read_text(), object_pairs_hook=unique_pairs)
    require(isinstance(locked, dict), "[statement-hash] expected an object")
    actual = {}
    for pattern in STATEMENT_GLOBS:
        for path in Path(".").glob(pattern):
            relative_path(path.as_posix(), "[statement-hash]")
            actual[path.as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    errors = []
    for path in sorted(actual.keys() | locked.keys()):
        if locked.get(path) != actual.get(path) or path not in actual or path not in locked:
            errors.append(f"[statement-hash] {path}: expected {locked.get(path, '<unregistered>')}, "
                          f"found {actual.get(path, '<missing>')}")
    return errors


PRIVATE_NAMES = ("DECISIONS.md", "OPEN_QUESTIONS.md", ".env", "*.pem", "*.key", "*git-credentials*")
PRIVATE_DATA = {
    "private key": rb"-----BEGIN (?:[A-Z0-9]+ )*PRIVATE KEY-----",
    "token": rb"(?<![A-Za-z0-9_])(?:gh[pousr]_|github_" rb"pat_|sk-)[A-Za-z0-9_-]+",
    "local path": rb"/(?:home|Users|mnt)/[A-Za-z0-9._-]+/|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\",
    "session link": rb"t3-thread" rb"://|mcp:" rb"launch:",
}


def repository_files():
    data = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"])
    return sorted({Path(os.fsdecode(item)) for item in data.split(b"\0") if item})


def privacy(files):
    errors = []
    for path in files:
        if any(fnmatch.fnmatchcase(part, pattern) for part in path.parts for pattern in PRIVATE_NAMES):
            errors.append(f"[privacy-filename] {path}")
        sources = [os.fsencode(path)]
        if path.is_symlink():
            target = os.readlink(path)
            sources.append(os.fsencode(target))
            if any(fnmatch.fnmatchcase(part, pat) for part in Path(target).parts for pat in PRIVATE_NAMES):
                errors.append(f"[privacy-filename] {path}: symlink target")
            if not path.resolve().is_relative_to(Path.cwd()) or not path.is_file():
                errors.append(f"[privacy-symlink] {path}: unresolved or external file")
                # Never open an external symlink. Its target string is still scanned.
            else:
                sources.append(path.read_bytes())
        elif path.is_file():
            sources.append(path.read_bytes())
        for kind, pattern in PRIVATE_DATA.items():
            if any(re.search(pattern, source) for source in sources):
                errors.append(f"[privacy-content] {path}: {kind}")
    return errors


def validate_annotation(doc, schema, entry):
    label = entry["annotation"]
    fields(doc, schema["required"], label)
    require(set(doc) <= schema["properties"].keys(), f"{label}: unknown annotation field")
    for key, value in doc.items():
        if schema["properties"][key]["type"] == "array":
            string_list(value, f"{label}.{key}")
        else:
            require(nonempty(value), f"{label}.{key}: expected text")
    require(doc.get("entry_id") == entry["id"], f"{label}: entry_id mismatch")
    require(doc.get("premise_gaps") == entry.get("premise_gaps", []), f"{label}: premise_gaps mismatch")


def source_for(entry):
    proved = entry["status"] == "proved"
    path = Path(entry.get("proof_path", entry["path"]) if proved else entry["path"])
    if path.suffix != ".lean":
        path /= "Proof.lean" if proved else "Statement.lean"
    return path


def module_for(entry):
    parts = source_for(entry).with_suffix("").parts
    require(all(re.fullmatch(PART, part) for part in parts),
            f"{entry['id']}: Lean module and source path do not correspond")
    return ".".join(parts)


def metadata():
    data = load_yaml(Path("formalization.yaml"))
    version = Path("lean-toolchain").read_text().strip()
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", version)
    require(match, "lean-toolchain: invalid version")
    expected = dict(schema_version="0.4", project="FormalControl", core_library="ControlPaperLib",
                    alpha_library="ControlPaperLibAlpha", license="Apache-2.0", toolchain=version,
                    lean_version=match[1], annotations_dir="annotations")
    for key, value in expected.items():
        require(data.get(key) == value, f"formalization.yaml: expected {key} = {value}")
    domains = string_list(data.get("domains"), "domains")
    require(sorted(domains) == sorted(DOMAINS), "formalization.yaml: invalid domains")
    require(isinstance(data.get("entries"), list), "entries must be a list")

    schema_path = Path("annotations/schema.yaml")
    schema = load_yaml(schema_path)
    text_type = {"type": "string", "pattern": r"\S"}
    list_type = {"type": "array", "items": text_type}
    types = dict.fromkeys(("entry_id", "background", "overlap_notes"), text_type)
    types.update(dict.fromkeys(("physical_assumptions", "digital_assumptions", "premise_gaps",
                                "references"), list_type))
    require(schema.get("type") == "object" and schema.get("additionalProperties") is False
            and schema.get("properties") == types
            and sorted(string_list(schema.get("required"), str(schema_path))) == sorted(types),
            f"{schema_path}: invalid sidecar schema")
    annotations = {}
    for path in sorted(schema_path.parent.rglob("*")):
        if path.suffix in {".yaml", ".yml"} and path != schema_path:
            relative_path(str(path), "annotation")
            annotations[path] = load_yaml(path)
    seen = set()
    for entry in data["entries"]:
        required = ("id", "title", "kind", "domain", "path", "status", "axioms")
        fields(entry, required, "entry")
        require(all(nonempty(entry[k]) for k in required), "missing/empty entry values")
        label = entry["id"]
        require(label not in seen, f"duplicate entry {label}")
        seen.add(label)
        require(entry["kind"] in KINDS and entry["domain"] in DOMAINS and entry["status"] in STATUSES
                and entry["axioms"] in PROFILES, f"{label}: invalid kind/domain/status/axioms")
        relative_path(entry["path"], label)
        for key in ("proof_path", "annotation"):
            if key in entry:
                relative_path(entry[key], f"{label}.{key}")
        for key in ("semantic_audit_record", "notes"):
            if key in entry:
                require(nonempty(entry[key]), f"{label}.{key}: expected text")
        for key in ("premise_gaps", "references", "verified_declarations", "audited_declarations"):
            items = string_list(entry.get(key, []), f"{label}.{key}")
            if key.endswith("_declarations"):
                for name in items:
                    identifier(name, label)
                require(len(items) == len(set(items)), f"{label}: duplicate declaration")
        if "annotation" in entry:
            path = Path(entry["annotation"])
            require(path in annotations, f"{label}: missing, reused or invalid sidecar {path}")
            validate_annotation(annotations.pop(path), schema, entry)
        if entry["status"] == "proved":
            require(entry["axioms"] != "pending_proof" and entry.get("verified_declarations"),
                    f"{label}: missing verified declarations or axiom profile")
        if entry["status"] == "statement_audited":
            require(entry.get("audited_declarations") and entry.get("semantic_audit_record"),
                    f"{label}: missing audited declarations or semantic audit record")
        if entry["status"] in {"proved", "statement_audited"}:
            source = source_for(entry)
            require(source.is_file(), f"{label}: missing Lean source {source}")
            module_for(entry)
    require(not annotations, f"unbound annotations: {list(annotations)}")
    load_registry(REGISTRY)
    return data["entries"]


# Keep escaped names atomic. An escaped name may itself contain dots or keywords.
NAME_PART = "(?:" + PART + "|«[^»]*»)"
LEAN_NAME = re.compile(NAME_PART + "(?:\\." + NAME_PART + ")*")
RAW_START = re.compile(r'r(#*)"')
CHAR = re.compile(r"'(?:\\(?:u[\da-fA-F]{4}|x[\da-fA-F]{2}|.)|[^'\\\n])'")
COMMENT_EDGE = re.compile(r"/-|-/")


class LeanLexer:
    def __init__(self, path):
        self.path = path
        self.source = path.read_text()
        self.pos = 0
        self.line = 1
        self.words = []
        self.lines = []

    def advance(self, end):
        self.line += self.source.count("\n", self.pos, end)
        self.pos = end

    def emit(self, word):
        self.words.append(word)
        self.lines.append(self.line)

    def fail(self, message):
        raise AuditError(f"[lexer] {self.path}:{self.line}: {message}")

    def comment(self):
        depth = 1
        for match in COMMENT_EDGE.finditer(self.source, self.pos + 2):
            depth += 1 if match[0] == "/-" else -1
            if depth == 0:
                self.advance(match.end())
                return
        self.fail("unterminated comment")

    def string(self, interpolated):
        self.emit('"')
        self.advance(self.pos + 1)
        while self.pos < len(self.source):
            char = self.source[self.pos]
            self.advance(self.pos + 1)
            if char == '"':
                return
            if char == "\\":
                self.advance(self.pos + 1)
            elif interpolated and char == "{":
                self.scan(in_braces=True)
        self.fail("unterminated string")

    def scan(self, in_braces=False):
        text = self.source
        while self.pos < len(text):
            i = self.pos
            char = text[i]
            if char.isspace():
                self.advance(i + 1)
            elif text.startswith("--", i):
                end = text.find("\n", i + 2)
                self.advance(len(text) if end < 0 else end)
            elif text.startswith("/-", i):
                self.comment()
            elif raw := RAW_START.match(text, i):
                delimiter = '"' + raw[1]
                end = text.find(delimiter, raw.end())
                if end < 0:
                    self.fail("unterminated raw string")
                self.emit('"')
                self.advance(end + len(delimiter))
            elif char == '"':
                self.string(bool(self.words) and self.words[-1] in
                            {"s!", "m!", "f!", "println!", "dbg_trace", "throwError", "logInfo",
                             "logWarning", "logError"})
            elif char == "'" and (literal := CHAR.match(text, i)):
                self.emit("'")
                self.advance(literal.end())
            elif name := LEAN_NAME.match(text, i):
                self.emit(name[0])
                self.advance(name.end())
            elif in_braces and char == "}":
                self.advance(i + 1)
                return
            elif in_braces and char == "{":
                self.advance(i + 1)
                self.scan(in_braces=True)
            else:
                if char == "«":
                    self.fail("unterminated quoted identifier")
                self.emit(char)
                self.advance(i + 1)
        if in_braces:
            self.fail("unterminated interpolation")


def unquote(name):
    return name.replace("«", "").replace("»", "")


def axiom_references(words):
    """Collect names by which a declaration may be referenced after opening a namespace."""
    scopes = []
    names = set()
    for i, token in enumerate(words[:-1]):
        following = unquote(words[i + 1])
        if token == "namespace":
            scopes.append(following)
        elif token == "section":
            scopes.append("")
        elif token == "end" and scopes:
            scopes.pop()
        elif token == "axiom":
            if following.startswith("_root_."):
                qualified = following.removeprefix("_root_.")
            else:
                qualified = ".".join(part for part in [*scopes, following] if part)
            parts = qualified.split(".")
            names.add("_root_." + qualified)
            names.update(".".join(parts[j:]) for j in range(len(parts)))
    return names


def attributes(words, start):
    """Yield per-attribute token lists and the first position after the list."""
    depth = 0
    begin = start + 1
    groups = []
    for i in range(begin, len(words)):
        token = words[i]
        if depth == 0 and token in {",", "]"}:
            groups.append(words[begin:i])
            if token == "]":
                return groups, i + 1
            begin = i + 1
        elif token in {"[", "(", "{"}:
            depth += 1
        elif token in {"]", ")", "}"}:
            depth -= 1
    raise AuditError("[lexer] unterminated attribute list")


AUTOMATION = {"simp", "grind", "aesop", "instance", "default_instance"}
MODIFIERS = {"public", "private", "protected", "noncomputable", "unsafe", "partial", "nonrec", "meta"}
COMMANDS = MODIFIERS | {"attribute", "axiom", "def", "theorem", "lemma", "example", "open", "end",
                        "namespace", "section", "set_option", "inductive", "structure", "instance",
                        "local", "scoped", "in", "abbrev", "opaque", "variable", "class", "export"}


def check_attributes(words, i, axiom_names, report):
    groups, end = attributes(words, i + 1)
    global_auto = False
    for group in groups:
        if not group or group[0] == "-":
            continue
        scoped = group[0] in {"local", "scoped"}
        name = unquote(group[int(scoped)]) if len(group) > int(scoped) else ""
        if name in {"csimp", "extern", "implemented_by"}:
            report(name)
        global_auto |= not scoped and name in AUTOMATION
    if not global_auto:
        return
    if words[i] == "@":
        while end < len(words) and words[end] in MODIFIERS:
            end += 1
        if words[end:end + 1] == ["axiom"]:
            report("mega-automation")
    else:
        while end < len(words) and LEAN_NAME.fullmatch(words[end]) and words[end] not in COMMANDS:
            name = unquote(words[end])
            if name in axiom_names:
                report("mega-automation")
                return
            end += 1


def lean_policy(entries):
    proved_paths = []
    for entry in entries:
        if entry["status"] == "proved":
            proved_paths.extend((Path(entry["path"]), Path(entry.get("proof_path", entry["path"])),
                                 source_for(entry)))
    sources = {}
    axiom_names = set()
    for folder, directories, filenames in os.walk("."):
        directories[:] = sorted(d for d in directories if d not in {".lake", ".git"})
        for filename in sorted(filenames):
            if not filename.endswith(".lean"):
                continue
            path = Path(folder, filename)
            relative_path(path.as_posix(), "[lexer]")
            lexer = LeanLexer(path)
            lexer.scan()
            sources[path] = lexer
            if path.is_relative_to("ControlPaperLib/Megatheorems"):
                axiom_names.update(axiom_references(lexer.words))
    errors = []
    for path, lexer in sources.items():
        core = path.is_relative_to("ControlPaperLib") or path == Path("ControlPaperLib.lean")
        proved = any(path.is_relative_to(p) for p in proved_paths)
        words = lexer.words + ["", ""]
        for i, word in enumerate(lexer.words):
            def report(tag):
                errors.append(f"[{tag}] {path}:{lexer.lines[i]}")

            next_word = words[i + 1]
            if word in {"unsafe", "native_decide", "implemented_by"}:
                report(word)
            if word in {"sorry", "admit"} and (core or proved):
                report("sorry")
            if word == "axiom" and not path.is_relative_to("ControlPaperLib/Megatheorems"):
                report("axiom")
            if word == "import":
                if next_word == "all":
                    report("import-all")
                name = unquote(words[i + 1 + (next_word == "all")])
                if core and name.split(".")[0] in {"ControlPaperLibAlpha", "Papers", "Conjectures",
                                                    "ComparatorChallenges"}:
                    report("import-boundary")
            if word == "set_option":
                option, value = unquote(next_word), unquote(words[i + 2])
                if ((value == "true" and (option in {"autoImplicit", "relaxedAutoImplicit"}
                                          or "skipkernel" in option.lower()))
                        or (value == "false" and option in {"linter.all", "sorryAsError"})):
                    report("set-option")
            if word in {"@", "attribute"} and next_word == "[":
                check_attributes(words, i, axiom_names, report)
    return errors


def markdown_table(path, header, expected):
    lines = Path(path).read_text().splitlines()
    positions = [i for i, line in enumerate(lines) if line.strip().startswith("|")]
    label = f"[index] {path}"
    require(len(positions) >= 2 and positions == list(range(positions[0], positions[-1] + 1)),
            f"{label}: expected one table")
    rows = []
    for i in positions:
        line = lines[i].strip()
        require(line.endswith("|"), f"{label}:{i + 1}: invalid row")
        cells = [s.strip().replace("`", "") for s in line[1:-1].split("|")]
        require(len(cells) == len(header), f"{label}:{i + 1}: wrong column count")
        rows.append(cells)
    require(rows[0] == header and all(re.fullmatch(r":?-{3,}:?", s) for s in rows[1]),
            f"{label}: header mismatch")
    require(sorted(rows[2:]) == sorted(expected), f"{label}: catalog rows differ")


def indexes(entries):
    statements, proofs = [], []
    for e in entries:
        if e["kind"] in {"paper", "conjecture", "comparator"} or e["status"] == "statement_audited":
            statements.append([e["id"], e["domain"], e["title"], e["status"], e["path"]])
        if e["status"] == "proved":
            proofs.append([e["id"], e["domain"], str(source_for(e)), ", ".join(e["verified_declarations"]),
                           e["axioms"]])
    markdown_table("STATEMENTS.md", ["ID", "Domain", "Statement / Target", "Status", "Path"], statements)
    markdown_table("PROOFS.md", ["ID", "Domain", "Path", "Verified Theorems", "Axioms"], proofs)


def kernel(entries):
    commands = []
    modules = {}
    for e in entries:
        if e["status"] not in {"proved", "statement_audited"}:
            continue
        proved = e["status"] == "proved"
        flags = ["--profile", e["axioms"]] if proved else ["--check-statement"]
        names = e["verified_declarations" if proved else "audited_declarations"]
        module = module_for(e)
        modules[module] = None
        commands.append(["scripts/verify_axioms.sh", "--no-build", *flags, module, *names])
    # Serialize Lake builds to avoid competing writes to shared build artifacts.
    for module in modules:
        subprocess.run(["lake", "build", "+" + module], check=True)
    with ThreadPoolExecutor() as executor:
        results = list(executor.map(subprocess.run, commands))
    require(all(r.returncode == 0 for r in results), "[kernel] declaration verification failed")
    return len(commands)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-kernel", action="store_true")
    args = parser.parse_args()
    os.chdir(Path(__file__).resolve().parent.parent)
    errors = statement_hashes()
    files = repository_files()
    errors.extend(privacy(files))
    entries = metadata()
    errors.extend(lean_policy(entries))
    indexes(entries)
    if errors:
        raise AuditError("\n".join(errors))
    summary = "skipped" if args.skip_kernel else f"{kernel(entries)} entries checked"
    print(f"Repository audit passed ({len(entries)} catalog entries, kernel: {summary}).")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
