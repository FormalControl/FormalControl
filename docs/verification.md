# Verification

> The English pages are authoritative. Chinese entry points: [`README.zh-CN.md`](../README.zh-CN.md) and [`ROADMAP.zh-CN.md`](../ROADMAP.zh-CN.md).

Every machine check described here is reproducible from a clean checkout with the commands below. The semantic reviews recorded in the catalog are a separate matter: the checks cannot reproduce them (see [What the checks do not establish](#what-the-checks-do-not-establish)). This page explains what the checks establish, what they do not, and how to diagnose a failure.

## Three verification tiers

The repository is verified in three tiers, one per kind of content. Each tier has its own guarantee, so a reader knows what a given file has and has not been through.

| Tier | Location | What is checked | Catalog kind and status |
|---|---|---|---|
| **1. Core library** | `ControlPaperLib/` | `lake build ControlPaperLib`; source policy on every file (no `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`); import boundary; transitive axioms of every registered theorem that depends on it | no individual entries today |
| **2. Paper suites and comparators** | `Papers/<Slug>/`, `ComparatorChallenges/` | Statement hash lock; each `Proof.lean` theorem re-checked in the kernel under the `standard_only` profile; each comparator declaration checked for existence and ownership | paper entries `proved`; comparator entries `statement_audited` |
| **3. Conjecture bank** | `Conjectures/` | Statement hash lock; each declaration checked for existence and ownership. No proof exists, so no axiom query applies | conjecture entries `statement_audited`, `pending_proof` |

## Prerequisites

| Requirement | Notes |
|---|---|
| [`elan`](https://github.com/leanprover/elan) | Reads `lean-toolchain` and selects `leanprover/lean4:v4.36.0` |
| Python 3 with `PyYAML` | `pip install pyyaml`. CI uses Python 3.12 |
| Disk and memory | Mathlib oleans dominate. A warm cache keeps a full audit practical |

## The commands

```bash
lake exe cache get                      # fetch precompiled Mathlib v4.36.0 oleans
bash scripts/build_all.sh               # build ControlPaperLib, then every other library that has sources
python3 -B scripts/check_repo.py        # hash lock, hygiene, catalog, source policy, indexes, kernel audit
python3 -B scripts/self_test_ci.py      # fault-injection self-test of the checks
```

`scripts/build_all.sh` builds `ControlPaperLib` first, then `ControlPaperLibAlpha`, `Papers`, `Conjectures` and `ComparatorChallenges`, skipping any library directory that contains no `.lean` file. `scripts/check_repo.py --skip-kernel` runs everything except the kernel audit, which is useful while iterating. `scripts/self_test_ci.py --fast` skips the kernel cases of the self-test. CI uses `--fast` for the self-test and the full form of `check_repo.py`.

## What `check_repo.py` checks

Hash-lock, hygiene and source-policy findings are collected and reported together. A malformed catalog or index stops the run at once with its own error.

**1. Statement hash lock.** This check runs first, so a tampered statement is reported even when an unrelated file also violates hygiene. `scripts/statement_hashes.json` maps each locked file to a whole-file SHA-256, and the checker recomputes every digest. The scope is three non-recursive path patterns: `Conjectures/*.lean`, `ComparatorChallenges/*.lean` and `Papers/*/Statement.lean`. It fails on a digest mismatch, on a locked file that is missing, and on a matching file that is not registered, so a new statement file cannot enter the tree unlocked.

The lock is narrower than it may appear. It hashes whole files, so a file imported by a locked statement is not covered, and a statement nested below one of the patterns is outside the lock. "Change proof bodies only" is a contribution rule enforced by review and by [`AI-POLICY.md`](../AI-POLICY.md). The checker only reports whether the registered files are byte-for-byte what was locked.

**2. Public hygiene.** Every tracked and untracked-but-not-ignored file is scanned for private key blocks, access tokens, absolute personal paths (Unix home directories and Windows user directories) and internal session links. Filenames matching credential or private-governance patterns (for example `.env`, `*.pem`, `*.key`) fail immediately. A symlink that resolves outside the repository fails, and its target string is scanned without opening the file.

**3. Toolchain and catalog.** `formalization.yaml` must declare `schema_version: "0.4"`, project `FormalControl`, core library `ControlPaperLib`, alpha library `ControlPaperLibAlpha`, license `Apache-2.0`, the same toolchain and Lean version as `lean-toolchain`, `annotations_dir: annotations`, and exactly the 12 registered domains. Each entry needs non-empty `id`, `title`, `kind`, `domain`, `path`, `status` and `axioms`, with unique IDs and values drawn from the fixed vocabularies. Declaration names must be valid Lean identifiers without duplicates. A `proved` entry needs `verified_declarations` and a non-`pending_proof` profile. A `statement_audited` entry needs `audited_declarations` and a `semantic_audit_record`. Both need an existing Lean source whose path maps to a valid module name. YAML and JSON duplicate keys are rejected.

**4. Annotation sidecars.** Each sidecar must match `annotations/schema.yaml` (the schema itself is checked for the expected shape), carry the `entry_id` of the entry that names it, repeat that entry's `premise_gaps` exactly, and be bound by exactly one entry.

**5. Megatheorem registry.** `ControlPaperLib/Megatheorems/registry.yaml` must declare `schema_version: 1` and an `axioms` list. Each registered axiom needs a unique name and module under `ControlPaperLib.Megatheorems.` and non-empty `reference`, `justification`, `review_record` and `discharge_status`.

**6. Source policy.** Every `.lean` file outside `.lake` and `.git` is lexed with comments and string literals removed. Code inside an interpolated string such as `s!"{...}"` is still scanned. The scan rejects:

- `unsafe`, `native_decide` and `implemented_by` anywhere;
- `sorry` and `admit` in every file under `ControlPaperLib/`, in `ControlPaperLib.lean`, and in every file backing a `proved` entry (its `path`, `proof_path` and source file);
- any `axiom` outside `ControlPaperLib/Megatheorems/`;
- `import all`, and any import of `ControlPaperLibAlpha`, `Papers`, `Conjectures` or `ComparatorChallenges` from the core;
- `@[csimp]`, `@[extern]` and `@[implemented_by]` attributes;
- `set_option autoImplicit true`, `relaxedAutoImplicit true`, any option whose name contains `skipKernel` set to `true`, and `linter.all false` or `sorryAsError false`;
- global automation attributes on a registered axiom, for example `@[simp] axiom` or `attribute [grind] a` where `a` is an axiom under `Megatheorems/`. Local and scoped attributes are not flagged.

The `sorry` rule is applied per file, by whether the file belongs to the core or backs a `proved` entry. A statement file outside those sets, such as a conjecture or comparator file, is not covered by that particular rejection. Today those files define their claims as `Prop` and contain no proofs.

**7. Index synchronization.** `STATEMENTS.md` and `PROOFS.md` are parsed as tables with fixed headers. Every catalog row must appear exactly once with the same values. For `STATEMENTS.md` the compared fields are ID, domain, title, status and path. For `PROOFS.md` they are ID, domain, proof source path, the full list of verified declarations and the axiom profile. Row order is not compared.

**8. Kernel audit.** For every `proved` and `statement_audited` entry, the checker builds the module with `lake build +<Module>`, then runs `scripts/verify_axioms.sh --no-build` per entry, concurrently, in one of two modes.

- **Proof mode** (`--profile standard_only`, or `--profile megatheorems` for an entry that legitimately depends on a registered axiom). Each name must be a genuine `theorem`, defined in the module derived from the entry's source path, whose transitive axiom set contains no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, and nothing outside the profile's allowed set.
- **Statement mode** (`--check-statement`), used for `statement_audited` entries. Only existence and defining-module ownership are checked. No theorem-kind or axiom query is made, because a statement file need not contain a proof.

Proof mode treats the profile as an allowed superset: a `standard_only` entry may use fewer than all three standard axioms. The audit covers the declarations the catalog names, and through them everything those declarations depend on.

## Fault-injection self-test

`python3 -B scripts/self_test_ci.py` builds a miniature project in a temporary directory. It copies the checking scripts and the toolchain pin, generates an example statement, proof, catalog and sidecar, then applies one deliberate fault at a time and asserts that `check_repo.py` rejects it with the expected diagnostic. There are **28 cases**: **20 static** and **8 kernel**. Without such a test, "the checker catches X" is an assumption about the code, not a demonstrated property of it.

| Group | Static cases |
|---|---|
| Controls (must pass) | `static_control`, `mega_local_attribute` |
| Statement lock | `tampered_statement`, `unregistered_and_missing_statement` |
| Placeholders | `sorry_in_proved`, `interpolated_term` |
| Axioms | `custom_axiom_outside_mega`, `mega_global_attributes` |
| Compiler trust and options | `native_decide_ban`, `unsafe_and_attributes`, `dangerous_set_option`, `false_set_options` |
| Imports | `alpha_reverse_import`, `import_all` |
| Privacy | `private_path_and_file_leak`, `symlink_target_leak` |
| Catalog and indexes | `duplicate_json_key`, `duplicate_yaml_key`, `annotation_wrong_entry`, `proof_table_drift` |

The eight kernel cases run `verify_axioms.sh` against a small Lake package in the temporary directory: `kernel_clean`, `kernel_transitive_axiom`, `kernel_theorem_kind`, `kernel_statement`, `kernel_ownership`, `kernel_registered_profile`, `kernel_standard_profile` and `kernel_discharged`. They need `lake` and the Lean toolchain but not a Mathlib build, because the fixture uses Lean core only. `--fast` skips them.

The self-test writes only to a temporary directory and does not need the repository to be pre-built. It verifies the checks, not the repository's own content.

## What the checks establish

- The named declarations exist, live in the module the catalog says, and compile.
- For `proved` entries, they are theorems with complete proofs: no `sorry`, no `admit`, no compiler-trust escape hatch.
- For `proved` entries, the transitive axiom set stays inside the allowed profile. This is an upper bound, not an exact footprint.
- No `axiom` declaration exists outside `ControlPaperLib/Megatheorems/`, so an unregistered axiom cannot appear elsewhere in the project.
- Every file matching the three statement patterns is byte-for-byte what was locked, and no matching file is unlocked.
- The two prose indexes agree with the catalog on the fields listed in item 7 above.

## What the checks do not establish

Kernel verification shows that a proof inhabits a type. It says nothing about whether the type is the intended control statement. A vacuous definition, a hypothesis no real plant satisfies, a reversed inequality or a wrong time convention all pass the kernel. In control work the common hazards are:

- **Hidden idealization.** A continuous-time result applied to a sampled, delayed, saturated or quantized loop. The repository's answer is the typed hypotheses of `DigitalImplementation`, but a reader must still check that the theorem used them.
- **Semantics of solutions.** Whether a trajectory is a classical, forward-in-time or piecewise solution, and whether derivatives at switch times are one-sided. These are definitions in `Foundations/Dynamics.lean` and in each `Statement.lean`.
- **Instance specificity.** Several benchmark instances use fixed or normalized parameters. A theorem about one instance says nothing about other parameter values.
- **Premise gaps.** A premise left as an explicit `Prop` hypothesis is a premise, not a proved fact. `M1-C4` records one in its `premise_gaps` field.

That gap is meant to be closed by semantic review, not by tooling. The catalog carries a free-text `semantic_audit_record` field. For `statement_audited` entries the checker requires it to be non-empty, and for other entries it only checks that a present value is non-empty text. It does not validate the text, and the review itself cannot be reproduced from the repository. Treat the record as a pointer to a review, not as a result of this page's checks. [`AI-POLICY.md`](../AI-POLICY.md) states the review expected in addition to type-checking. When reading a result, treat the assumption structure as part of the theorem.

## Diagnosing failures

| Symptom | Cause |
|---|---|
| `[statement-hash] <file>: expected ..., found ...` | A locked statement changed, a locked file is missing (`<missing>`), or a matching file is not registered (`<unregistered>`). Revert the change, or update `scripts/statement_hashes.json` in the same reviewed commit |
| `[privacy-content] <file>: local path`, `token`, `private key`, `session link` | A forbidden pattern is in a file. Remove it from the file, not from the rule |
| `[privacy-filename]`, `[privacy-symlink]` | A credential-pattern file was committed, or a symlink points outside the repository |
| `[sorry]`, `[axiom]`, `[unsafe]`, `[native_decide]`, `[implemented_by]`, `[csimp]`, `[extern]`, `[import-all]` | Source policy violation, reported with file and line |
| `[import-boundary]` | A core file imports `ControlPaperLibAlpha`, `Papers`, `Conjectures` or `ComparatorChallenges` |
| `[set-option]` | A forbidden option value, for example `autoImplicit true` |
| `[mega-automation]` | A global automation attribute on a registered axiom |
| `[index] STATEMENTS.md` or `[index] PROOFS.md` | The table differs from the catalog. Regenerate the row from the entry |
| `entry_id mismatch`, `unbound annotations`, `missing, reused or invalid sidecar` | A sidecar and its entry disagree |
| `wrong defining module`, `expected a theorem`, `unapproved axiom`, `forbidden axiom` | Reported by `verify_axioms.sh`. The declaration is in another module, is not a theorem, or depends on an axiom outside the profile |
| `lake build` failure, or `[kernel] declaration verification failed` | The module does not compile, or a declaration failed the audit. The `verify_axioms.sh` output above that line names it |
| `PyYAML is required` | Install it with `pip install pyyaml` |

Because the checks fail closed, a partial state such as a half-edited catalog or index surfaces as an error rather than a silent pass. Fix the source of truth first, then the view.

## CI

`.github/workflows/ci.yml` runs on every push to `main` and on pull requests targeting `main`, with read-only repository permissions. It installs `elan`, runs `lake exe cache get`, then `bash scripts/build_all.sh`, `python3 -B scripts/check_repo.py` and `python3 -B scripts/self_test_ci.py --fast`, and caches `.lake/build` keyed on the toolchain, the Lake files and the commit. A pull request that changes the workflow file itself should be held for maintainer review, because workflow changes are not covered by these guards. That is project policy, not something the workflow can enforce.

## Reproducing a single result

```bash
scripts/verify_axioms.sh --profile standard_only \
  Papers.SampledDataCBF.Proof \
  Papers.SampledDataCBF.sampledDataCBF_critical_period_violation_proved
```

Pass `--profile megatheorems` for an entry that legitimately depends on a registered axiom, and `--check-statement` to audit a statement file. Add `--no-build` when the module is already built. Module and declaration names must be valid Lean identifiers. The script validates them before interpolating anything into Lean source, so a malformed name is rejected rather than compiled.


