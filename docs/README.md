# Documentation

> The English pages are authoritative. Chinese entry points: [`README.zh-CN.md`](../README.zh-CN.md) and [`ROADMAP.zh-CN.md`](../ROADMAP.zh-CN.md).

FormalControl's documentation is split by responsibility. Each page answers one kind of question and does not restate another's content. Quantitative claims trace back to their source: verified counts to [`formalization.yaml`](../formalization.yaml), and module names to the Lean files under `ControlPaperLib/`.

## Reading paths

**Control engineer or researcher.** Start with the [README](../README.md) for scope, core library coverage, and the Milestone 1 and Milestone 2 status. [`domains.md`](domains.md) lists, per domain, the modules, the registered theorems and the assumptions they are conditioned on. [`PROOFS.md`](../PROOFS.md) gives the exact declaration names, [`STATEMENTS.md`](../STATEMENTS.md) lists audited paper statements, open conjectures and comparator targets, and [`catalog/README.md`](../catalog/README.md) tracks remaining open foundation modules. [`ROADMAP.md`](../ROADMAP.md) describes planned work.

**Lean or Mathlib user.** [`architecture.md`](architecture.md) describes the layer boundaries, the two signature pillars (`DigitalImplementation` and `CertificateCheckers`) and the catalog schema. [`verification.md`](verification.md) gives the exact build and audit commands.

**Reviewer or sceptic.** [`verification.md`](verification.md) explains what the kernel audit establishes and what it cannot. [`AI-POLICY.md`](../AI-POLICY.md) states the review expected in addition to type-checking. The files under `ComparatorChallenges/` let a headline result be re-proved from a minimal statement.

**Contributor.** [`CONTRIBUTING.md`](../CONTRIBUTING.md) for the scope of contributions, [`AI-POLICY.md`](../AI-POLICY.md) for the integrity rules, [`domains.md`](domains.md) for where a topic belongs, and [`ROADMAP.md`](../ROADMAP.md) for the intake rules on outside code.

**AI agent.** Read [`AI-POLICY.md`](../AI-POLICY.md) and [`verification.md`](verification.md) before changing anything. The catalog in `formalization.yaml` is machine-readable and authoritative. The prose documents are derived from it. A locked `Statement.lean`, a file under `ComparatorChallenges/` and `DigitalImplementationAssumptions` are not to be altered by an automated proof-repair loop.

## Page index

| Page | Question it answers |
|---|---|
| [`../README.md`](../README.md) | What is FormalControl, and what has been verified? ([`中文`](../README.zh-CN.md)) |
| [`../ROADMAP.md`](../ROADMAP.md) | Where does the project stand, what comes next, and on what terms does it use outside work? ([`中文`](../ROADMAP.zh-CN.md)) |
| [`architecture.md`](architecture.md) | How is the repository structured, and what does each layer guarantee? |
| [`verification.md`](verification.md) | How do I reproduce every claim locally, and what do the checks reject and not establish? |
| [`domains.md`](domains.md) | What is in each of the 12 domains, and under which assumptions do the registered results hold? |
| [`../catalog/README.md`](../catalog/README.md) | Which classic control modules remain unformalized in the Foundation Catalog, and how do modules graduate? |
| [`../annotations/README.md`](../annotations/README.md) | What does an annotation sidecar record? |

## Single source of truth

| Fact | Authority |
|---|---|
| Entries, statuses, axiom profiles, declared theorems | [`formalization.yaml`](../formalization.yaml) |
| Remaining unformalized foundation modules and target theorems | [`catalog/domains/`](../catalog/README.md), schema in [`catalog/schema.yaml`](../catalog/schema.yaml) |
| Assumptions, premise gaps, references and overlap notes per entry | [`annotations/`](../annotations/README.md), format in [`annotations/schema.yaml`](../annotations/schema.yaml) |
| Theorem-level proof index (registry-checked view) | [`PROOFS.md`](../PROOFS.md) |
| Statement targets for papers, conjectures and comparators | [`STATEMENTS.md`](../STATEMENTS.md) |
| Registered axioms | [`ControlPaperLib/Megatheorems/registry.yaml`](../ControlPaperLib/Megatheorems/registry.yaml) |
| Domain taxonomy, typed | [`ControlPaperLib/Meta/Status.lean`](../ControlPaperLib/Meta/Status.lean) |
| Locked statement files | [`scripts/statement_hashes.json`](../scripts/statement_hashes.json) |
| Build and audit behavior | [`scripts/`](../scripts) and [`.github/workflows/ci.yml`](../.github/workflows/ci.yml) |

`scripts/check_repo.py` fails the build if an indexed row disagrees with the catalog on ID, domain, title, status, path, axiom profile or theorem set, so those fields cannot drift silently. Row order is not compared. The `domains.md` and `architecture.md` prose, and the annotation sidecars' free text, are checked by review, not by CI.
