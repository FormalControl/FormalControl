# FormalControl Foundation Catalog

This directory is the roadmap of classic control-theory modules that have
**not yet been formalized in Lean 4**. Each entry is a self-contained
mathematical result that a contributor can claim, prove, and register in the
repository. Nothing in this directory is claimed to be proved.

The machine-readable format is specified in [`schema.yaml`](schema.yaml). The
design follows the Foundation Catalog of the sister project
[FormalChem](https://github.com/FormalChem/FormalChem).

## Why a separate catalog

| Layer | Location | What it holds |
|---|---|---|
| **Foundation Catalog** | `catalog/domains/<Domain>.yaml` | Known textbook and published control-theory results with no Lean 4 formalization in this repository yet. Intent, not evidence. |
| **Verified Registry** | `formalization.yaml` | Authoritative registry of proved or audited Lean code. Statuses and axiom profiles are checked by `scripts/check_repo.py`. |
| **Conjecture Track** | `Conjectures/` | Genuinely unresolved problems. They never belong in the catalog. |

A module must never appear in the catalog and in the registry at the same
time. The catalog only lists modules whose `target_path` does not exist under
`ControlPaperLib/`; results already formalized there (for example Lyapunov and
ISS bounds, passivity and small-gain, continuous and sampled-data CBFs, finite
horizon LQR and the MPC shift argument, Luenberger observers and separation,
LMI/S-procedure/circle criterion, rational LDL^T certificates) appear in
`prerequisites` instead.

## Coverage

From an initial launch of 52 entries across **10 domains** in four layers, **23**
entries have fully graduated into [`formalization.yaml`](../formalization.yaml)
and **6** have completed first-stage foundation modules while retaining their
remaining unformalized follow-up targets here (`CAT-FOUND-001`, `CAT-DIG-001`,
`CAT-DIG-004`, `CAT-ROBUST-003`, `CAT-ROBUST-004`, `CAT-APP-003`). The catalog
currently tracks **29 remaining open modules** and **87 key theorem targets**
(0 Foundational, 1 Intermediate, 28 Hard). The layers group domains for
readers; they do not merge Lean namespaces, and each domain keeps its own
directory under `ControlPaperLib/`.

| Layer | Name | Domains |
|---|---|---|
| 1 | Mathematical & Systems Foundations | Foundations, Composition |
| 2 | Core Control Theory | Stability, Safety, OptimalControl |
| 3 | Uncertainty, Estimation & Verification | RobustAndAdaptive, Estimation, CertificateCheckers |
| 4 | Digital Implementation & Cyber-Physical Applications | DigitalImplementation, Applications |

| Domain | Layer | Modules | Foundational | Intermediate | Hard | Key theorem targets |
|---|---:|---:|---:|---:|---:|---:|
| Foundations | 1 | 3 | 0 | 0 | 3 | 9 |
| Composition | 1 | 1 | 0 | 0 | 1 | 3 |
| Stability | 2 | 3 | 0 | 0 | 3 | 9 |
| Safety | 2 | 1 | 0 | 0 | 1 | 3 |
| OptimalControl | 2 | 2 | 0 | 0 | 2 | 6 |
| RobustAndAdaptive | 3 | 5 | 0 | 1 | 4 | 15 |
| Estimation | 3 | 4 | 0 | 0 | 4 | 12 |
| CertificateCheckers | 3 | 2 | 0 | 0 | 2 | 6 |
| DigitalImplementation | 4 | 5 | 0 | 0 | 5 | 15 |
| Applications | 4 | 3 | 0 | 0 | 3 | 9 |
| **Total** | | **29** | **0** | **1** | **28** | **87** |

Every number is computed from `catalog/domains/*.yaml`; each module carries
exactly three `key_theorems`.

### Difficulty grades

- **Foundational**: direct consequences of definitions and standard Mathlib
  analysis, algebra or linear algebra. A reasonable first contribution.
- **Intermediate**: a nontrivial construction or a multi-step argument,
  typically building on one or two existing modules.
- **Hard**: research-level formalization with substantial measure theory,
  topology, functional analysis, or a long chain of dependencies.

## Overlap policy

Entries avoid duplicating public Lean work. In particular they exclude
continuous control barrier functions, nominal nonlinear MPC, the SISO
Kalman-Yakubovich-Popov lemma, CARE/DARE, the Pontryagin maximum principle and
LQG (google-deepmind/formal-papers), and basic linear systems, Hautus tests,
Kalman decomposition, LaSalle, converse Lyapunov theorems, contraction theory
and Lur'e multiplier certificates (AnandGokhale/LeanForControl). Write proofs
from the cited primary references. Do not copy or translate code from any
GPL-3.0 project.

## How to claim and graduate a module

1. **Pick an entry**, for example `CAT-ROBUST-003` in
   `catalog/domains/RobustAndAdaptive.yaml` (or `CAT-CERT-002` in
   `catalog/domains/CertificateCheckers.yaml`). Open an issue or comment on a
   tracking issue so the claim is visible. `Foundational` entries—or
   `Intermediate` entries when no `Foundational` entries remain—are the easiest
   start.
2. **Check the prerequisites.** Every `ControlPaperLib.*` item in
   `prerequisites` already exists. A list that is exactly `["Mathlib"]` means no
   in-repository dependency. Dependencies on other catalog entries are named by
   `id` in `scope_notes`; claim those first. Read `scope_notes` before
   starting: the assumptions and non-claims are part of the contract.
3. **Write the proof** at the entry's `target_path`, with zero `sorry`, zero
   custom axioms, and Mathlib as the only dependency.
4. **Register the module** in the same pull request: place the file under
   `ControlPaperLib/` so it builds automatically via the `ControlPaperLib.+`
   library glob in `lakefile.toml` (`ControlPaperLib.lean` remains a minimal
   root anchor), add a `formalization.yaml` record (`kind: core_library`,
   `status: proved`, `axioms: standard_only`, with `verified_declarations`),
   update `PROOFS.md`, and delete the entry from the domain file (or narrow it
   to a non-colliding follow-up module path if only a subset of the original key
   theorems was formalized).
5. **Verify locally** with `bash scripts/build_all.sh` and
   `python3 -B scripts/check_repo.py`.

## Adding new entries

- Use the eight per-record keys in the order `id`, `title`, `target_path`,
  `difficulty`, `prerequisites`, `primary_reference`, `key_theorems`,
  `scope_notes`. The record's `domain` comes from the file header.
- Follow `CAT-<PREFIX>-<NNN>` with the domain prefix from `schema.yaml`, and a
  `target_path` under `ControlPaperLib/<Domain>/` that does not exist yet.
- Write exactly three `key_theorems`, each self-contained and falsifiable.
- Cite one verifiable `primary_reference`: textbook or peer-reviewed paper with
  author, title, edition or journal, year, and pages or chapter where known.
  Do not cite preprint identifiers.
- Put modelling assumptions and explicit non-claims in `scope_notes`.
- Never renumber or reuse an identifier.

## License

Catalog metadata is contributed under the repository license (Apache-2.0). See
`LICENSE` and `CITATION.cff` at the repository root.
