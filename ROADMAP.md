# FormalControl Roadmap

> 中文版： [`ROADMAP.zh-CN.md`](ROADMAP.zh-CN.md)。English is authoritative.

FormalControl builds a machine-checked Lean 4 foundation for control theory, cyber-physical safety and certified control engineering. This page records where the project is, what it plans next, and the terms on which it uses outside work. Verified content and per-domain detail live in [`README.md`](README.md), [`docs/domains.md`](docs/domains.md) and [`PROOFS.md`](PROOFS.md).

The scientific scope is **10 domains**: `Foundations`, `Stability`, `Composition`, `Safety`, `OptimalControl`, `RobustAndAdaptive`, `Estimation`, `CertificateCheckers`, `DigitalImplementation` and `Applications`. Together with the infrastructure namespaces `Megatheorems` and `Meta` they make **12 registered domains**, listed in [`formalization.yaml`](formalization.yaml) and mirrored in [`ControlPaperLib/Meta/Status.lean`](ControlPaperLib/Meta/Status.lean).

### Domain layers

For navigation, the repository groups the 10 scientific domains (plus infrastructure namespaces `Megatheorems` and `Meta`) into four layers matching [`catalog/schema.yaml`](catalog/schema.yaml). The same grouping is used in [`README.md`](README.md), [`docs/architecture.md`](docs/architecture.md) and [`docs/domains.md`](docs/domains.md). It is documentation and catalog organization only; `scripts/check_repo.py` validates the flat list of 12 names.

| Layer | Domains |
|---|---|
| **1. Mathematical & Systems Foundations** | `Foundations`, `Composition` *(plus infrastructure `Megatheorems`, `Meta`)* |
| **2. Core Control Theory** | `Stability`, `Safety`, `OptimalControl` |
| **3. Uncertainty, Estimation & Verification** | `RobustAndAdaptive`, `Estimation`, `CertificateCheckers` |
| **4. Digital Implementation & Cyber-Physical Applications** | `DigitalImplementation`, `Applications` |

Two domains are the project's signature pillars: `CertificateCheckers` (Layer 3) and `DigitalImplementation` (Layer 4). `DigitalImplementation` turns sampling, zero-order hold, actuation delay, input saturation, event triggers, quantization and packet dropout into typed hypotheses, so a theorem about a digital loop names its assumptions. `CertificateCheckers` keeps numerical search outside the trusted base: an external solver proposes exact rational data, and the Lean kernel checks it against a proved soundness theorem.

---

## Ecosystem positioning and upstream evaluation

FormalControl is designed to interoperate with the Lean 4 scientific ecosystem rather than fragment it, and to be explicit about what has actually been checked. Those two commitments are in tension, so the resolution is a fixed intake procedure whose outcome is public.

### Intake and independent reproduction policy

These rules govern new dependencies, adapted code and claims of upstream verification.

1. **License and provenance.** An explicit Apache-2.0, MIT or BSD license in the upstream repository, with a pinned commit SHA recorded in an `ATTRIBUTION.md` or `NOTICE` file. Unstated licenses, copyleft licenses and non-commercial or AI-restricted terms are excluded. Exclusion is a technical compatibility statement, not a judgement about the work.
2. **Independent semantic review.** A reviewer with no history in the upstream project checks the definitions and theorem statements against the underlying control theory and mathematics, looking for hidden hypotheses, degenerate definitions, unstated premises and conceptual drift.
3. **Local reproduction and kernel audit.** FormalControl builds the pinned commit locally and re-verifies it: theorem kinds, defining modules, the `standard_only` axiom set, and the absence of `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]` and `@[extern]`. Files that legitimately contain `sorry` are excluded, not excused.
4. **Auditable size.** A certificate too large to review meaningfully is not merged, however impressive. The repository stays a library a reader can inspect.
5. **Honest status.** A project that has not passed steps 1 to 3 is described as reported upstream, with no implication of verification. Work that has passed but is not peer-reviewed is additionally marked as a preprint.

### Current dependencies

| Upstream | License | Status |
|---|---|---|
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) `v4.36.0` | Apache-2.0 | Pinned foundation. The commit SHA is in `lake-manifest.json`, and precompiled oleans come from `lake exe cache get` |

Nothing else is a direct dependency. `lake-manifest.json` also lists the packages Mathlib itself requires, which FormalControl does not use directly. Every project named below is **tracked for evaluation** and is described according to what its own public repository reports. None has been independently reproduced or kernel-audited here.

### Evaluation candidates

- **Control — [`AnandGokhale/LeanForControl`](https://github.com/AnandGokhale/LeanForControl)** (Apache-2.0). Its repository describes a Lean 4 and Mathlib formalization of linear systems and control theory, with source directories that include `Analysis`, `Comparison`, `Contraction`, `LinearSystems`, `MatrixAlgebra`, `NeuralNetworks`, `ODEs`, `Stability` and `Systems`, no custom axioms, and a proved Picard–Lindelöf theorem. **Boundary:** FormalControl does not reimplement ODE existence and uniqueness or neural-network analysis, and it imports no code from that project. The two overlap in topic on basic Lyapunov stability and linear systems. FormalControl states those results for its own forward-solution semantics (`IsForwardSolutionIci` and related predicates) and concentrates on typed digital-implementation hypotheses, exact rational certificate checkers, compositional passivity and small gain, and sampled-data safety. A bridge, if any, would follow the intake policy above.
- **General mathematics — [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)** (Apache-2.0). Reported to provide `PaperLib`, a shared library of general mathematics (its directories include `Dynamics`, `LinearAlgebra`, `NumericalAnalysis`, `Optimization` and `Probability`) and per-paper formalizations. **Boundary:** FormalControl does not duplicate general-purpose mathematics. It formalizes control-specific results on top of Mathlib. `PaperLib` states some well-known theorems as tagged declarations backed by private axioms. FormalControl's `Megatheorems` namespace has the same purpose, but it is governed by its own registry and checks, and importing `PaperLib` declarations would bring their axioms into the audit under intake rule 3.
- **Physics and PDE tooling — [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib), [`lean-dojo/PDEAtlas`](https://github.com/lean-dojo/PDEAtlas), [`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean)** (Apache-2.0 per each repository's license metadata). Named in the README as interoperation targets. FormalControl does not depend on them. Any reuse would follow each repository's own license and `NOTICE` files, and the intake policy above.
- **Sister project — [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)** (Apache-2.0). FormalControl follows its documentation and audit conventions. The exothermic CSTR benchmark is a joint benchmark with it. FormalControl does not import FormalChem. Chemistry-specific modeling stays there, and FormalControl keeps only the control-side model.
- **Companion engine — [`FormalControl/FormalControlGen`](https://github.com/FormalControl/FormalControlGen)**. Described by its repository as a compositional controller synthesis, numerical certificate search and simulation-verification engine built on FormalControl. It is outside this repository's trust base: whatever it finds is data, and it counts only after `CertificateCheckers` accepts it.

### Excluded works

- **[`duckki/kalman-filter-lean`](https://github.com/duckki/kalman-filter-lean)** is licensed GPL-3.0. Its copyleft terms are incompatible with this repository's Apache-2.0 distribution, so it is excluded as a dependency and as a source for adaptation. The Kalman filtering in `Estimation` (`IntermittentKalmanFilter.lean`) is written independently from the literature.
- **Datasets under non-commercial or AI-training-restricted terms** are excluded and stay out of the tree.

### License hygiene

New direct code reuse and new Lake dependencies require a permissive, compatible license (Apache-2.0, MIT or BSD) and completion of the evaluation above. Reference-only works are cited, never copied. Every case is recorded in the table or list that applies to it, so the licensing position of any file in the repository can be traced to a specific statement. [`AI-POLICY.md`](AI-POLICY.md) states the same rule for contributors.

### What FormalControl does not do

FormalControl is not a numerical solver, a controller-synthesis tool or a wrapper around another project's results. It builds definitions that several results reuse (forward solutions, comparison functions, invariance, passivity, certificates) and keeps every digital and physical approximation visible as a typed hypothesis. A result that restates one textbook identity in isolation is accepted only where it anchors a reusable interface. A verified theorem is not a validation of a plant or a hardware design; it is a statement about a stated model.

---

## Current position (`v0.9`)

[`formalization.yaml`](formalization.yaml) currently holds **98 entries** (**86 `proved`** with **1,135 kernel-verified theorems**, all `standard_only`, and **12 `statement_audited`** with **29 audited declarations**; **20** statement files are SHA-256 locked in [`scripts/statement_hashes.json`](scripts/statement_hashes.json)). Milestones 1 and 2 are both complete: all eight paper suites `M1-C1`–`M1-C4` and `M2-C1`–`M2-C4` are registered as `proved` with zero `sorry`.

| Track | Scope | Status |
|---|---|---|
| **Core library (`ControlPaperLib/`)** | 78 `core_library` modules (`CORE-01`–`CORE-78`, 40,897 lines, **1,106** verified public theorems) across all **10/10** scientific domains + `Meta`, including the `CertificateCheckers` and `DigitalImplementation` pillars. `Megatheorems/registry.yaml` has 0 active axioms | **`proved`**, `standard_only` |
| **Milestone 1** (`v0.1`) — digital safety, compositional stability, certificate checkers, classical obstructions | `M1-C1` sampled-data CBF with delay and saturation (3 theorems); `M1-C2` port-Hamiltonian interconnection, negative-feedback passivity and ISS small gain (4); `M1-C3` rational certificate checkers on a CSTR, a microgrid droop model and a robot safety filter (4); `M1-C4` Brockett obstructions and a three-dimensional Aizerman counterexample (5). **16** headline theorems | **`proved`**, `standard_only` |
| **Milestone 2** (`v0.2`, completed in `v0.9`) — event-triggered control, observer-based safety, switched systems, tube MPC | `M2-C1` to `M2-C4`: **13** theorems across four suites (3 + 3 + 3 + 4), each proved in a `Proof.lean` of the suite after its statement was cross-model audited and SHA-256 locked. About 800 lines of proof code, no change to any locked statement, and every theorem kernel-audited under `standard_only`. The comparator files `COMP-M2-C1`–`COMP-M2-C4` restate the same claims and remain `statement_audited` | **`proved`**, `standard_only` |
| **Conjecture bank** | `CONJ-01` static output feedback complexity, `CONJ-02` homogeneous Lyapunov degree and SOS converse, `CONJ-03` joint spectral radius finiteness, `CONJ-04` CLF-CBF compatibility. **8** audited declarations across 4 locked files | **`statement_audited`** |
| **Comparator challenges** | `COMP-C1`–`COMP-C4` (8 declarations) and `COMP-M2-C1`–`COMP-M2-C4` (13 declarations): **21** audited declarations across 8 locked files restating M1 and M2 headline claims with small imports | **`statement_audited`** |
| **Foundation Catalog (`catalog/`)** | **1** remaining unformalized classic control module (**3** key theorem targets: 0 Foundational, 0 Intermediate, 1 Hard) in **1** scientific domain (`Applications`: `CAT-APP-005`, Coron's general driftless stabilization theorem), after **51** full graduations into `formalization.yaml` from the initial 52-entry launch. `Foundations`, `Stability`, `Composition`, `Safety`, `OptimalControl`, `RobustAndAdaptive`, `Estimation`, `CertificateCheckers` and `DigitalImplementation` are 100% graduated (zero collisions with `ControlPaperLib/`). See [`catalog/README.md`](catalog/README.md) | live roadmap |

Detailed module-level results and assumptions are in [`docs/domains.md`](docs/domains.md). Theorem-level records are in [`PROOFS.md`](PROOFS.md).

## Planned work

The items below are intentions, not commitments. No dates are set. Anything not yet in the tree is stated as such in [`docs/domains.md`](docs/domains.md) and [`catalog/README.md`](catalog/README.md).

1. **Define Milestone 3.** With Milestone 2 proved, the next suites are chosen from two evidence sources rather than announced in advance: the remaining Foundation Catalog entry, and the limitations recorded in each suite's annotation sidecar. Those recorded gaps include a conservative comparison bound for the event-triggered dwell time, a classical-solution assumption for the observer error trajectory, a switch count anchored at zero in the average-dwell-time estimate, and plant-level bounds (measurement error, actuation delay, finite precision, disturbances between samples) that the tube MPC results leave to the user. A suite follows the same two-stage route as Milestones 1 and 2: a `Statement.lean` is cross-model audited and hash-locked first, and only a `Proof.lean` that passes the `standard_only` kernel audit moves the entry to `proved`. Nothing is added to `PROOFS.md` before that.
2. **Graduate the remaining Foundation Catalog entry.** All 78 existing `core_library` modules are individually registered and kernel-audited in `formalization.yaml`. From the initial 52-entry catalog launch, 51 entries have fully graduated; **1** open module (**3** target theorems) remains in [`catalog/domains/Applications.yaml`](catalog/README.md): `CAT-APP-005`, Coron's general existence theorem for driftless LARC systems on `ℝⁿ`, narrowed to the part not covered by `UnicycleTimeVaryingStabilization.lean`. Catalog entries avoid duplication of public Lean repositories. Each graduating module builds under `ControlPaperLib/` via the `ControlPaperLib.+` glob in `lakefile.toml`, registers in `formalization.yaml` (`status: proved`, `axioms: standard_only`), updates `PROOFS.md`, and is removed from `catalog/` (or narrowed to a non-colliding follow-up path) in the same PR.
3. **Discharge the `M1-C4` premise.** The continuous Brockett obstruction takes `BrouwerInwardSurjectivity` as an explicit premise. Proving it, or replacing it by an available library result, would remove the `premise_gaps` entry. The other results in `M1-C4` are unconditional.
4. **Keep the conjecture bank honest.** The four conjectures remain open statements. New ones are added only after a statement review, and no conjecture is described as resolved until a proof or disproof passes the kernel audit.
5. **Use the incubator namespace.** `ControlPaperLibAlpha/` is for experimental modules. The stable core must not import it, and a module is promoted into `ControlPaperLib/` only when it meets the core guarantees in [`docs/architecture.md`](docs/architecture.md).
6. **Formalize the external-solver handoff.** `FormalControlGen` searches for controllers and certificates outside Lean, and everything it returns is untrusted data until a `CertificateCheckers` module accepts it. The open work is a documented, versioned format for that handoff — exact rational certificate data plus the entry identifiers it is meant to discharge — so that solver output can be checked without a bespoke script per project. No solver code enters this repository.
7. **Keep `Megatheorems` empty unless forced.** An upstream textbook result may be registered as an axiom only with a reference, a justification and a review record, and with a plan to discharge it.

## Contributing

[`CONTRIBUTING.md`](CONTRIBUTING.md) lists what contributions are welcome. [`AI-POLICY.md`](AI-POLICY.md) states the integrity rules, which apply equally to human and AI-assisted work: zero `sorry` for claimed proofs, transitive axiom auditing, immutable locked statements, explicit digital and physical assumptions, and license hygiene. A pull request that adds a statement, comparator or conjecture file must register its digest in `scripts/statement_hashes.json` in the same change, because `scripts/check_repo.py` rejects an unregistered file.

