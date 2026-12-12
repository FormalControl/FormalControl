# Architecture

> The English pages are authoritative. Chinese entry points: [`README.zh-CN.md`](../README.zh-CN.md) and [`ROADMAP.zh-CN.md`](../ROADMAP.zh-CN.md).

## Layers

FormalControl separates reusable control theory from per-paper work. The import direction is one-way and enforced.

```text
Mathlib v4.36.0  (pinned, external)
      │
ControlPaperLib/                  Domain-oriented core library (default Lake target)
      │   ├── <Domain>/            Modules, one directory per scientific domain
      │   ├── Meta/                Typed domain, entry kind, status, axiom profile
      │   └── Megatheorems/        Registered upstream axioms (registry only, empty)
      │
      ├── Papers/<PaperSlug>/      Statement.lean + Proof.lean for one paper or standard model
      ├── Conjectures/             Open-problem statements, no proofs
      └── ComparatorChallenges/    Statement targets with small imports, for independent re-proving

ControlPaperLibAlpha/             Incubator namespace; the core must not import it
catalog/                          Foundation Catalog (6 remaining open modules / 18 targets; YAML only, no Lean proofs)
```

**Core must not depend on the leaves.** `scripts/check_repo.py` rejects any `import` of `ControlPaperLibAlpha`, `Papers`, `Conjectures` or `ComparatorChallenges` from `ControlPaperLib/` or `ControlPaperLib.lean` (tag `[import-boundary]`). A result that a paper needs belongs in the core library; a paper may not become load-bearing for the library.

**Layer guarantees.**

| Layer | Guarantee |
|---|---|
| `ControlPaperLib/` | Reusable definitions and theorems (72 modules, 33,853 lines, 1,018 verified public theorems). No `sorry` or `admit`, no `axiom` outside `Megatheorems/`, no `unsafe`, `native_decide` or `implemented_by`, no import of the leaf layers. Built via the `ControlPaperLib.+` glob in `lakefile.toml` (`ControlPaperLib.lean` stays a minimal root anchor); every module is individually registered in `formalization.yaml` (`status: proved`) and kernel-audited under `standard_only` |
| `Papers/<Slug>/` | `Statement.lean` defines each headline claim as a `Prop` and is hash-locked (8 files). `Proof.lean` proves each claim as `<claim>_proved`. Registered `proved` declarations (M1: 16 theorems) are kernel-audited under `standard_only`; `statement_audited` suites (M2: 13 `Prop`s) are checked for declaration existence and defining module |
| `Conjectures/` | Open statements only (4 files), hash-locked, registered as `statement_audited` with `pending_proof`. The kernel audit checks that each declaration exists in its own module, not that it is true |
| `ComparatorChallenges/` | The M1 and M2 headline claims restated in self-contained files (8 files) for independent re-proving. Hash-locked and registered the same way as conjectures |
| `ControlPaperLib/Megatheorems/` | The only place an `axiom` may appear. Registered and audited. The registry is empty (`0` active axioms) |
| `ControlPaperLibAlpha/` | Experimental namespace. Currently holds only a README. `scripts/build_all.sh` builds it only when it contains `.lean` files |
| `catalog/` | Machine-readable roadmap of 6 remaining unformalized classic control modules (18 key theorem targets across 4 scientific domains, after 46 full graduations from the initial 52-entry launch; zero collisions with `ControlPaperLib/`). States intent, never proof |

## Domains and layers

The core library is organized in 12 registered domains: 10 scientific domains and two infrastructure namespaces (`Megatheorems`, `Meta`). For navigation and catalog organization they are grouped into four layers matching [`catalog/schema.yaml`](../catalog/schema.yaml). The grouping is documentation and catalog metadata only: `scripts/check_repo.py` validates the flat list of 12 names, not the layers.

| Layer | Domains |
|---|---|
| **1. Mathematical & Systems Foundations** | `Foundations`, `Composition` *(plus infrastructure `Megatheorems`, `Meta`)* |
| **2. Core Control Theory** | `Stability`, `Safety`, `OptimalControl` |
| **3. Uncertainty, Estimation & Verification** | `RobustAndAdaptive`, `Estimation`, `CertificateCheckers` |
| **4. Digital Implementation & Cyber-Physical Applications** | `DigitalImplementation`, `Applications` |

The layers are not a strict import order. `Foundations/NagumoAndInvariance.lean` imports `CertificateCheckers.Core` so that rational boxes can be shown forward invariant, and `Safety/ControlBarrierFunctions.lean` imports `DigitalImplementation.EventAndQuantization` for event schedules. Module-level imports are acyclic, as Lean requires. [`domains.md`](domains.md) lists the modules in each domain.

The domain list appears in four places: the `domains:` list in [`formalization.yaml`](../formalization.yaml), the `domain_enum:` list (10 scientific domains) in [`catalog/schema.yaml`](../catalog/schema.yaml), the `DOMAINS` constant in `scripts/check_repo.py`, and the enum `ControlPaperLib.Meta.Domain` in [`ControlPaperLib/Meta/Status.lean`](../ControlPaperLib/Meta/Status.lean). The checker compares `formalization.yaml` and `DOMAINS`; the Lean enum and catalog schema are kept in step by review.

## The two signature pillars

Two domains encode the repository's central claim: a control result is only as good as the implementation assumptions and the certificates behind it.

**`DigitalImplementation`: typed implementation hypotheses.** A continuous-time proof says nothing about a sampled controller unless the sampling, the actuator and the sensor are modelled. The domain provides them as data, so a theorem quantifies over them instead of assuming them silently:

- `SamplingSpec` (a positive period), `zohHold` and `zohSampledFeedback` for zero-order hold, with index and sample-time lemmas;
- `InputSaturationSpec` and `clampSat` for actuator limits, `ActuationDelaySpec` for delay, `MeasurementErrorSpec` for bounded measurement error;
- `DigitalImplementationAssumptions`, which bundles sampling, delay, saturation and measurement error, and `zohDelayedSaturatedControl`, the control signal that results;
- `EventTriggerSchedule` with `HasUniformMIET` and `IsZenoFree`, `UniformQuantizerSpec` with `quantizeVec`, and `PacketDropoutSpec` with `HasBoundedDropouts`;
- `ExactZOHDiscretization` for exact matrix-exponential ZOH sampling, Lyapunov contraction preservation and pathological harmonic-oscillator sampling, `PredictorFeedback` for Artstein input-delay reduction and continuous-history predictor feedback, and `TimeDelayStability` for Lyapunov–Krasovskii and Razumikhin stability over a bounded history plus a delay-independent linear LMI criterion.
- `SampledDataStabilization` and `BoundedControlStabilization` reuse `SamplingSpec`, `zohSampledFeedback`, `InputSaturationSpec` and `clampSatVec` as theorem arguments: the first transfers stability from an approximate (Euler) discrete-time model to the sampled loop under an explicit uniform-boundedness hypothesis on the controller family, and the second proves that every strictly unstable eigenvalue rules out global asymptotic stability under bounded inputs, and constructs bounded globally stabilizing feedback for stabilizable pairs whose spectrum lies in the closed left half-plane.

**`CertificateCheckers`: untrusted search, trusted checking.** Lyapunov matrices, barrier certificates and LMI witnesses are found by numerical solvers outside Lean. The solvers are not trusted. The checker takes the solver's answer as exact rational data, and the Lean kernel evaluates a decidable test whose soundness is a proved theorem:

- `RatLDLT` records `A = L D Lᵀ` with unit lower-triangular `L` and positive `d`. `RatLDLT.verify` returns `true` only if all three hold, and `RatLDLT.quadForm_nonneg` and `RatLDLT.realMatrix_posDef` turn that into positive semidefiniteness and definiteness over the reals;
- `RatContinuousLyapunovCert`, `RatDiscreteContractionCert`, `RatRayleighCert` and `RatSchurComplementCert` package Lyapunov, contraction, eigenvalue-bound and Schur-complement tests, each with a `sound` theorem;
- `RatInterval` and `RatBox` give interval arithmetic with membership-soundness lemmas (`mem_add`, `mem_mul`, `mem_sq` and others), `RatSOSCert` and `SOSCertificates` provide exact rational PSD `LDLᵀ` Gram SOS certificates, semialgebraic multipliers and polynomial Lie-derivative sublevel certificates, and `RationalProjection` certifies rational orthogonal projection and rounding of numerical Gram matrices;
- `SOSLyapunovBarrier` turns polynomial SOS certificates into global asymptotic Lyapunov stability and semialgebraic barrier safety, with exact rational checkers whose soundness is proved (`RatSOSLyapunovCert.sound`, `RatSOSBarrierCert.sound`, `RatRegionSOSCert.sound`), and `KrawczykEquilibrium` checks a rational Krawczyk inclusion that proves existence and uniqueness of an equilibrium together with local in-box exponential stability, using a common Lyapunov matrix checked at all `2^(n²)` vertices of an interval matrix box.

A concrete certificate is discharged by evaluating `verify = true` in the kernel (`decide +kernel`). That is kernel evaluation and adds no axiom. `native_decide`, which trusts compiled code, is rejected by the source scan. No solver code lives in this repository, so the trusted base is the Lean kernel plus the statement of each `sound` theorem.

## The catalog

[`formalization.yaml`](../formalization.yaml) is the authoritative machine-readable description of the repository. `scripts/check_repo.py` validates it and cross-checks it against [`STATEMENTS.md`](../STATEMENTS.md) and [`PROOFS.md`](../PROOFS.md). Those two Markdown files are views, not sources.

An entry records `id`, `title`, `domain`, `kind`, `path`, `status` and `axioms`, plus the declarations that back its status. This is the entry for `M1-C1`:

```yaml
- id: M1-C1
  title: "Sampled-Data (ZOH) Nonlinear Control Barrier Functions with Delay and Saturation"
  domain: Safety
  kind: paper
  path: Papers/SampledDataCBF
  annotation: annotations/m1_c1_sampled_data_cbf.yaml
  status: proved
  axioms: standard_only
  premise_gaps: []
  semantic_audit_record: "..."          # free text, not machine-validated
  audited_declarations:                  # the Statement.lean claims
    - Papers.SampledDataCBF.sampledDataCBF_zoh_interSample_invariance
    # ...
  verified_declarations:                 # the Proof.lean theorems, re-checked in the kernel
    - Papers.SampledDataCBF.sampledDataCBF_zoh_interSample_invariance_proved
    # ...
```

For a directory `path`, the checker reads `Proof.lean` of a `proved` entry (or the file named by `proof_path`) and `Statement.lean` of a `statement_audited` entry, and derives the Lean module name from that source path. `scripts/verify_axioms.sh` then requires every declaration to be defined in exactly that module and rejects any other with `wrong defining module`. An entry cannot claim a theorem it does not own.

### Taxonomies

| Field | Values |
|---|---|
| `domain` | the 12 registered domains: 10 scientific plus `Megatheorems` and `Meta` |
| `kind` | `core_library`, `alpha_library`, `paper`, `conjecture`, `comparator` |
| `status` | `planned`, `in_progress`, `statement_audited`, `proved` |
| `axioms` | `standard_only`, `megatheorems`, `pending_proof` |

The registry currently holds **92 entries** across four kinds: **72 `core_library`** entries (`CORE-01`–`CORE-72`, all `proved` under `standard_only`, **1,018** verified public theorems), **8 `paper`** entries (**4** proved Milestone 1 suites `M1-C1`–`M1-C4` with **16** theorems, plus **4** `statement_audited` Milestone 2 suites `M2-C1`–`M2-C4` with **13** `Prop`s), **4 `conjecture`** entries (`CONJ-01`–`CONJ-04`), and **8 `comparator`** entries (`COMP-C1`–`COMP-C4`, `COMP-M2-C1`–`COMP-M2-C4`) — totaling **1,034** kernel-verified theorems across **76** `proved` entries, **42** audited declarations across **16** `statement_audited` entries, and **20** SHA-256 locked statement files in [`scripts/statement_hashes.json`](../scripts/statement_hashes.json).

[`STATEMENTS.md`](../STATEMENTS.md) lists every `paper`, `conjecture` and `comparator` entry, plus any entry at `statement_audited`. [`PROOFS.md`](../PROOFS.md) lists every `proved` entry (`core_library` and `paper`). Each file holds exactly one table with a fixed header, because the checker parses them structurally.

### Foundation Catalog separation

The repository enforces a strict separation between verified/audited code and planned work (specified in [`catalog/schema.yaml`](../catalog/schema.yaml) and summarized in [`catalog/README.md`](../catalog/README.md)):

- **`formalization.yaml` (Verified Registry)** — authoritative record of proved or audited Lean code (**92** entries).
- **`catalog/domains/<Domain>.yaml` (Foundation Catalog)** — **6** remaining unformalized classic control modules (**18** key theorem targets: 0 Foundational, 0 Intermediate, 6 Hard) across **4** scientific domains (`Foundations`, `Stability`, `Safety`, `Applications`), after **46** full graduations into `formalization.yaml` from the initial 52-entry launch; `CertificateCheckers`, `Composition`, `DigitalImplementation`, `Estimation`, `OptimalControl` and `RobustAndAdaptive` are 100% graduated (zero path collisions with `ControlPaperLib/`). A module graduates by building under `ControlPaperLib/` via the `ControlPaperLib.+` glob in `lakefile.toml` (`ControlPaperLib.lean` remains a minimal root anchor), registering in `formalization.yaml` (`kind: core_library`, `status: proved`, `axioms: standard_only`), updating `PROOFS.md`, and being deleted from its catalog file (or narrowed to a non-colliding follow-up path) in the same PR.
- **`Conjectures/` (Open Problems)** — genuinely unresolved problems; never placed in `catalog/`.

### Annotation sidecars

Each paper entry may point to a sidecar in [`annotations/`](../annotations/README.md) through its `annotation` field. A sidecar is bound by `entry_id` and holds `background`, `physical_assumptions`, `digital_assumptions`, `premise_gaps`, `references` and `overlap_notes`, in the format given by `annotations/schema.yaml`. The checker rejects a sidecar whose `entry_id` does not match, whose `premise_gaps` differ from the entry's, or that no entry binds. Keeping this prose beside the entry, not inside the Lean file, lets the Lean source stay a statement and a proof.

## Anatomy of a paper suite

```text
Papers/SampledDataCBF/Statement.lean      def sampledDataCBF_zoh_interSample_invariance : Prop := ...
Papers/SampledDataCBF/Proof.lean          theorem sampledDataCBF_zoh_interSample_invariance_proved :
                                              sampledDataCBF_zoh_interSample_invariance := ...
ComparatorChallenges/SampledDataCBF.lean  the headline claims restated with a small import set
annotations/m1_c1_sampled_data_cbf.yaml   assumptions, premise gaps, references, overlap notes
```

The statement is written first and locked by SHA-256. The proof file may then change freely. Consequently a reader audits one short file to learn what was claimed, and the kernel confirms that the claim was proved. The comparator file lets a third party re-prove the same claim without reading the paper suite.

## Verification chain

```text
lean-toolchain            → pins Lean 4.36.0
lakefile.toml             → pins Mathlib v4.36.0, autoImplicit = false, five Lake libraries
scripts/build_all.sh      → lake build of every library target that has Lean sources
scripts/check_repo.py     → hash lock, hygiene, catalog, source policy, index sync, kernel audit
scripts/verify_axioms.sh  → Lean kernel axiom audit of named declarations
scripts/self_test_ci.py   → fault-injection self-test of the checks above
.github/workflows/ci.yml  → runs all of the above on pushes to main and PRs targeting main
```

`check_repo.py` and `verify_axioms.sh` fail closed on what they examine: an unparsable registry, an unknown status or an unresolvable module is an error, never a skip. The checker validates registry metadata for every entry but requires source files and audits declarations only for `proved` and `statement_audited` entries. See [`verification.md`](verification.md) for what each guard rejects and what it cannot establish.

## Assumption discipline

Physical and digital content is encoded as data, not as prose. A module that relies on a model or an approximation declares a structure whose fields carry the restrictions, and the theorem quantifies over that structure. Examples in the tree are `DigitalImplementationAssumptions`, `ExothermicCSTR`, `MicrogridDroopModel`, `PortHamiltonian`, `LTISystem`, `ControlAffineSystem` and `Papers.RobustTubeMPC.TubeData`.

[`AI-POLICY.md`](../AI-POLICY.md) states the rule: sampling intervals, zero-order hold, actuation delays, input bounds, model uncertainty and numerical tolerances are explicit typed hypotheses, never hidden inside definitions.

A premise that a theorem cannot discharge is recorded as a `premise_gaps` item in both the catalog entry and its sidecar. `M1-C4` has one: the continuous Brockett obstruction takes `BrouwerInwardSurjectivity`, a boundary-homotopy form of the Brouwer degree principle, as an explicit `Prop` premise. The invertible-C¹-linearization obstruction and the three-dimensional Aizerman counterexample in the same entry are unconditional.

This is the layer where a control result can be wrong while Lean is right. A theorem about the wrong model, or under hypotheses that no real plant satisfies, passes the kernel. Statements, assumption structures and source references therefore need review independent of the kernel check; see [`verification.md`](verification.md).

## Axiom control

Permitted axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. Anything else must be registered in [`ControlPaperLib/Megatheorems/registry.yaml`](../ControlPaperLib/Megatheorems/registry.yaml) with a name and module under `ControlPaperLib.Megatheorems.`, a `reference`, a `justification`, a `review_record` and a `discharge_status`. Two guards apply:

- `scripts/verify_axioms.sh` computes the transitive axiom set of each named theorem in the Lean environment. It rejects `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` under every profile. Under `standard_only` it rejects every axiom outside the three standard ones. Under `megatheorems` it also admits registered axioms whose `discharge_status` is not `discharged` and that are defined in their registered module.
- `scripts/check_repo.py` rejects any `axiom` declaration outside `ControlPaperLib/Megatheorems/`, and rejects global automation attributes (`simp`, `grind`, `aesop`, `instance`, `default_instance`) on axioms inside it. The attribute scan is name-based and does not resolve aliases, so it narrows the risk of implicit use of a registered axiom without eliminating it.

The registry is currently empty (`axioms: []`), so every registered `proved` theorem depends only on the three standard axioms.

