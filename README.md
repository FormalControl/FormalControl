# FormalControl & ControlPaperLib

**FormalControl** is an open-source initiative to build a rigorous, interoperable, machine-checked foundation for **control theory, cyber-physical safety, and certified control engineering** in **Lean 4** (built on Mathlib `v4.36.0`).

Its core reusable library is **`ControlPaperLib`**.

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) · Roadmap: [`ROADMAP.md`](ROADMAP.md) · Foundation Catalog: [`catalog/README.md`](catalog/README.md) · Documentation: [`docs/README.md`](docs/README.md)</sub>

> **Status (`v0.2` — Core Foundation + Milestone 1 Proved + Milestone 2 Audited + Foundation Catalog Live):** **202 kernel-verified theorems** across **21 `proved` entries** in [`formalization.yaml`](formalization.yaml) (**17** `core_library` modules spanning **10/10** scientific domains + `Meta`, `3,623` lines, **186** public theorems; plus **4** Milestone 1 paper suites `M1-C1`–`M1-C4`, **16** headline theorems), all compiling cleanly under Lean `v4.36.0` with **zero `sorry`** and `standard_only` transitive axioms. In addition, **16 `statement_audited` entries** (**4** Milestone 2 statement suites `M2-C1`–`M2-C4` with **13** cross-model-audited `Prop`s, **4** open conjectures `CONJ-01`–`CONJ-04`, and **8** standalone `ComparatorChallenges/`) bring the registry to **37 total entries** with **20** statement files SHA-256 locked in [`scripts/statement_hashes.json`](scripts/statement_hashes.json), backed by a **28-case** fault-injection CI and a **52-module** Foundation Catalog ([`catalog/`](catalog/README.md)) across all 10 domains.

---

## Vision & Design Principles

FormalControl follows an **open, interoperable, future-proof, and uncompromisingly rigorous** philosophy aligned with its sister project [FormalChem](https://github.com/FormalChem/FormalChem) and leading Lean 4 scientific ecosystems:

- **Open Interoperability (Apache-2.0 / MIT)**: Designed to complement and interoperate cleanly with [Mathlib](https://github.com/leanprover-community/mathlib4), [Physlib](https://github.com/leanprover-community/physlib), [LeanForControl](https://github.com/AnandGokhale/LeanForControl), [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), [PDEAtlas / SymLean](https://github.com/lean-dojo/PDEAtlas), and [FormalChem](https://github.com/FormalChem/FormalChem).
- **Explicit `DigitalImplementationAssumptions`**: Unlike purely idealized continuous-time proofs, FormalControl explicitly models sampling period $T_s$, zero-order hold (ZOH), actuation delay, input saturation, measurement error, event triggers, quantization, and packet dropouts as typed hypotheses rather than hidden assumptions.
- **External-Solver-to-Lean `CertificateCheckers`**: Separates untrusted numerical search (Python / SDP / SOS / QP solvers finding Lyapunov matrices, barrier certificates, or LMI witnesses) from trusted **Lean 4 kernel verification** (exact rational $LDL^\top$, SOS polynomial identities, interval-ball arithmetic, and Rayleigh/Schur LMI checkers).
- **Strict Kernel Integrity**: Zero `sorry`, transitive `#print axioms` auditing (`propext`, `Classical.choice`, `Quot.sound` only, plus strictly audited `Megatheorems`, currently empty), SHA-256 locked statements, 28-case fault-injection CI benchmarks, and standalone `ComparatorChallenges/`.

---

## Repository Architecture

```text
FormalControl/
├── README.md                        # English overview (authoritative)
├── README.zh-CN.md                  # Chinese overview
├── ROADMAP.md / ROADMAP.zh-CN.md    # Project roadmap & upstream intake policy
├── LICENSE                          # Apache-2.0
├── CITATION.cff
├── AI-POLICY.md                     # Standards for AI-assisted formalization & semantic auditing
├── CONTRIBUTING.md
├── formalization.yaml               # Machine-readable verified/audited registry (37 entries, schema 0.4)
├── STATEMENTS.md                    # Index of audited formal statements, conjectures & comparators
├── PROOFS.md                        # Index of kernel-verified (zero-sorry) proofs (202 theorems)
├── ControlPaperLib/                 # Core reusable Lean 4 control library (17 modules, 3,623 lines, 186 theorems)
│   ├── Foundations/                 # Forward ODE flows, K/K_inf/KL, Gronwall, LTI/Gramians/Schur, Nagumo, discrete RPI
│   ├── Composition/                 # Dissipativity storage algebra, port-Hamiltonian skew interconnection, passivity, small-gain
│   ├── Stability/                   # Continuous/discrete Lyapunov stability, ISS, switched average-dwell-time stability
│   ├── Safety/                      # Control-affine CBFs (continuous, ZOH, piecewise, robust) & half-space safety filter
│   ├── OptimalControl/              # Finite-horizon Bellman verification, receding-horizon MPC descent, discrete LQR Riccati
│   ├── RobustAndAdaptive/           # S-procedure, polytopic LMI stability/contraction, circle criterion, disturbance bounds
│   ├── Estimation/                  # Continuous/discrete Luenberger observers, quantized/noisy ISS bounds, separation principle
│   ├── CertificateCheckers/         # Exact rational LDL^T, SOS, interval/box, Rayleigh, Lyapunov, contraction & Schur checkers
│   ├── DigitalImplementation/       # Typed ZOH, delay, saturation, measurement error, event triggers, quantization & dropouts
│   ├── Applications/                # Benchmarks: CSTR, microgrid droop LMI, Brockett integrator/unicycle, double integrator, boost converter
│   ├── Megatheorems/                # Audited upstream textbook axioms (registry.yaml currently has 0 active axioms)
│   └── Meta/                        # Typed domain, entry kind, proof status, and axiom profile contracts
├── ControlPaperLibAlpha/            # Incubator namespace (never imported by ControlPaperLib)
├── Papers/                          # Per-paper Statement.lean & Proof.lean suites (4 proved M1 + 4 audited M2)
├── Conjectures/                     # Open problems in control theory (SOF, JSR, Lyapunov degree, CLF-CBF)
├── ComparatorChallenges/            # Self-contained verification targets for headline theorems (8 files)
├── annotations/                     # Per-entry assumptions, premise gaps, references & overlap sidecars
├── catalog/                         # Foundation Catalog: 52 planned classic control modules across 10 domains
├── docs/                            # Architecture, verification model, and per-domain catalogue
└── scripts/                         # CI: build, hash lock (20 files), #print axioms & 28-case fault injection
```

---

## 4-Layer Domain Coverage

The 10 scientific domains (plus infrastructure namespaces `Megatheorems` and `Meta`) are grouped into four layers matching [`catalog/schema.yaml`](catalog/schema.yaml) and [`docs/domains.md`](docs/domains.md):

| Layer | Domain | Core Modules | Proved Entries | Audited Entries | Verified Theorems | Catalog Planned |
|---|---|---:|---:|---:|---:|---:|
| **1. Mathematical & Systems Foundations** | `Foundations` | 5 | 5 | 0 | 62 | 5 |
| | `Composition` | 1 | 2 | 1 | 17 | 5 |
| | `Megatheorems` *(infra)* | 0 | 0 | 0 | 0 | — |
| | `Meta` *(infra)* | 1 | 1 | 0 | 2 | — |
| **2. Core Control Theory** | `Stability` | 1 | 2 | 6 | 13 | 6 |
| | `Safety` | 1 | 2 | 2 | 14 | 5 |
| | `OptimalControl` | 1 | 1 | 2 | 10 | 5 |
| **3. Uncertainty, Estimation & Verification** | `RobustAndAdaptive` | 1 | 1 | 0 | 8 | 5 |
| | `Estimation` | 1 | 1 | 2 | 5 | 5 |
| | `CertificateCheckers` | 2 | 3 | 1 | 33 | 4 |
| **4. Digital Implementation & Cyber-Physical Applications** | `DigitalImplementation` | 2 | 2 | 2 | 25 | 6 |
| | `Applications` | 1 | 1 | 0 | 13 | 6 |
| **Total** | **10 scientific + 2 infra** | **17** | **21** | **16** | **202** | **52** |

---

## Paper Suites (Milestone 1 Proved & Milestone 2 Audited)

See [`PROOFS.md`](PROOFS.md) for all 202 kernel-verified theorems and [`STATEMENTS.md`](STATEMENTS.md) for all audited statements, conjectures, and comparator challenges.

| ID | Suite | Scope | Status |
|---|---|---|---|
| `M1-C1` | `Papers/SampledDataCBF` | Sampled-data (ZOH) + delay/saturation nonlinear CBF inter-sample forward invariance & critical sampling-period violation counterexample (3 theorems) | `proved` (`standard_only`) |
| `M1-C2` | `Papers/CompositionalStability` | Port-Hamiltonian skew-symmetric interconnection, closed-loop negative-feedback passivity, and nonlinear ISS Small-Gain Theorem (4 theorems) | `proved` (`standard_only`) |
| `M1-C3` | `Papers/CertifiedEngineering` | Rational $LDL^\top$/SOS/interval certificate checker applied to exothermic CSTR thermal-runaway safety (joint benchmark with `FormalChem`), microgrid droop LMI stability, and robotic arm obstacle-avoidance safety filters (4 theorems) | `proved` (`standard_only`) |
| `M1-C4` | `Papers/ClassicalObstructions` | Brockett's necessary condition for smooth stabilization (nonholonomic robots) and 3D Aizerman conjecture counterexample (5 theorems; continuous Brockett takes `BrouwerInwardSurjectivity` as an explicit premise) | `proved` (`standard_only`) |
| `M2-C1` | `Papers/EventTriggeredControl` | Event-triggered control: uniform MIET, Zeno exclusion, inter-event ISS stability, and zero-threshold Zeno counterexample (3 audited `Prop`s) | `statement_audited` |
| `M2-C2` | `Papers/ObserverSafetySeparation` | Observer-controller safety separation under measurement noise, uniform quantization, and packet dropouts (3 audited `Prop`s) | `statement_audited` |
| `M2-C3` | `Papers/SwitchedAverageDwellTime` | Switched systems average-dwell-time stability, fast-switching Hurwitz counterexample, and certified boost converter (3 audited `Prop`s) | `statement_audited` |
| `M2-C4` | `Papers/RobustTubeMPC` | Discrete-time robust tube MPC: RPI tightening, recursive feasibility, ultimate bound, and rational-certified double integrator (4 audited `Prop`s) | `statement_audited` |

---

## Quick Start

```bash
lake exe cache get                      # Fetch precompiled Mathlib v4.36.0
bash scripts/build_all.sh               # Build ControlPaperLib and all populated libraries
python3 -B scripts/check_repo.py        # Hash lock, hygiene, registry, source policy, index sync, kernel audit
python3 -B scripts/self_test_ci.py      # 28-case fault-injection CI self-test
```

---

## Documentation

- [`docs/README.md`](docs/README.md): Reading paths and documentation index
- [`docs/architecture.md`](docs/architecture.md): Layer boundaries, signature pillars, registry & Foundation Catalog, axiom control
- [`docs/domains.md`](docs/domains.md): Per-domain modules, verified theorems, audited statements, and explicit assumptions
- [`docs/verification.md`](docs/verification.md): Reproducing every check locally and what the audit does and does not establish
- [`catalog/README.md`](catalog/README.md): Foundation Catalog of 52 planned classic control modules across 10 domains
- [`ROADMAP.md`](ROADMAP.md): Project status, planned work, and upstream evaluation / license policy

---

## Related Repositories

- **Companion Compositional Controller Engine**: [FormalControl/FormalControlGen](https://github.com/FormalControl/FormalControlGen)
- **Sister Project (Chemistry Foundation)**: [FormalChem/FormalChem](https://github.com/FormalChem/FormalChem) & [FormalChem/FormalChemGen](https://github.com/FormalChem/FormalChemGen)

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)).
