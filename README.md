# FormalControl & ControlPaperLib

**FormalControl** is an open-source initiative to build a rigorous, interoperable, machine-checked foundation for **control theory, cyber-physical safety, and certified control engineering** in **Lean 4** (built on Mathlib `v4.36.0`).

Its core reusable library is **`ControlPaperLib`**.

> **Status (`v0.1` — Milestone 1 Complete):** All four Milestone 1 verification tracks (`M1-C1`–`M1-C4`, 16 headline theorems), the reusable `ControlPaperLib` pillars (`Foundations`, `DigitalImplementation`, `CertificateCheckers`), 4 control theory open conjectures (`Conjectures/`), and 4 standalone `ComparatorChallenges/` compile cleanly under Lean `v4.36.0` with **zero `sorry`**, `standard_only` transitive axioms, SHA-256 locked statements, and 28-case fault-injection CI.

---

## Vision & Design Principles

FormalControl follows an **open, interoperable, future-proof, and uncompromisingly rigorous** philosophy aligned with its sister project [FormalChem](https://github.com/FormalChem/FormalChem) and leading Lean 4 scientific ecosystems:

- **Open Interoperability (Apache-2.0 / MIT)**: Designed to complement and interoperate cleanly with [Mathlib](https://github.com/leanprover-community/mathlib4), [Physlib](https://github.com/leanprover-community/physlib), [LeanForControl](https://github.com/AnandGokhale/LeanForControl), [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), [PDEAtlas / SymLean](https://github.com/lean-dojo/PDEAtlas), and [FormalChem](https://github.com/FormalChem/FormalChem).
- **Explicit `DigitalImplementationAssumptions`**: Unlike purely idealized continuous-time proofs, FormalControl explicitly models sampling period $T_s$, zero-order hold (ZOH), actuation delay, input saturation, and measurement error as typed hypotheses rather than hidden assumptions.
- **External-Solver-to-Lean `CertificateCheckers`**: Separates untrusted numerical search (Python / SDP / SOS / QP solvers finding Lyapunov matrices, barrier certificates, or LMI witnesses) from trusted **Lean 4 kernel verification** (exact rational $LDL^\top$, SOS polynomial identities, and interval-ball arithmetic).
- **Strict Kernel Integrity**: Zero `sorry`, transitive `#print axioms` auditing (`propext`, `Classical.choice`, `Quot.sound` only, plus strictly audited `Megatheorems`), locked statement hashes, fault-injection CI benchmarks, and standalone `ComparatorChallenges/`.

---

## Repository Architecture

```text
FormalControl/
├── README.md
├── LICENSE                          # Apache-2.0
├── CITATION.cff
├── AI-POLICY.md                     # Standards for AI-assisted formalization & semantic auditing
├── CONTRIBUTING.md
├── formalization.yaml               # Machine-readable catalog (aligned with v0.4 conventions)
├── STATEMENTS.md                    # Index of audited formal statements & open conjectures
├── PROOFS.md                        # Index of kernel-verified (zero-sorry) proofs
├── ControlPaperLib/                 # Core reusable Lean 4 control theory library
│   ├── Foundations/                 # State-space models, linear systems, controllability/observability
│   ├── Stability/                   # Lyapunov, LaSalle, ISS, contraction theory, counterexamples
│   ├── Composition/                 # Port-Hamiltonian systems, passivity, small-gain, DynMorC morphisms
│   ├── Safety/                      # Continuous & sampled-data (ZOH) CBFs, reachability, hybrid invariants
│   ├── OptimalControl/              # LQR, Riccati, Pontryagin, HJB, MPC recursive feasibility
│   ├── RobustAndAdaptive/           # LMI, H-infinity, bounded-disturbance robustness
│   ├── Estimation/                  # Observers, Kalman filtering, state estimation error bounds
│   ├── CertificateCheckers/         # Rational LDL^T, SOS, interval-ball & LMI certificate verifiers
│   ├── DigitalImplementation/       # Typed ZOH, delay, saturation & quantization assumptions
│   ├── Applications/                # Process safety (CSTR), microgrid droop LMI, robotic safety filters
│   ├── Megatheorems/                # Audited upstream textbook axioms pending upstream discharge
│   └── Meta/                        # Status tags, vacuity audit & metadata macros
├── Papers/                          # Per-paper zero-sorry Lean 4 formalizations & alignment notes
├── Conjectures/                     # Open problems in control theory (SOF, JSR, Lyapunov degree, CLF-CBF)
├── ComparatorChallenges/            # Self-contained verification targets for headline theorems
└── scripts/                         # CI: zero-sorry, #print axioms, statement hash lock & fault injection
```

---

## Milestone 1 Targets (Verified in `v0.1`)

Milestone 1 delivers four zero-overlap pillars across digital safety, compositional stability, engineering certificate checkers, and classical obstructions/open conjectures (see [PROOFS.md](PROOFS.md) and [STATEMENTS.md](STATEMENTS.md)):

| ID | Track | Scope | Current Status |
|---|---|---|---|
| `M1-C1` | `Papers/SampledDataCBF` | Sampled-data (ZOH) + delay/saturation nonlinear CBF inter-sample forward invariance & critical sampling-period violation counterexample (3 theorems) | `proved` (`standard_only`) |
| `M1-C2` | `Papers/CompositionalStability` | Port-Hamiltonian skew-symmetric interconnection, closed-loop negative-feedback passivity, and nonlinear ISS Small-Gain Theorem (4 theorems) | `proved` (`standard_only`) |
| `M1-C3` | `Papers/CertifiedEngineering` | Rational $LDL^\top$/SOS/interval certificate checker applied to exothermic CSTR thermal-runaway safety (joint benchmark with `FormalChem`), microgrid droop LMI stability, and robotic arm obstacle-avoidance safety filters (4 theorems) | `proved` (`standard_only`) |
| `M1-C4` | `Papers/ClassicalObstructions` & `Conjectures/` | Brockett's necessary condition for smooth stabilization (nonholonomic robots), 3D Aizerman conjecture counterexample (5 theorems), and 4 foundational open control conjectures (`statement_audited`) | `proved` (`standard_only`) |

---

## Related Repositories

- **Companion Compositional Controller Engine**: [FormalControl/FormalControlGen](https://github.com/FormalControl/FormalControlGen)
- **Sister Project (Chemistry Foundation)**: [FormalChem/FormalChem](https://github.com/FormalChem/FormalChem) & [FormalChem/FormalChemGen](https://github.com/FormalChem/FormalChemGen)

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)).
