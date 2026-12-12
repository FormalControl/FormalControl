# Domain Catalogue

> The English pages are authoritative. Chinese entry points: [`README.zh-CN.md`](../README.zh-CN.md) and [`ROADMAP.zh-CN.md`](../ROADMAP.zh-CN.md).

The 12 registered domains, 10 scientific plus the infrastructure namespaces `Megatheorems` and `Meta`, define where control theory lives in the repository. This page records what is in each domain, the assumptions the registered results are conditioned on, and what is not yet present. Registry counts are computed from [`formalization.yaml`](../formalization.yaml). Module and declaration names are read from the Lean sources. [`PROOFS.md`](../PROOFS.md) is the authoritative per-theorem index.

For how statuses and axiom profiles are defined, see [`architecture.md`](architecture.md). For the audit that produces them, see [`verification.md`](verification.md).

## Status summary (`v0.2`)

- **Registry.** [`formalization.yaml`](../formalization.yaml) holds **37 entries**:
  - **21 `proved` entries** with **202 kernel-verified theorems**, all `standard_only`: **17 `core_library` entries** (`CORE-01`–`CORE-17`, `3,623` lines, **186** verified public theorems across **10/10** scientific domains + `Meta`) and **4 Milestone 1 `paper` entries** (`M1-C1`–`M1-C4`, **16** verified theorems).
  - **16 `statement_audited` entries** with **42 audited declarations**: **4 Milestone 2 `paper` entries** (`M2-C1`–`M2-C4`, **13** cross-model-audited `Prop`s), **4 `conjecture` entries** (`CONJ-01`–`CONJ-04`, **8** audited declarations), and **8 `comparator` entries** (`COMP-C1`–`COMP-C4` and `COMP-M2-C1`–`COMP-M2-C4`, **21** audited declarations).
- **Statement locks.** **20** statement files are SHA-256 locked in [`scripts/statement_hashes.json`](../scripts/statement_hashes.json) (`8` `Papers/*/Statement.lean`, `4` `Conjectures/*.lean`, `8` `ComparatorChallenges/*.lean`).
- **Core library.** `ControlPaperLib/` holds **17 Lean modules** (`3,623` lines) across all 10 scientific domains plus `Meta`, all individually registered as `core_library` entries (`status: proved`, `axioms: standard_only`). The twelfth directory, `Megatheorems/`, holds only `registry.yaml`, which lists **0** active axioms.
- **Axioms.** Every registered `proved` theorem uses the `standard_only` profile: `propext`, `Classical.choice` and `Quot.sound`.
- **Foundation Catalog.** [`catalog/domains/*.yaml`](../catalog/README.md) tracks **52 planned unformalized classic control modules** (**156** key theorem targets) across all **10** scientific domains with zero collisions with existing `ControlPaperLib/` modules.

## Domain matrix (12 registered namespaces)

Grouped into the four layers defined in [`catalog/schema.yaml`](../catalog/schema.yaml):

| Domain | Layer | Core modules | Proved entries | Audited entries | Verified theorems | Audited decls | Catalog planned |
|---|:---:|---:|---:|---:|---:|---:|---:|
| `Foundations` | 1 | 5 | 5 | 0 | 62 | 0 | 5 |
| `Composition` | 1 | 1 | 2 | 1 | 17 | 2 | 5 |
| `Megatheorems` *(infra)* | 1 | 0 | 0 | 0 | 0 | 0 | — |
| `Meta` *(infra)* | 1 | 1 | 1 | 0 | 2 | 0 | — |
| `Stability` | 2 | 1 | 2 | 6 | 13 | 14 | 6 |
| `Safety` | 2 | 1 | 2 | 2 | 14 | 4 | 5 |
| `OptimalControl` | 2 | 1 | 1 | 2 | 10 | 8 | 5 |
| `RobustAndAdaptive` | 3 | 1 | 1 | 0 | 8 | 0 | 5 |
| `Estimation` | 3 | 1 | 1 | 2 | 5 | 6 | 5 |
| `CertificateCheckers` | 3 | 2 | 3 | 1 | 33 | 2 | 4 |
| `DigitalImplementation` | 4 | 2 | 2 | 2 | 25 | 6 | 6 |
| `Applications` | 4 | 1 | 1 | 0 | 13 | 0 | 6 |
| **Total** | | **17** | **21** | **16** | **202** | **42** | **52** |

Layer names: **1** Mathematical & Systems Foundations, **2** Core Control Theory, **3** Uncertainty, Estimation & Verification, **4** Digital Implementation & Cyber-Physical Applications. Every `core_library` module (`CORE-01`–`CORE-17`) is registered as a `proved` entry in its domain alongside paper suites, conjectures and comparators.

## Registered results (Milestone 1)

Each paper suite has a locked `Statement.lean` and a `Proof.lean`; the verified theorem is `<claim>_proved`.

| ID | Domain | Claim | Theorems |
|---|---|---|---:|
| `M1-C1` | `Safety` | `sampledDataCBF_zoh_interSample_invariance`: forward invariance of the safe set under zero-order-hold feedback, when the sampled Lie derivative plus the decay term pays for the maximal decrease over one hold. `sampledDataCBF_digital_assumptions_invariance`: the same with actuation delay up to one period, saturated commands and bounded measurement error. `sampledDataCBF_critical_period_violation`: a scalar affine example whose first hold reaches the barrier exactly at `log 2` and crosses it before the actuator updates, for every longer period | 3 |
| `M1-C2` | `Composition` | `portHamiltonian_passivity_inequality`: power balance along a forward solution. `portHamiltonian_skew_interconnection_passive`: skew interconnection of port-Hamiltonian systems is passive. `negative_feedback_passivity_stability`: the storage-sum dissipation inequality for negative feedback of two dissipative systems with output margins `δ₁, δ₂ ≥ 0`, and Lyapunov stability (for every `ε` a `δ`) at zero reference input. `nonlinear_iss_small_gain_theorem`: for two interconnected interval-ISS estimates with `γ₁ (γ₂ r) < r`, boundedness, convergence to zero when the input bound `U` is zero, and an asymptotic gain bound | 4 |
| `M1-C3` | `CertificateCheckers` | `cstr_box_invariance_of_certificate`: a rational interval-face check implies a box is forward invariant for an exothermic CSTR. `cstr_thermal_runaway_certified_safety`: the general check and its discharge on a specific reactor. `microgrid_droop_lmi_certified_stability`: exact `LDLᵀ` certificates give exponential decay for a normalized three-state droop model. `robot_obstacle_safety_filter_certified`: a half-space safety filter with a rational SOS certificate is a least-change correction of any nominal command and keeps planar velocity kinematics outside a disk around an obstacle | 4 |
| `M1-C4` | `Stability` | `brockett_c1_invertible_linearization_image_condition`, `brockett_integrator_and_unicycle_fail_image_condition` and `nonholonomic_no_invertible_c1_stabilizer`: Brockett's image condition fails for the nonholonomic integrator and the unicycle, so neither has an invertible-linearization C¹ stabilizer. `brockett_continuous_obstruction_from_degree_principle`: the continuous-feedback version, conditional on `BrouwerInwardSurjectivity`. `aizerman_conjecture_false_dim3`: a three-dimensional linear system with a sector nonlinearity that is stable for every linear gain in the sector but has a non-convergent trajectory | 5 |

## Open conjectures and comparator challenges

The four conjecture files state open problems as `Prop` definitions. They contain no proofs, so the audit checks only that each declaration exists in its own module. The eight comparator files restate the Milestone 1 and Milestone 2 headline claims with small import sets, so that an independent prover can re-prove them without reading the paper suites.

| ID | Domain | Target | Declarations |
|---|---|---|---|
| `CONJ-01` | `Stability` | Blondel–Tsitsiklis static output feedback: polynomial-time decidability against hardness | `SOFPolynomialTimeDecision`, `BlondelTsitsiklisSOFHardness` |
| `CONJ-02` | `Stability` | Uniform degree bound for homogeneous polynomial Lyapunov functions, and the SOS Lyapunov converse | `HomogeneousLyapunovUniformDegreeBoundConjecture`, `SOSLyapunovExistenceConjecture` |
| `CONJ-03` | `Stability` | Joint spectral radius finiteness conjectures, binary and rational | `BinaryJSRFinitenessConjecture`, `RationalJSRFinitenessConjecture` |
| `CONJ-04` | `Safety` | Pointwise CLF-CBF compatibility against continuous or smooth safe stabilization | `ContinuousGlobalCLFCBFCompatibility`, `SmoothGlobalCLFCBFCompatibility` |
| `COMP-C1` | `Safety` | Sampled-data ZOH invariance and critical sampling period (`M1-C1`) | 2 |
| `COMP-C2` | `Composition` | Port-Hamiltonian skew interconnection and ISS small gain (`M1-C2`) | 2 |
| `COMP-C3` | `CertificateCheckers` | CSTR thermal safety and microgrid droop LMI stability (`M1-C3`) | 2 |
| `COMP-C4` | `Stability` | Nonholonomic C¹ obstruction and the three-dimensional Aizerman counterexample (`M1-C4`) | 2 |
| `COMP-M2-C1` | `DigitalImplementation` | Event-triggered control MIET, ISS stability, and Zeno counterexample (`M2-C1`) | 3 |
| `COMP-M2-C2` | `Estimation` | Observer ISS quantization bound and dropout CBF separation (`M2-C2`) | 3 |
| `COMP-M2-C3` | `Stability` | Switched systems ADT stability, fast switching, and certified boost converter (`M2-C3`) | 3 |
| `COMP-M2-C4` | `OptimalControl` | Robust tube MPC recursive feasibility, descent, and certified double integrator (`M2-C4`) | 4 |

The conjectures are not claimed to be true, false or tractable. A statement that compiles is only a precise question. Each carries a `semantic_audit_record` in `formalization.yaml`.

## Milestone 2 suites (`statement_audited`)

All four Milestone 2 suites (`M2-C1`–`M2-C4`, **13** audited `Prop`s) and their four comparator files (`COMP-M2-C1`–`COMP-M2-C4`) have passed independent cross-model semantic auditing, are registered in [`formalization.yaml`](../formalization.yaml) with `status: statement_audited` and `axioms: pending_proof`, and are SHA-256 locked in [`scripts/statement_hashes.json`](../scripts/statement_hashes.json). `Proof.lean` files are pending.

| ID | Domain | Suite | Claims stated | Imports from the core |
|---|---|---|---:|---|
| `M2-C1` | `DigitalImplementation` | `Papers/EventTriggeredControl` | 3: uniform minimum inter-event time and Zeno exclusion, inter-event exponential and ISS stability, and a zero-threshold Zeno accumulation counterexample | `Foundations.Dynamics`, `DigitalImplementation.EventAndQuantization` |
| `M2-C2` | `Estimation` | `Papers/ObserverSafetySeparation` | 3: ISS observer error bound under quantization, observer-based CBF safety with packet dropouts, and a violation under insufficient margin | `Foundations.Dynamics`, `DigitalImplementation.EventAndQuantization` |
| `M2-C3` | `Stability` | `Papers/SwitchedAverageDwellTime` | 3: exponential stability under average dwell time, a fast-switching instability of two Hurwitz modes, and a certified boost-converter instance | `Foundations.Dynamics`, `CertificateCheckers.Core` |
| `M2-C4` | `OptimalControl` | `Papers/RobustTubeMPC` | 4: tube MPC recursive feasibility, nominal Lyapunov descent with an ultimate bound, constraint violation without tightening, and a rational-certified double integrator | `Foundations.DiscreteDynamics`, `CertificateCheckers.Core` |

Each sidecar in [`annotations/`](../annotations/README.md) records the suite's assumptions, premise gaps and overlap with earlier entries. See [`ROADMAP.md`](../ROADMAP.md) for the proof-completion plan.

## Domain details

Each section lists the modules in the domain, the registered entries, and planned Foundation Catalog modules under [`catalog/domains/`](../catalog/README.md). Names are quoted from the Lean sources.

### Foundations (layer 1)

- `Dynamics.lean` (`CORE-01`, 13 theorems): forward-solution predicates (`IsForwardSolutionOn`, `IsControlledSolutionIci`, `IsForwardSolutionIci`, `IsGlobalForwardSolution`, `IsForwardSolutionSegment`), comparison classes `IsClassK`, `IsClassKInf`, `IsClassKL` with closure lemmas, and Arrhenius and Semenov helpers used by the CSTR benchmark.
- `DiscreteDynamics.lean` (`CORE-02`, 10 theorems): `IsDiscreteSolution`, `discreteFlow`, Minkowski sum and Pontryagin difference, `IsRobustPositivelyInvariant`, and `quadratic_ellipsoid_rpi`.
- `GronwallAndComparison.lean` (`CORE-03`, 17 theorems): exponential decay on `Icc` and `Ici` with and without a bias term, piecewise decay with jumps (`piecewise_exp_decay_with_jump`), and discrete descent lemmas (`discrete_summable_of_lyapunov_descent`, `discrete_geometric_decay_with_bias`).
- `LinearControl.lean` (`CORE-04`, 13 theorems): `LTISystem`, state and output feedback, duality, controllability and observability matrices and Gramians (`observabilityGramian_posDef_iff_observable`), continuous and discrete Lyapunov decay, and `schurComplement_psd_iff`.
- `NagumoAndInvariance.lean` (`CORE-05`, 9 theorems): forward invariance of closed boxes, rational boxes, polytopes and superlevel sets under strict inward conditions, a global linear CBF condition, and nonincreasing Lyapunov sublevel sets.
- Registered: `CORE-01`–`CORE-05` (62 verified theorems, `standard_only`). Foundation Catalog: 5 planned modules (`catalog/domains/Foundations.yaml`).

Assumption: solutions are forward in time, with right derivatives at time zero, on real normed spaces or `Fin n → ℝ`.

### Composition (layer 1)

- `PassivityAndSmallGain.lean` (`CORE-11`, 13 theorems): `SatisfiesDissipation`, `IsPassiveTrajectory`, `IsOutputStrictlyPassive`, parallel and negative-feedback composition (`parallel_composition_passive`, `negative_feedback_composition_outputStrictlyPassive`), skew interconnection (`skew_interconnection_passive`), `PortHamiltonian` with `energy_balance` and `isPassive`, `skewInterconnection_isPassive`, and scalar small-gain lemmas (`small_gain_nonpos_of_le_comp`, `small_gain_le_of_max_comp`).
- Registered: `CORE-11` (13 theorems), `M1-C2` (4 theorems) and `COMP-C2` (2 audited declarations). Foundation Catalog: 5 planned modules (`catalog/domains/Composition.yaml`).

Assumption: dissipation is stated along forward solutions with right derivatives, and port-Hamiltonian systems carry their structure matrices as data.

### Megatheorems and Meta (layer 1 — infrastructure)

- `Megatheorems/registry.yaml` lists **0** active axioms. Admission rules are in [`architecture.md`](architecture.md#axiom-control).
- `Meta/Status.lean` (`CORE-17`, 2 theorems) defines the enums `Domain`, `EntryKind`, `ProofStatus` and `AxiomProfile`, the record `FormalizationMeta`, and `isKernelVerified` with `pending_not_verified` and `standard_proof_verified`.

### Stability (layer 2)

- `LyapunovAndISS.lean` (`CORE-10`, 8 theorems): `IsLyapunovStable`, stability from nonincreasing energy, exponential stability from a quadratic Lyapunov function, asymptotic convergence from strict descent, ISS exponential and ultimate bounds (`iss_exp_bound_of_lyapunov`, `iss_ultimate_bound_of_lyapunov`), switched systems under average dwell time (`IsSwitchedTrajectory`, `AverageDwellTimeBound`, `switched_adt_exponential_stability`), and discrete counterparts (`discrete_lyapunov_asymptotic_stability`, `discrete_iss_ultimate_bound`).
- Registered: `CORE-10` (8 theorems), `M1-C4` (5 theorems), `M2-C3` (3 audited `Prop`s), `CONJ-01`–`CONJ-03` (6), `COMP-C4` (2), and `COMP-M2-C3` (3). Foundation Catalog: 6 planned modules (`catalog/domains/Stability.yaml`).

Assumption: the registered obstruction theorem `brockett_continuous_obstruction_from_degree_principle` is conditional on `BrouwerInwardSurjectivity`, recorded as a premise gap in `M1-C4`.

### Safety (layer 2)

- `ControlBarrierFunctions.lean` (`CORE-12`, 11 theorems): `ControlAffineSystem`, `cbfResidual`, `cbf_forward_invariance`, zero-order-hold and piecewise-constant invariance (`zoh_cbf_segment_invariance`, `periodic_cbf_invariance`, `cbf_piecewise_invariance` for Zeno-free event schedules), robust variants (`robust_cbf_residual_nonneg_of_lipschitz`, `robust_piecewise_cbf_invariance`), and the half-space safety filter `halfSpaceSafetyFilter` with feasibility, minimal-norm and uniqueness theorems.
- Registered: `CORE-12` (11 theorems), `M1-C1` (3 theorems), `CONJ-04` (2) and `COMP-C1` (2). Foundation Catalog: 5 planned modules (`catalog/domains/Safety.yaml`).

Assumption: the barrier is Fréchet differentiable, the residual is Lipschitz where a result needs it, and the speed along the trajectory is bounded. Each registered result states these in its theorem and its sidecar.

### OptimalControl (layer 2)

- `BellmanAndMPC.lean` (`CORE-13`, 10 theorems): `rollout`, `finiteHorizonCost`, `shiftControl`, `IsFeasiblePlan`, recursive feasibility and cost descent for shifted plans (`mpc_shift_feasible`, `mpc_shift_cost_descent`, `mpc_receding_horizon_convergence`), Bellman verification (`bellman_verification_lower_bound`, `bellman_verification_optimal`), and finite-horizon discrete LQR (`lqrRiccatiUpdate`, `lqr_bellman_minimum`, `lqr_finite_horizon_optimal`).
- Registered: `CORE-13` (10 theorems), `M2-C4` (4 audited `Prop`s) and `COMP-M2-C4` (4). Foundation Catalog: 5 planned modules (`catalog/domains/OptimalControl.yaml`).

### RobustAndAdaptive (layer 3)

- `LMIAndDisturbance.lean` (`CORE-14`, 8 theorems): the S-procedure (`s_procedure_sufficient`, `s_procedure_quadratic`), ellipsoid containment (`ellipsoid_subset_of_matrix_le`), polytopic uncertainty (`polytopicMatrix`, `polytopic_continuous_lyapunov_stability`, `polytopic_discrete_contraction`), sector nonlinearities (`InSector`, `circle_criterion_exponential_stability`), and bounded disturbances (`linear_disturbance_ultimate_bound`).
- Registered: `CORE-14` (8 theorems). Foundation Catalog: 5 planned modules (`catalog/domains/RobustAndAdaptive.yaml`).

The existing module covers the robust part only; adaptive laws and further robust control modules are tracked in the Foundation Catalog.

### Estimation (layer 3)

- `ObserversAndSeparation.lean` (`CORE-15`, 5 theorems): continuous and discrete Luenberger observers and their error dynamics (`continuous_luenberger_error_dynamics`, `discrete_luenberger_error_dynamics`), the error bound under quantized, noisy measurement (`quantized_noisy_measurement_error_le`), an ISS decay bound for the observer error (`observer_iss_error_decay`), and exponential stability of the observer-controller loop (`compositeObserverEnergy`, `observer_controller_separation_exponential_stability`).
- Registered: `CORE-15` (5 theorems), `M2-C2` (3 audited `Prop`s) and `COMP-M2-C2` (3). Foundation Catalog: 5 planned modules (`catalog/domains/Estimation.yaml`).

### CertificateCheckers (layer 3)

- `Core.lean` (`CORE-08`, 20 theorems): `RatLDLT` with `verify`, `quadForm_nonneg`, `quadForm_pos_of_ne_zero` and the Lyapunov-derivative theorems `RatLDLT.lyapunov` and `RatLDLT.lyapunov_hasDerivAt`; `RatInterval` arithmetic with soundness lemmas; `RatBox`; `RatSOSCert` and `RatGramSOS.eval_nonneg`.
- `MatrixCertificates.lean` (`CORE-09`, 9 theorems): `ratMatEq` and its soundness, `RatLDLT.realMatrix_posDef`, and the certificate records `RatRayleighCert`, `RatContinuousLyapunovCert`, `RatDiscreteContractionCert` and `RatSchurComplementCert`, each with a `verify` function and a `sound` theorem.
- Registered: `CORE-08` (20 theorems), `CORE-09` (9 theorems), `M1-C3` (4 theorems) and `COMP-C3` (2). Foundation Catalog: 4 planned modules (`catalog/domains/CertificateCheckers.yaml`).

The trusted content is the statement of each `sound` theorem and the kernel's evaluation of `verify`. The rational data may come from any source.

### DigitalImplementation (layer 4)

- `Assumptions.lean` (`CORE-06`, 15 theorems): `SamplingSpec`, `sampleIndex`, `sampleTime`, `zohHold`, `zohSampledFeedback` with the lemmas that the held value is constant on each sampling interval; `InputSaturationSpec` with `clampSat` (idempotent, 1-Lipschitz, equal to the identity inside the limits); `ActuationDelaySpec`, `delayedSignal`; `MeasurementErrorSpec`, `IsBoundedMeasurement`; the bundle `DigitalImplementationAssumptions` with `SingleStepDelay` and `zohDelayedSaturatedControl`.
- `EventAndQuantization.lean` (`CORE-07`, 10 theorems): `EventTriggerSchedule` with `HasUniformMIET` and `IsZenoFree` (uniform minimum inter-event time implies Zeno-freedom); `UniformQuantizerSpec`, `quantizeScalar`, `quantizeVec` (error at most half a step); `PacketDropoutSpec`, `HasBoundedDropouts`, `lastReceivedIndex` and the bound on the age of the last received sample.
- Registered: `CORE-06` (15 theorems), `CORE-07` (10 theorems), `M2-C1` (3 audited `Prop`s) and `COMP-M2-C1` (3). Foundation Catalog: 6 planned modules (`catalog/domains/DigitalImplementation.yaml`).

This is the domain in which implementation assumptions are typed. A result for a sampled loop should take these structures as arguments, not restate their content inline.

### Applications (layer 4)

- `Benchmarks.lean` (`CORE-16`, 13 theorems): `ExothermicCSTR` with its vector field, inward mass balance and Arrhenius rate bound; `MicrogridDroopModel` with a canonical certificate (`canonicalMicrogridCert_verify`) and `canonicalMicrogrid_exp_decay`; `brockettIntegrator` and `unicycleKinematics` with `brockettIntegrator_rank_drop_at_zero`; the discretized double integrator with a positive-definite controllability Gramian; and boost-converter mode matrices with Lyapunov certificates and `boostConverterModeMatrix_hurwitz`.
- Registered: `CORE-16` (13 theorems). Foundation Catalog: 6 planned modules (`catalog/domains/Applications.yaml`).

Benchmark parameters are fixed values, several of them normalized. A theorem about an instance says nothing about other parameters.

## Counting convention

Verified-theorem counts are the lengths of `verified_declarations` across all `proved` entries in `formalization.yaml` (`186` across `CORE-01`–`CORE-17` plus `16` across `M1-C1`–`M1-C4`, totaling `202`). Private helper lemmas in `Proof.lean` files are not counted. Audited-declaration counts in the domain matrix are the lengths of `audited_declarations` on `statement_audited` entries (`42` across 16 entries).



