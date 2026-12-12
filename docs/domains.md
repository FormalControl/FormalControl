# Domain Catalogue

> The English pages are authoritative. Chinese entry points: [`README.zh-CN.md`](../README.zh-CN.md) and [`ROADMAP.zh-CN.md`](../ROADMAP.zh-CN.md).

The 12 registered domains, 10 scientific plus the infrastructure namespaces `Megatheorems` and `Meta`, define where control theory lives in the repository. This page records what is in each domain, the assumptions the registered results are conditioned on, and what is not yet present. Registry counts are computed from [`formalization.yaml`](../formalization.yaml). Module and declaration names are read from the Lean sources. [`PROOFS.md`](../PROOFS.md) is the authoritative per-theorem index.

For how statuses and axiom profiles are defined, see [`architecture.md`](architecture.md). For the audit that produces them, see [`verification.md`](verification.md).

## Status summary (`v0.4`)

- **Registry.** [`formalization.yaml`](../formalization.yaml) holds **69 entries**:
  - **53 `proved` entries** with **633 kernel-verified theorems**, all `standard_only`: **49 `core_library` entries** (`CORE-01`–`CORE-49`, `14,916` lines, **617** verified public theorems across **10/10** scientific domains + `Meta`) and **4 Milestone 1 `paper` entries** (`M1-C1`–`M1-C4`, **16** verified theorems).
  - **16 `statement_audited` entries** with **42 audited declarations**: **4 Milestone 2 `paper` entries** (`M2-C1`–`M2-C4`, **13** cross-model-audited `Prop`s), **4 `conjecture` entries** (`CONJ-01`–`CONJ-04`, **8** audited declarations), and **8 `comparator` entries** (`COMP-C1`–`COMP-C4` and `COMP-M2-C1`–`COMP-M2-C4`, **21** audited declarations).
- **Statement locks.** **20** statement files are SHA-256 locked in [`scripts/statement_hashes.json`](../scripts/statement_hashes.json) (`8` `Papers/*/Statement.lean`, `4` `Conjectures/*.lean`, `8` `ComparatorChallenges/*.lean`).
- **Core library.** `ControlPaperLib/` holds **49 Lean modules** (`14,916` lines) across all 10 scientific domains plus `Meta`, all individually registered as `core_library` entries (`status: proved`, `axioms: standard_only`). The twelfth directory, `Megatheorems/`, holds only `registry.yaml`, which lists **0** active axioms.
- **Axioms.** Every registered `proved` theorem uses the `standard_only` profile: `propext`, `Classical.choice` and `Quot.sound`.
- **Foundation Catalog.** From the initial 52-entry launch, **23** entries have fully graduated into `formalization.yaml` and **6** have completed first-stage foundation modules while retaining follow-up targets; [`catalog/domains/*.yaml`](../catalog/README.md) currently tracks **29 remaining unformalized classic control modules** (**87** key theorem targets: 0 Foundational, 1 Intermediate, 28 Hard) across all **10** scientific domains with zero collisions with existing `ControlPaperLib/` modules.

## Domain matrix (12 registered namespaces)

Grouped into the four layers defined in [`catalog/schema.yaml`](../catalog/schema.yaml):

| Domain | Layer | Core modules | Proved entries | Audited entries | Verified theorems | Audited decls | Catalog open |
|---|:---:|---:|---:|---:|---:|---:|---:|
| `Foundations` | 1 | 9 | 9 | 0 | 96 | 0 | 3 |
| `Composition` | 1 | 5 | 6 | 1 | 86 | 2 | 1 |
| `Megatheorems` *(infra)* | 1 | 0 | 0 | 0 | 0 | 0 | — |
| `Meta` *(infra)* | 1 | 1 | 1 | 0 | 2 | 0 | — |
| `Stability` | 2 | 4 | 5 | 6 | 51 | 14 | 3 |
| `Safety` | 2 | 5 | 6 | 2 | 65 | 4 | 1 |
| `OptimalControl` | 2 | 4 | 4 | 2 | 79 | 8 | 2 |
| `RobustAndAdaptive` | 3 | 3 | 3 | 0 | 25 | 0 | 5 |
| `Estimation` | 3 | 2 | 2 | 2 | 9 | 6 | 4 |
| `CertificateCheckers` | 3 | 5 | 6 | 1 | 76 | 2 | 2 |
| `DigitalImplementation` | 4 | 5 | 5 | 2 | 58 | 6 | 5 |
| `Applications` | 4 | 6 | 6 | 0 | 86 | 0 | 3 |
| **Total** | | **49** | **53** | **16** | **633** | **42** | **29** |

Layer names: **1** Mathematical & Systems Foundations, **2** Core Control Theory, **3** Uncertainty, Estimation & Verification, **4** Digital Implementation & Cyber-Physical Applications. Every `core_library` module (`CORE-01`–`CORE-49`) is registered as a `proved` entry in its domain alongside paper suites, conjectures and comparators.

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
- `RouthHurwitz.lean` (`CORE-18`, 7 theorems): Stodola necessary condition (`isHurwitzPoly_coeff_pos_of_monic`), Hurwitz product closure (`isHurwitzPoly_mul_iff`), exact degree 1–4 Routh–Hurwitz / Liénard–Chipart criteria (`routhHurwitz_deg1`–`routhHurwitz_deg4`), and Lyapunov Hurwitz certification (`isHurwitzPoly_charpoly_of_lyapunov`).
- `PoleAssignment.lean` (`CORE-19`, 7 theorems): single-input controllable canonical form (`exists_companion_similarity_of_isUnit_ctrb`, `companionMatrix_charpoly`), Ackermann's formula (`ackermann_charpoly_eq`, `ackermann_pole_assignment`), pole-assignment characterization (`isUnit_ctrb_iff_pole_assignment`, `exists_hurwitz_feedback_of_controllable`), and PBH eigenvalue invariance on uncontrollable modes (`charpoly_feedback_invariance_on_uncontrollable`).
- `ContinuousDependence.lean` (`CORE-42`, 14 theorems): maximal forward solutions leave every bounded set (`IsMaximalForwardSolution.tendsto_norm_atTop`, `IsMaximalForwardSolution.unbounded`), local-to-global extension (`exists_extension_of_frequently_bounded`, `bounded_solution_endpoint`), uniqueness of forward solutions (`forward_solution_unique`), continuous dependence on initial data and on parameters (`initial_data_estimate`, `parameter_estimate`, `parameter_estimate_integral`, `parameter_estimate_zero`), and a quadratic finite-escape witness (`quadraticEscape_solution`, `quadraticEscape_maximal`, `quadraticEscape_no_continuous_extension`, `quadraticEscape_no_solution`, `quadraticEscape_tendsto`).
- `WonhamMultiInput.lean` (`CORE-43`, 6 theorems): the surjectivity criterion for the controllability matrix (`controllabilityMatrix_surjective_iff_span`), single-input reduction (`controllable_singleInput_iff`), Heymann's cyclic reduction lemma alongside the existence of a cyclic feedback (`heymann_lemma`, `exists_cyclic_feedback_of_controllable`), multi-input Wonham arbitrary pole assignment (`wonham_pole_assignment_iff`), and invariance of the uncontrollable spectrum under feedback (`multiInput_charpoly_feedback_invariance_on_uncontrollable`).
- Registered: `CORE-01`–`CORE-05`, `CORE-18`–`CORE-19`, `CORE-42`–`CORE-43` (96 verified theorems, `standard_only`). Foundation Catalog: 3 remaining open modules (`catalog/domains/Foundations.yaml`).

Assumption: solutions are forward in time, with right derivatives at time zero, on real normed spaces or `Fin n → ℝ`.

### Composition (layer 1)

- `PassivityAndSmallGain.lean` (`CORE-11`, 13 theorems): `SatisfiesDissipation`, `IsPassiveTrajectory`, `IsOutputStrictlyPassive`, parallel and negative-feedback composition (`parallel_composition_passive`, `negative_feedback_composition_outputStrictlyPassive`), skew interconnection (`skew_interconnection_passive`), `PortHamiltonian` with `energy_balance` and `isPassive`, `skewInterconnection_isPassive`, and scalar small-gain lemmas (`small_gain_nonpos_of_le_comp`, `small_gain_le_of_max_comp`).
- `Dissipativity.lean` (`CORE-23`, 15 theorems): Willems dissipativity, available storage and required supply (`availableStorage_isStorageFunction`, `requiredSupply_isStorageFunction`), storage sandwich inequalities (`storage_sandwich`, `exists_storage_iff_availableStorage_bddAbove`), and convexity of storage functions (`isStorageFunction_convex`).
- `L2GainHJI.lean` (`CORE-24`, 15 theorems): nonlinear Hamilton–Jacobi $L_2$-gain inequality (`nonlinear_hji_dissipation`, `nonlinear_hji_l2Gain`), linear Bounded Real Lemma Riccati equivalence (`brl_riccati_iff`, `linear_brl_l2Gain_of_riccati`), and $L_2$ small-gain feedback bounds (`l2_small_gain_feedback`).
- `IDAPassivityBasedControl.lean` (`CORE-25`, 10 theorems): IDA-PBC matching conditions (`idaPBC_matching_iff`), closed-loop port-Hamiltonian structure (`idaPBC_closedLoop_portHamiltonian`), damping injection (`idaPBC_damping_injection_passive`), and Lyapunov/asymptotic/exponential stability (`idaPBC_lyapunov_stability`, `idaPBC_asymptotic_stability`, `idaPBC_exponential_stability`).
- `NetworkSmallGain.lean` (`CORE-44`, 29 theorems): network gain operators and Ω-path cyclic small-gain conditions (`IsNetworkGain.of_classK`, `IsOmegaPath.cyclicSmallGain`, `cycleProducts_of_mulVec_lt`, `cyclicSmallGain_iff_exists_omegaPath`, `walkGain_linear`), gain-matrix spectral-radius criteria (`exists_mulVec_lt_of_gainSpectralRadius_lt_one`, `gainSpectralRadius_lt_one_iff`, `cyclicSmallGain_of_gainSpectralRadius_lt_one`), the explicit gain inverse (`apply_gainInverse`, `gainInverse_apply`, `gainInverse_classKInf`), network dissipation and its limits (`NetworkDissipation.active`, `NetworkDissipation.antitone`, `NetworkDissipation.tendsto_max`), a composite ISS-Lyapunov function (`networkInputGain_classKInf`, `networkLyapunov_bounds`, `networkLyapunov_continuous`, `network_iss_lyapunov`), and a linear counterexample whose spectrum fails the naive converse (`nineTenths_spectrum`, `nineTenths_eigenvector`, `cyclicSmallGain_not_spectral_converse`, `linear_cyclicSmallGain_iff_cycleProducts`).
- Registered: `CORE-11`, `CORE-23`–`CORE-25`, `CORE-44` (82 theorems), `M1-C2` (4 theorems) and `COMP-C2` (2 audited declarations). Foundation Catalog: 1 remaining open module (`catalog/domains/Composition.yaml`).

Assumption: dissipation is stated along forward solutions with right derivatives, and port-Hamiltonian systems carry their structure matrices as data.

### Megatheorems and Meta (layer 1 — infrastructure)

- `Megatheorems/registry.yaml` lists **0** active axioms. Admission rules are in [`architecture.md`](architecture.md#axiom-control).
- `Meta/Status.lean` (`CORE-17`, 2 theorems) defines the enums `Domain`, `EntryKind`, `ProofStatus` and `AxiomProfile`, the record `FormalizationMeta`, and `isKernelVerified` with `pending_not_verified` and `standard_proof_verified`.

### Stability (layer 2)

- `LyapunovAndISS.lean` (`CORE-10`, 8 theorems): `IsLyapunovStable`, stability from nonincreasing energy, exponential stability from a quadratic Lyapunov function, asymptotic convergence from strict descent, ISS exponential and ultimate bounds (`iss_exp_bound_of_lyapunov`, `iss_ultimate_bound_of_lyapunov`), switched systems under average dwell time (`IsSwitchedTrajectory`, `AverageDwellTimeBound`, `switched_adt_exponential_stability`), and discrete counterparts (`discrete_lyapunov_asymptotic_stability`, `discrete_iss_ultimate_bound`).
- `BarbalatLemma.lean` (`CORE-20`, 9 theorems): Barbalat's lemma (`barbalat_of_tendsto_integral`, `barbalat_of_bounded_deriv_of_tendsto_integral`), uniform continuity from bounded derivative (`uniformContinuousOn_of_bounded_deriv`), Lyapunov-like convergence (`tendsto_zero_of_lyapunov_descent`, `tendsto_deriv_zero_of_lyapunov_descent`), and converse counterexamples (`exists_convergent_integral_without_decay`, `exists_tendsto_zero_with_divergent_integral`).
- `ControlLyapunovFunctions.lean` (`CORE-21`, 20 theorems): Artstein–Sontag control Lyapunov functions (`isCLF_iff_exists_control`, `isCLF_iff_exists_descent`), Sontag's universal formula (`sontagFeedback_strict_descent`, `sontagFeedback_continuousAt_zero_iff_scp`, `sontagFeedback_locallyLipschitzOn_compl_zero`, `sontagFeedback_closedLoop_asymptotic_stability`), and strict-feedback CLF construction (`isCLF_and_scp_of_strict_feedback`).
- `FiniteTimeStability.lean` (`CORE-22`, 9 theorems): global Bhat–Bernstein finite-time stability (`finiteTime_settling_of_lyapunov`, `finiteTime_stability_of_lyapunov`), Polyakov fixed-time settling bounds (`fixedTime_settling_of_lyapunov`), locally Lipschitz impossibility (`no_finiteTime_convergence_of_locallyLipschitz`), and signed-power witness (`signedPower_finiteTime_stability`).
- Registered: `CORE-10`, `CORE-20`–`CORE-22` (46 theorems), `M1-C4` (5 theorems), `M2-C3` (3 audited `Prop`s), `CONJ-01`–`CONJ-03` (6), `COMP-C4` (2), and `COMP-M2-C3` (3). Foundation Catalog: 3 remaining open modules (`catalog/domains/Stability.yaml`).

Assumption: the registered obstruction theorem `brockett_continuous_obstruction_from_degree_principle` is conditional on `BrouwerInwardSurjectivity`, recorded as a premise gap in `M1-C4`.

### Safety (layer 2)

- `ControlBarrierFunctions.lean` (`CORE-12`, 11 theorems): `ControlAffineSystem`, `cbfResidual`, `cbf_forward_invariance`, zero-order-hold and piecewise-constant invariance (`zoh_cbf_segment_invariance`, `periodic_cbf_invariance`, `cbf_piecewise_invariance` for Zeno-free event schedules), robust variants (`robust_cbf_residual_nonneg_of_lipschitz`, `robust_piecewise_cbf_invariance`), and the half-space safety filter `halfSpaceSafetyFilter` with feasibility, minimal-norm and uniqueness theorems.
- `OutputAdmissibleSets.lean` (`CORE-26`, 16 theorems): maximal output admissible sets (`maximalOutputAdmissibleSet_positivelyInvariant`, `maximalOutputAdmissibleSet_maximal`, `maximalOutputAdmissibleSet_convex`, `maximalOutputAdmissibleSet_compact_of_observable`), finite determination (`finite_determination_iff_subset`, `exists_finite_determination_of_exponential_decay`), and polytopic representation (`maximalOutputAdmissibleSet_eq_polytope_of_finite_determination`).
- `ControlledInvariantKernel.lean` (`CORE-27`, 16 theorems): discrete-time robust predecessor and controlled-invariant kernel iteration (`robustPre_closed`, `robustPre_convex`, `kernelIter_antitone`, `kernelIter_fixed_point_maximal`), compact viability kernel (`maximalControlledInvariant_isGreatest_of_compact`), and safe feedback existence (`exists_safe_feedback_on_controlledInvariant`).
- `HighOrderCBF.lean` (`CORE-28`, 10 theorems): high-order CBFs and exponential CBF operators (`ecbfOperator_exp`, `hocbf_chain_eq_ecbfOperator`, `hocbf_chain_nonneg_of_extended_classK`), relative-degree-2 forward invariance and safety filter feasibility (`hocbf_order2_forward_invariance`, `hocbf_order2_safety_filter_feasible`), and double-integrator braking counterexamples (`double_integrator_braking_violation`, `double_integrator_hocbf_counterexample`).
- `StochasticBarrierCertificates.lean` (`CORE-45`, 9 theorems): discrete-time supermartingale Ville safety bounds (`ville_inequality_finite`, `stochastic_barrier_finite`, `stochastic_barrier_infinite`), finite-horizon bounds under a drift condition (`stochastic_barrier_finite_of_drift`, `stochastic_barrier_finite_of_drift_of_initial`), initial-condition variants (`stochastic_barrier_finite_of_initial`, `stochastic_barrier_infinite_of_initial`), and the deterministic specialization (`deterministic_barrier`, `deterministic_barrier_of_dirac`).
- Registered: `CORE-12`, `CORE-26`–`CORE-28`, `CORE-45` (62 theorems), `M1-C1` (3 theorems), `CONJ-04` (2) and `COMP-C1` (2). Foundation Catalog: 1 remaining open module (`catalog/domains/Safety.yaml`).

Assumption: the barrier is Fréchet differentiable, the residual is Lipschitz where a result needs it, and the speed along the trajectory is bounded. Each registered result states these in its theorem and its sidecar.

### OptimalControl (layer 2)

- `BellmanAndMPC.lean` (`CORE-13`, 10 theorems): `rollout`, `finiteHorizonCost`, `shiftControl`, `IsFeasiblePlan`, recursive feasibility and cost descent for shifted plans (`mpc_shift_feasible`, `mpc_shift_cost_descent`, `mpc_receding_horizon_convergence`), Bellman verification (`bellman_verification_lower_bound`, `bellman_verification_optimal`), and finite-horizon discrete LQR (`lqrRiccatiUpdate`, `lqr_bellman_minimum`, `lqr_finite_horizon_optimal`).
- `DiscountedDP.lean` (`CORE-29`, 24 theorems): discounted Bellman contraction (`bellmanOp_contractingWith`, `existsUnique_bellman_fixedPoint`, `optimalValue_eq_iInf_discountedCost`), value iteration error bounds and convergence (`valueIteration_error_bound`, `valueIteration_residual_bound`, `valueIteration_tendsto`), and finite-step policy iteration optimality (`policyIteration_monotone_improvement`, `policyIteration_finite_termination`, `policyIteration_optimal_of_eq`).
- `InverseOptimality.lean` (`CORE-30`, 15 theorems): Kalman return-difference equality (`lqr_return_difference`), LQR `[1/2, ∞)` gain and sector margins (`lqr_gain_margin_half_to_infty`, `lqr_sector_nonlinearity_stability`), and Freeman–Kokotović nonlinear inverse optimality (`nonlinear_inverse_optimality_hjb`, `nonlinear_inverse_optimality_optimal`, `nonlinear_inverse_optimality_gain_margin`).
- `EconomicMPC.lean` (`CORE-46`, 30 theorems): rotated stage costs under a strict-dissipativity hypothesis (`EconomicMPC.rotatedStageCost_pos`, `EconomicMPC.rotatedStageCost_nonneg`, `EconomicMPC.rotatedStageCost_lower_bound`), the normalized rotated value function and its minimizers (`EconomicMPC.rotatedValue_eq`, `EconomicMPC.rotatedValue_eq_normalized`, `EconomicMPC.rotatedValue_pos`, `EconomicMPC.rotatedValue_steady`, `EconomicMPC.rotated_isMinOn_iff`), Lyapunov descent and closed-loop asymptotic stability (`EconomicMPC.lyapunov_descent`, `EconomicMPC.economicValue_descent`, `EconomicMPC.asymptotic_stability`, `EconomicMPC.closedLoop_tendsto`), shifted and recursive feasibility (`EconomicMPC.shift_feasible`, `EconomicMPC.recursive_feasibility`, `EconomicMPC.closedLoop_feasible`, `EconomicMPC.exists_closedLoop`), and asymptotic average performance (`EconomicMPC.averageCost_le`, `EconomicMPC.limsup_averageCost_le`, `EconomicMPC.eventually_averageCost_le`).
- Registered: `CORE-13`, `CORE-29`–`CORE-30`, `CORE-46` (79 theorems), `M2-C4` (4 audited `Prop`s) and `COMP-M2-C4` (4). Foundation Catalog: 2 remaining open modules (`catalog/domains/OptimalControl.yaml`).

### RobustAndAdaptive (layer 3)

- `LMIAndDisturbance.lean` (`CORE-14`, 8 theorems): the S-procedure (`s_procedure_sufficient`, `s_procedure_quadratic`), ellipsoid containment (`ellipsoid_subset_of_matrix_le`), polytopic uncertainty (`polytopicMatrix`, `polytopic_continuous_lyapunov_stability`, `polytopic_discrete_contraction`), sector nonlinearities (`InSector`, `circle_criterion_exponential_stability`), and bounded disturbances (`linear_disturbance_ultimate_bound`).
- `SlidingModeControl.lean` (`CORE-31`, 8 theorems): finite-time reaching (`sliding_reaching_finite_time`), surface invariance (`sliding_manifold_invariant`), equivalent-control matched-disturbance rejection (`equivalentControl_matched_invariance`, `equivalentDynamics_indep_disturbance`), regular-form sliding dynamics (`regularForm_sliding_dynamics`), and boundary-layer ultimate bounds (`boundaryLayer_sliding_ultimate_bound`).
- `AdaptiveControl.lean` (`CORE-32`, 9 theorems): matched-form model-reference adaptive control (`mrac_energy_nonincreasing`, `mrac_signals_bounded`), Barbalat tracking convergence (`mrac_tracking_error_tendsto_zero`), and persistent-excitation exponential parameter convergence (`gradient_identifier_exponential_decay_under_pe`, `mrac_parameter_convergence_under_pe`).
- Registered: `CORE-14`, `CORE-31`–`CORE-32` (25 theorems). Foundation Catalog: 5 remaining open modules (`catalog/domains/RobustAndAdaptive.yaml`).

### Estimation (layer 3)

- `ObserversAndSeparation.lean` (`CORE-15`, 5 theorems): continuous and discrete Luenberger observers and their error dynamics (`continuous_luenberger_error_dynamics`, `discrete_luenberger_error_dynamics`), the error bound under quantized, noisy measurement (`quantized_noisy_measurement_error_le`), an ISS decay bound for the observer error (`observer_iss_error_decay`), and exponential stability of the observer-controller loop (`compositeObserverEnergy`, `observer_controller_separation_exponential_stability`).
- `LipschitzCircleObservers.lean` (`CORE-33`, 4 theorems): Thau and Rajamani LMI Lipschitz nonlinear observers (`thau_lipschitz_observer_exp_convergence`, `rajamani_lmi_lipschitz_observer_exp_convergence`), measurement-noise bounds (`lipschitz_observer_measurement_noise_bound`), and Arcak–Kokotović circle-criterion observers (`arcak_kokotovic_circle_observer_exp_convergence`).
- Registered: `CORE-15`, `CORE-33` (9 theorems), `M2-C2` (3 audited `Prop`s) and `COMP-M2-C2` (3). Foundation Catalog: 4 remaining open modules (`catalog/domains/Estimation.yaml`).

### CertificateCheckers (layer 3)

- `Core.lean` (`CORE-08`, 20 theorems): `RatLDLT` with `verify`, `quadForm_nonneg`, `quadForm_pos_of_ne_zero` and the Lyapunov-derivative theorems `RatLDLT.lyapunov` and `RatLDLT.lyapunov_hasDerivAt`; `RatInterval` arithmetic with soundness lemmas; `RatBox`; `RatSOSCert` and `RatGramSOS.eval_nonneg`.
- `MatrixCertificates.lean` (`CORE-09`, 9 theorems): `ratMatEq` and its soundness, `RatLDLT.realMatrix_posDef`, and the certificate records `RatRayleighCert`, `RatContinuousLyapunovCert`, `RatDiscreteContractionCert` and `RatSchurComplementCert`, each with a `verify` function and a `sound` theorem.
- `SOSCertificates.lean` (`CORE-34`, 16 theorems): exact rational PSD `LDLᵀ` Gram certificates (`verify_psd`, `posSemidef`, `ratGramSOS_isSumSq`), real SOS-Gram equivalence (`isSumSq_iff_exists_gramPoly`), semialgebraic multiplier soundness (`sos_nonneg_on_semialgebraic_set`), and polynomial Lie-derivative sublevel Lyapunov certificates (`polyLieDerivative_hasDerivAt`, `sos_sublevel_lyapunov_certificate`).
- `RationalProjection.lean` (`CORE-35`, 13 theorems): row-sum matrix perturbation bounds (`quadForm_abs_le_maxRowSum`, `posDef_add_diagShift_of_perturbation`), rational orthogonal projection with residual bounds (`orthogonalProjection_rat_and_residual_bound`, `affineProjection_distance_bound`), and exact rational `LDLᵀ` SOS rounding certificates (`ratRoundProjectGram_preserves_pd`, `exists_ratLDLT_of_posDef`).
- `SpectralRationalProjection.lean` (`CORE-47`, 14 theorems): spectral-norm bounds and Weyl perturbation (`spectralNorm_le_iff`, `spectralNorm_le_frobenius`, `spectralNorm_le_maxRowSum`, `quadForm_abs_le_spectralNorm`, `posDef_of_spectral_perturbation`), existence and uniqueness of the Gram orthogonal projection (`existsUnique_gramOrthogonalProjection`, `IsGramOrthogonalProjection.unique`, `exists_rowSpaceInverse`), vectorized Gram-subspace membership and rational rounding with Frobenius and ℓ² residual bounds (`mem_gramAffineSubspace_iff_mulVec`, `mem_map_gramAffineSubspace_iff_mulVec`, `gramFrobeniusNorm_sq`, `gramOrthogonalProjection_rat_and_residual_bound`, `orthogonalProjection_rat_and_l2_residual_bound`), and preservation of positive definiteness on infeasible rational SOS inputs (`ratRoundProjectGram_infeasible_preserves_pd`).
- Registered: `CORE-08`, `CORE-09`, `CORE-34`–`CORE-35`, `CORE-47` (72 theorems), `M1-C3` (4 theorems) and `COMP-C3` (2). Foundation Catalog: 2 remaining open modules (`catalog/domains/CertificateCheckers.yaml`).

The trusted content is the statement of each `sound` theorem and the kernel's evaluation of `verify`. The rational data may come from any source.

### DigitalImplementation (layer 4)

- `Assumptions.lean` (`CORE-06`, 15 theorems): `SamplingSpec`, `sampleIndex`, `sampleTime`, `zohHold`, `zohSampledFeedback` with the lemmas that the held value is constant on each sampling interval; `InputSaturationSpec` with `clampSat` (idempotent, 1-Lipschitz, equal to the identity inside the limits); `ActuationDelaySpec`, `delayedSignal`; `MeasurementErrorSpec`, `IsBoundedMeasurement`; the bundle `DigitalImplementationAssumptions` with `SingleStepDelay` and `zohDelayedSaturatedControl`.
- `EventAndQuantization.lean` (`CORE-07`, 10 theorems): `EventTriggerSchedule` with `HasUniformMIET` and `IsZenoFree` (uniform minimum inter-event time implies Zeno-freedom); `UniformQuantizerSpec`, `quantizeScalar`, `quantizeVec` (error at most half a step); `PacketDropoutSpec`, `HasBoundedDropouts`, `lastReceivedIndex` and the bound on the age of the last received sample.
- `ExactZOHDiscretization.lean` (`CORE-36`, 11 theorems): exact ZOH matrix-exponential discretization (`exact_zoh_step_formula`, `zoh_exact_sample_recurrence`, `zoh_multistep_discrete_equivalence`), Lyapunov contraction preservation (`zoh_preserves_lyapunov_stability`), and harmonic-oscillator pathological sampling (`harmonic_oscillator_controllable`, `harmonic_oscillator_pathological_sampling`).
- `PredictorFeedback.lean` (`CORE-37`, 10 theorems): Artstein input-delay reduction (`artstein_delay_free_dynamics`, `artstein_controllable_iff`, `artstein_stabilizable_iff`, `artstein_feedback_charpoly`), and continuous-history predictor-feedback decay (`predictor_eq_future_state`, `predictor_feedback_exponential_stability`, `predictor_feedback_input_decay`).
- `DataRateTheorem.lean` (`CORE-48`, 12 theorems): volume necessity for complex modes (`dataRate_volume_necessity`, `dataRate_volume_necessity_of_blocks`, `dataRate_det_necessity`), the scalar Wong–Brockett characterization (`scalar_dataRate_necessity`, `scalar_dataRate_sufficiency`, `scalar_dataRate_iff`, `scalarZoom_global`), diagonalizable multidimensional zoom-in/zoom-out sufficiency with its codebook cardinality (`diagonal_dataRate_sufficiency`, `diagonalZoom_card`, `unstableBitRate_of_blocks`), the two-symbol alphabet bound (`two_le_alphabet`), and the finite control alphabet of a feedback codec (`FeedbackCodec.finiteControl`).
- Registered: `CORE-06`, `CORE-07`, `CORE-36`–`CORE-37`, `CORE-48` (58 theorems), `M2-C1` (3 audited `Prop`s) and `COMP-M2-C1` (3). Foundation Catalog: 5 remaining open modules (`catalog/domains/DigitalImplementation.yaml`).

This is the domain in which implementation assumptions are typed. A result for a sampled loop should take these structures as arguments, not restate their content inline.

### Applications (layer 4)

- `Benchmarks.lean` (`CORE-16`, 13 theorems): `ExothermicCSTR` with its vector field, inward mass balance and Arrhenius rate bound; `MicrogridDroopModel` with a canonical certificate (`canonicalMicrogridCert_verify`) and `canonicalMicrogrid_exp_decay`; `brockettIntegrator` and `unicycleKinematics` with `brockettIntegrator_rank_drop_at_zero`; the discretized double integrator with a positive-definite controllability Gramian; and boost-converter mode matrices with Lyapunov certificates and `boostConverterModeMatrix_hurwitz`.
- `ManipulatorPDControl.lean` (`CORE-38`, 8 theorems): rigid-link manipulator skew-symmetric passivity (`manipulator_passive_from_skew_symmetry`), PD gravity-compensated stability and global convergence (`manipulator_pd_gravity_comp_stability`, `manipulator_pd_gravity_comp_convergence`), and uncompensated steady-state gravity droop (`manipulator_pd_uncompensated_gravity_error`, `pendulum_pd_uncompensated_droop`).
- `PlatoonStringStability.lean` (`CORE-39`, 13 theorems): time-domain `L2` cascade attenuation (`l2_geometric_attenuation`, `l2_string_stability_of_unit_gain`), first-order-lag `L∞` peak string stability (`linf_string_stability_of_first_order_lag`), and PD predecessor-following constant-spacing instability vs. time-headway string stability (`constant_spacing_string_instability`, `time_headway_string_stability`).
- `NetworkConsensus.lean` (`CORE-40`, 21 theorems): weight-balanced graph Laplacian Dirichlet identity (`graphLaplacian_quadForm_eq_balanced`, `graphLaplacian_posSemidef`), kernel dimension (`graphLaplacian_finrank_ker`), average conservation (`consensus_average_invariant`), complete-graph spectral gap (`completeGraph_spectral_gap`), and exponential consensus (`consensus_exponential_convergence`).
- `SwingEquationTransientStability.lean` (`CORE-41`, 18 theorems): single-machine infinite-bus swing equation energy dissipation (`swingEnergy_deriv`), equilibrium classification and overload nonexistence (`swing_equilibria`, `swing_no_equilibrium_of_overload`), critical energy basin (`swing_stability_region_compact`, `swing_stability_region_invariant`, `swing_asymptotic_convergence_in_well`), and linearized saddle characterization (`swing_saddle`).
- `GraphSpectralGapConsensus.lean` (`CORE-49`, 13 theorems): positive algebraic connectivity of the graph Laplacian on undirected and balanced digraphs (`graphLaplacian_algebraic_connectivity`, `balanced_graphLaplacian_algebraic_connectivity`, `IsAlgebraicConnectivity.minimum`, `IsAlgebraicConnectivity.quotient_minimum`), the symmetric part of the Laplacian and connectivity inherited from strong connectivity (`symmetricPart_symm`, `symmetricPart_isHermitian`, `symmetricPart_quadForm`, `graphLaplacian_symmetricPart`, `symmetricPart_connected_of_strongly_connected`), and the unconditional Fiedler-rate consensus bounds (`undirected_consensus_fiedler_rate`, `balanced_digraph_consensus_fiedler_rate`, `zeroSumUnitSphere_isCompact`, `zeroSumUnitSphere_nonempty`).
- Registered: `CORE-16`, `CORE-38`–`CORE-41`, `CORE-49` (86 theorems). Foundation Catalog: 3 remaining open modules (`catalog/domains/Applications.yaml`).

Benchmark parameters are fixed values, several of them normalized. A theorem about an instance says nothing about other parameters.

## Counting convention

Verified-theorem counts are the lengths of `verified_declarations` across all `proved` entries in `formalization.yaml` (`617` across `CORE-01`–`CORE-49` plus `16` across `M1-C1`–`M1-C4`, totaling `633`). Private helper lemmas in `Proof.lean` files are not counted. Audited-declaration counts in the domain matrix are the lengths of `audited_declarations` on `statement_audited` entries (`42` across 16 entries).



