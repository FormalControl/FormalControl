# Kernel-Verified Proofs Index

This index lists only theorems whose Lean 4 proofs compile with **zero `sorry`** and pass transitive `#print axioms` auditing.

| ID | Domain | Path | Verified Theorems | Axioms |
|---|---|---|---|---|
| `M1-C1` | `Safety` | `Papers/SampledDataCBF/Proof.lean` | `Papers.SampledDataCBF.sampledDataCBF_zoh_interSample_invariance_proved`, `Papers.SampledDataCBF.sampledDataCBF_digital_assumptions_invariance_proved`, `Papers.SampledDataCBF.sampledDataCBF_critical_period_violation_proved` | `standard_only` |
| `M1-C2` | `Composition` | `Papers/CompositionalStability/Proof.lean` | `Papers.CompositionalStability.portHamiltonian_passivity_inequality_proved`, `Papers.CompositionalStability.portHamiltonian_skew_interconnection_passive_proved`, `Papers.CompositionalStability.negative_feedback_passivity_stability_proved`, `Papers.CompositionalStability.nonlinear_iss_small_gain_theorem_proved` | `standard_only` |
| `M1-C3` | `CertificateCheckers` | `Papers/CertifiedEngineering/Proof.lean` | `Papers.CertifiedEngineering.cstr_box_invariance_of_certificate_proved`, `Papers.CertifiedEngineering.cstr_thermal_runaway_certified_safety_proved`, `Papers.CertifiedEngineering.microgrid_droop_lmi_certified_stability_proved`, `Papers.CertifiedEngineering.robot_obstacle_safety_filter_certified_proved` | `standard_only` |
| `M1-C4` | `Stability` | `Papers/ClassicalObstructions/Proof.lean` | `Papers.ClassicalObstructions.brockett_c1_invertible_linearization_image_condition_proved`, `Papers.ClassicalObstructions.brockett_integrator_and_unicycle_fail_image_condition_proved`, `Papers.ClassicalObstructions.nonholonomic_no_invertible_c1_stabilizer_proved`, `Papers.ClassicalObstructions.brockett_continuous_obstruction_from_degree_principle_proved`, `Papers.ClassicalObstructions.aizerman_conjecture_false_dim3_proved` | `standard_only` |
