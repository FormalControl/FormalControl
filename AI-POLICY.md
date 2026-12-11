# AI-Assisted Formalization & Verification Policy

FormalControl welcomes human-authored and AI-assisted Lean 4 formalizations under strict machine-checked and semantic integrity rules:

1. **Zero `sorry` for Claimed Proofs**: Every theorem listed in `PROOFS.md` or marked `status: proved` in `formalization.yaml` must compile cleanly under the Lean 4 kernel with zero `sorry`.
2. **Transitive Axiom Auditing (`#print axioms`)**: Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are permitted, plus explicitly audited upstream textbook theorems isolated in `ControlPaperLib/Megatheorems/`.
3. **Immutable Statements & Assumptions**: Automated proof-repair loops may never alter locked `Statement.lean`, `ComparatorChallenges/`, or `DigitalImplementationAssumptions`.
4. **Explicit Digital & Physical Assumptions**: Sampling intervals, zero-order hold, actuation delays, input bounds, model uncertainty, and numerical tolerances must be encoded as explicit typed hypotheses, never hidden inside definitions.
5. **License Hygiene**: Only permissive, compatible upstream dependencies (Apache-2.0, MIT, BSD) may be imported or adapted; copyleft (e.g., GPL) and non-commercial / anti-AI licensed codebases are strictly excluded.
