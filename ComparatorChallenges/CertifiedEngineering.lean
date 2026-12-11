import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.CertificateCheckers.Core
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace ComparatorChallenges.CertifiedEngineering

open ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators

/-- Direct component equations for the constant-jacket benchmark. -/
noncomputable def reactor (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let consumption := arrhenius (1/2) 8000 (8314/1000) (z 1) * z 0
  ![(4/5 - z 0) / 10 - consumption,
    (330 - z 1) / 10 + 24 * consumption - (z 1 - 290) / 5]

def operatingBox : RatBox 2 := ![⟨1/10, 1, by norm_num⟩, ⟨300, 360, by norm_num⟩]

/-- Compare a common rational rate enclosure against independent scalar
    balance bounds on the four faces, then certify the trajectory itself. -/
def cstr_thermal_runaway_certified_safety : Prop :=
  ∃ K : RatInterval, K.lo = 0 ∧ K.hi = 1/2 ∧
    (∀ T : ℝ, 300 ≤ T → T ≤ 360 → K.mem (arrhenius (1/2) 8000 (8314/1000) T)) ∧
    0 < (4/5 - 1/10) / 10 - K.hi / 10 ∧ (4/5 - 1) / 10 - K.lo < 0 ∧
    0 < (330 - 300) / 10 + 24 * K.lo / 10 - (300 - 290) / 5 ∧
    (330 - 360) / 10 + 24 * K.hi - (360 - 290) / 5 < 0 ∧
    ∀ (z₀ : Fin 2 → ℝ) (z : ℝ → Fin 2 → ℝ), operatingBox.mem z₀ →
      IsForwardSolutionIci reactor z₀ z →
      ∀ t ≥ 0, operatingBox.mem (z t) ∧ z t 1 ≤ 360

noncomputable def droop : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, -1, 0; 0, -1, -2]

/-- The challenger supplies the rational factors. Both the matrix identity
    and the estimate on the squared Euclidean norm are observable outcomes. -/
def microgrid_droop_lmi_certified_stability : Prop :=
  ∃ P Q : RatLDLT 3, P.verify = true ∧ Q.verify = true ∧
    Q.realMatrix = -(droopᵀ * P.realMatrix + P.realMatrix * droop) ∧
    ∀ (x₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
      IsForwardSolutionIci (fun z => droop *ᵥ z) x₀ x →
      ∀ t ≥ 0, (∑ i, (x t i)^2) ≤ 44 * Real.exp (-(2/11) * t) * (∑ i, (x₀ i)^2)

end ComparatorChallenges.CertifiedEngineering
