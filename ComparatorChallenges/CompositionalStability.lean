import ControlPaperLib.Foundations.Dynamics
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

namespace ComparatorChallenges.CompositionalStability

open Set Filter ControlPaperLib.Foundations
open scoped Matrix Topology

abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- Specify the two measured port signals and the state equation directly
from the Hamiltonian, its differential and the three coefficient matrices. -/
def HamiltonianPortTrajectory {n m : ℕ}
    (H : Coordinates n → ℝ) (x : ℝ → Coordinates n) (u y : ℝ → Coordinates m) : Prop :=
  ∃ (J R : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (G : Coordinates n → Matrix (Fin n) (Fin m) ℝ) (p : Coordinates n → Coordinates n),
    (∀ a, (J a)ᵀ = -(J a)) ∧
    (∀ a v, 0 ≤ v ⬝ᵥ (R a *ᵥ v)) ∧
    (∀ a, DifferentiableAt ℝ H a ∧ ∀ v, fderiv ℝ H a v = p a ⬝ᵥ v) ∧
    ∀ t ≥ 0, y t = (G (x t))ᵀ *ᵥ p (x t) ∧
      HasDerivWithinAt x
        ((J (x t) - R (x t)) *ᵥ p (x t) + G (x t) *ᵥ u t) (Ici 0) t

def portHamiltonian_skew_interconnection_passive : Prop :=
  ∀ (n₁ n₂ m : ℕ) (H₁ : Coordinates n₁ → ℝ) (H₂ : Coordinates n₂ → ℝ)
    (x₁ : ℝ → Coordinates n₁) (x₂ : ℝ → Coordinates n₂)
    (u₁ u₂ y₁ y₂ : ℝ → Coordinates m)
    (F : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (r : ℝ → (Fin m ⊕ Fin m) → ℝ),
    HamiltonianPortTrajectory H₁ x₁ u₁ y₁ → HamiltonianPortTrajectory H₂ x₂ u₂ y₂ →
    Fᵀ = -F →
    (∀ t ≥ 0, Sum.elim (u₁ t) (u₂ t) = F *ᵥ Sum.elim (y₁ t) (y₂ t) + r t) →
    let V := fun t => H₁ (x₁ t) + H₂ (x₂ t)
    (∀ t ≥ 0, ∃ d : ℝ, HasDerivWithinAt V d (Ici 0) t ∧
      d ≤ Sum.elim (y₁ t) (y₂ t) ⬝ᵥ r t) ∧
    ((∀ t ≥ 0, r t = 0) → ∀ s ≥ 0, ∀ t ≥ s, V t ≤ V s)

/-- A restarted max-form estimate using the actual peak on the observation interval. -/
def PeakEstimate (z w : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (inputGain : ℝ) : Prop :=
  ∀ s ≥ 0, ∀ t ≥ s, z t ≤ max (β (z s) (t - s))
    (max (γ (sSup (w '' Icc s t))) inputGain)

def nonlinear_iss_small_gain_theorem : Prop :=
  ∀ (z₁ z₂ : ℝ → ℝ) (U : ℝ) (β₁ β₂ : ℝ → ℝ → ℝ) (γ₁ γ₂ γ₁u γ₂u : ℝ → ℝ),
    0 ≤ U → (∀ t ≥ 0, 0 ≤ z₁ t ∧ 0 ≤ z₂ t) →
    ContinuousOn z₁ (Ici 0) → ContinuousOn z₂ (Ici 0) →
    IsClassKL β₁ → IsClassKL β₂ → IsClassKInf γ₁ → IsClassKInf γ₂ →
    IsClassKInf γ₁u → IsClassKInf γ₂u → (∀ r > 0, γ₁ (γ₂ r) < r) →
    PeakEstimate z₁ z₂ β₁ γ₁ (γ₁u U) → PeakEstimate z₂ z₁ β₂ γ₂ (γ₂u U) →
    (∃ B : ℝ, ∀ t ≥ 0, max (z₁ t) (z₂ t) ≤ B) ∧
    (U = 0 → Tendsto z₁ atTop (𝓝 0) ∧ Tendsto z₂ atTop (𝓝 0)) ∧
    (let G₁ := max (γ₁u U) (γ₁ (γ₂u U))
     let G₂ := max (γ₂u U) (γ₂ (γ₁u U))
     ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t ≥ T, z₁ t ≤ G₁ + ε ∧ z₂ t ≤ G₂ + ε)

end ComparatorChallenges.CompositionalStability
