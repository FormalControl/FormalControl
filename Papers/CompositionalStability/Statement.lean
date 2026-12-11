import ControlPaperLib.Foundations.Dynamics
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

namespace Papers.CompositionalStability

open Set Filter ControlPaperLib.Foundations
open scoped Matrix Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

def IsSkewSymm {ι : Type*} (A : Matrix ι ι ℝ) : Prop := Aᵀ = -A

/-- The dissipative quadratic-form condition; only the symmetric part contributes. -/
def HasNonnegativeQuadraticForm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Vec n, 0 ≤ v ⬝ᵥ (R *ᵥ v)

structure PortHamiltonianSystem (n m : ℕ) where
  J : Vec n → Matrix (Fin n) (Fin n) ℝ
  R : Vec n → Matrix (Fin n) (Fin n) ℝ
  G : Vec n → Matrix (Fin n) (Fin m) ℝ
  H : Vec n → ℝ
  gradH : Vec n → Vec n
  skew : ∀ x, IsSkewSymm (J x)
  dissipation : ∀ x, HasNonnegativeQuadraticForm (R x)
  gradient : ∀ x, ∃ L : Vec n →L[ℝ] ℝ, HasFDerivAt H L x ∧ ∀ v, L v = gradH x ⬝ᵥ v

namespace PortHamiltonianSystem

variable {n m : ℕ} (S : PortHamiltonianSystem n m)

noncomputable def dynamics (x : Vec n) (u : Vec m) : Vec n :=
  (S.J x - S.R x) *ᵥ S.gradH x + S.G x *ᵥ u

noncomputable def output (x : Vec n) : Vec m := (S.G x)ᵀ *ᵥ S.gradH x

noncomputable def loss (x : Vec n) : ℝ := S.gradH x ⬝ᵥ (S.R x *ᵥ S.gradH x)

end PortHamiltonianSystem

/-- Power balance along a forward solution, including the right derivative at zero. -/
def portHamiltonian_passivity_inequality : Prop :=
  ∀ (n m : ℕ) (S : PortHamiltonianSystem n m) (x : ℝ → Vec n) (u : ℝ → Vec m),
    IsControlledSolutionIci S.dynamics u (x 0) x →
    let E := S.H ∘ x
    let y := S.output ∘ x
    (∀ t ≥ 0, HasDerivWithinAt E (y t ⬝ᵥ u t - S.loss (x t)) (Ici 0) t ∧
      derivWithin E (Ici 0) t ≤ y t ⬝ᵥ u t) ∧
    ((∀ t ≥ 0, u t = 0) → AntitoneOn E (Ici 0))

/-- A full skew matrix acts on the disjoint union of the two port index sets. -/
def portHamiltonian_skew_interconnection_passive : Prop :=
  ∀ (n₁ n₂ m : ℕ) (S₁ : PortHamiltonianSystem n₁ m) (S₂ : PortHamiltonianSystem n₂ m)
    (F : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (x₁ : ℝ → Vec n₁) (x₂ : ℝ → Vec n₂) (u₁ u₂ : ℝ → Vec m)
    (ext : ℝ → (Fin m ⊕ Fin m) → ℝ),
    IsSkewSymm F →
    IsControlledSolutionIci S₁.dynamics u₁ (x₁ 0) x₁ →
    IsControlledSolutionIci S₂.dynamics u₂ (x₂ 0) x₂ →
    let y := fun t => Sum.elim (S₁.output (x₁ t)) (S₂.output (x₂ t))
    let E := fun t => S₁.H (x₁ t) + S₂.H (x₂ t)
    (∀ t ≥ 0, Sum.elim (u₁ t) (u₂ t) = F *ᵥ y t + ext t) →
    (∀ t ≥ 0, HasDerivWithinAt E
      (y t ⬝ᵥ ext t - S₁.loss (x₁ t) - S₂.loss (x₂ t)) (Ici 0) t ∧
      derivWithin E (Ici 0) t ≤ y t ⬝ᵥ ext t) ∧
    ((∀ t ≥ 0, ext t = 0) → AntitoneOn E (Ici 0))

/-- The output penalty is its squared Euclidean norm in port coordinates. -/
def DissipatesOn {m : ℕ} (V : ℝ → ℝ) (u y : ℝ → Vec m) (δ : ℝ) : Prop :=
  ∀ t ≥ 0, DifferentiableWithinAt ℝ V (Ici 0) t ∧
    derivWithin V (Ici 0) t ≤ y t ⬝ᵥ u t - δ * (y t ⬝ᵥ y t)

/-- Substitute the negative-feedback port equations into both component inequalities. -/
def NegativeFeedbackRun {n₁ n₂ m : ℕ} (V₁ : Vec n₁ → ℝ) (V₂ : Vec n₂ → ℝ)
    (δ₁ δ₂ : ℝ) (x₁ : ℝ → Vec n₁) (x₂ : ℝ → Vec n₂) (r₁ r₂ y₁ y₂ : ℝ → Vec m) : Prop :=
  DissipatesOn (V₁ ∘ x₁) (fun t => r₁ t - y₂ t) y₁ δ₁ ∧
  DissipatesOn (V₂ ∘ x₂) (fun t => r₂ t + y₁ t) y₂ δ₂

def negative_feedback_passivity_stability : Prop :=
  ∀ (n₁ n₂ m : ℕ) (V₁ : Vec n₁ → ℝ) (V₂ : Vec n₂ → ℝ) (δ₁ δ₂ : ℝ),
    (∀ x, 0 ≤ V₁ x) → (∀ x, 0 ≤ V₂ x) → 0 ≤ δ₁ → 0 ≤ δ₂ →
    (∀ (x₁ : ℝ → Vec n₁) (x₂ : ℝ → Vec n₂) (r₁ r₂ y₁ y₂ : ℝ → Vec m),
      NegativeFeedbackRun V₁ V₂ δ₁ δ₂ x₁ x₂ r₁ r₂ y₁ y₂ →
      let V := fun t => V₁ (x₁ t) + V₂ (x₂ t)
      ∀ t ≥ 0, DifferentiableWithinAt ℝ V (Ici 0) t ∧
        derivWithin V (Ici 0) t ≤ r₁ t ⬝ᵥ y₁ t + r₂ t ⬝ᵥ y₂ t -
          δ₁ * (y₁ t ⬝ᵥ y₁ t) - δ₂ * (y₂ t ⬝ᵥ y₂ t)) ∧
    (∀ (α₁ α₂ αup : ℝ → ℝ), IsClassKInf α₁ → IsClassKInf α₂ → IsClassKInf αup →
      (∀ x, α₁ ‖x‖ ≤ V₁ x) → (∀ x, α₂ ‖x‖ ≤ V₂ x) →
      (∀ a b, V₁ a + V₂ b ≤ αup (max ‖a‖ ‖b‖)) →
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ (x₁ : ℝ → Vec n₁) (x₂ : ℝ → Vec n₂) (y₁ y₂ : ℝ → Vec m),
          NegativeFeedbackRun V₁ V₂ δ₁ δ₂ x₁ x₂ 0 0 y₁ y₂ →
          max ‖x₁ 0‖ ‖x₂ 0‖ < δ → ∀ t ≥ 0, max ‖x₁ t‖ ‖x₂ t‖ < ε)

/-- On a nonempty compact time interval the maximum of a continuous signal is
an admissible bound M. Monotonicity of the gain gives the converse implication. -/
def IntervalISSEstimate (z w : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (γ γu : ℝ → ℝ) (U : ℝ) : Prop :=
  ∀ s ≥ 0, ∀ t ≥ s, ∀ M : ℝ, (∀ τ ∈ Icc s t, w τ ≤ M) →
    z t ≤ max (β (z s) (t - s)) (max (γ M) (γu U))

def nonlinear_iss_small_gain_theorem : Prop :=
  ∀ (z₁ z₂ : ℝ → ℝ) (β₁ β₂ : ℝ → ℝ → ℝ) (γ₁ γ₂ γ₁u γ₂u : ℝ → ℝ) (U : ℝ),
    0 ≤ U → (∀ t ≥ 0, 0 ≤ z₁ t ∧ 0 ≤ z₂ t) →
    ContinuousOn z₁ (Ici 0) → ContinuousOn z₂ (Ici 0) →
    IsClassKL β₁ → IsClassKL β₂ →
    IsClassKInf γ₁ → IsClassKInf γ₂ → IsClassKInf γ₁u → IsClassKInf γ₂u →
    (∀ r > 0, γ₁ (γ₂ r) < r) →
    IntervalISSEstimate z₁ z₂ β₁ γ₁ γ₁u U →
    IntervalISSEstimate z₂ z₁ β₂ γ₂ γ₂u U →
    (∃ B : ℝ, ∀ t ≥ 0, z₁ t ≤ B ∧ z₂ t ≤ B) ∧
    (U = 0 → Tendsto z₁ atTop (𝓝 0) ∧ Tendsto z₂ atTop (𝓝 0)) ∧
    (let G₁ := max (γ₁u U) (γ₁ (γ₂u U))
     let G₂ := max (γ₂u U) (γ₂ (γ₁u U))
     ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t ≥ T, z₁ t ≤ G₁ + ε ∧ z₂ t ≤ G₂ + ε)

end Papers.CompositionalStability
