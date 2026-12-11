import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace ComparatorChallenges.ClassicalObstructions

open Filter ControlPaperLib.Foundations
open scoped Matrix Topology

private abbrev State := Fin 3 → ℝ
private abbrev Input := Fin 2 → ℝ

/-- Both kinematic plants preclude a continuously differentiable static feedback
with nonsingular closed-loop derivative at the equilibrium. -/
def nonholonomic_no_invertible_c1_stabilizer : Prop :=
  ∀ f : State → Input → State,
    (f = (fun x u => ![u 0, u 1, x 0 * u 1 - x 1 * u 0]) ∨
     f = (fun x u => ![u 0 * Real.cos (x 2), u 0 * Real.sin (x 2), u 1])) →
    ¬ ∃ (k : State → Input) (L : State ≃L[ℝ] State),
      k 0 = 0 ∧ f 0 (k 0) = 0 ∧ ContDiffAt ℝ 1 k 0 ∧
      HasStrictFDerivAt (fun x => f x (k x)) (L : State →L[ℝ] State) 0

def aizerman_conjecture_false_dim3 : Prop :=
  ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b c : State) (lo hi : ℝ) (φ : ℝ → ℝ),
    lo < hi ∧ Continuous φ ∧ φ 0 = 0 ∧
    (∀ s : ℝ, s ≠ 0 → lo * s ^ 2 < s * φ s ∧ s * φ s < hi * s ^ 2) ∧
    (∀ k ∈ Set.Ioo lo hi, ∃ C > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∀ (a : State) (x : ℝ → State),
        IsGlobalForwardSolution (fun z => (A + k • Matrix.vecMulVec b c) *ᵥ z) a x →
        ∀ t ≥ 0, ∑ i, (x t i) ^ 2 ≤ C * Real.exp (-lam * t) * ∑ i, (a i) ^ 2) ∧
    ∃ (a : State) (x : ℝ → State), a ≠ 0 ∧
      IsGlobalForwardSolution (fun z => A *ᵥ z + φ (c ⬝ᵥ z) • b) a x ∧ ¬ Tendsto x atTop (𝓝 0)

end ComparatorChallenges.ClassicalObstructions
