import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.CertificateCheckers.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace ComparatorChallenges.SwitchedAverageDwellTime

open Set Filter ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators

private def schedule (s : ℕ → ℝ) : Prop :=
  s 0 = 0 ∧ StrictMono s ∧ Tendsto s atTop atTop

private def follows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ → ℝ) (field : ℕ → E → E) (u : ℝ → E) : Prop :=
  ContinuousOn u (Ici 0) ∧ ∀ k : ℕ, ∀ t ∈ Icc (s k) (s (k + 1)),
    HasDerivWithinAt u (field k (u t)) (Icc (s k) (s (k + 1))) t

def switched_average_dwell_time_exponential_stability : Prop :=
  ∀ (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ι → E → E) (W : ι → E → ℝ) (lo hi gain rate chatter dwell : ℝ),
    0 < lo → 0 < hi → 1 ≤ gain → 0 < rate → 0 ≤ chatter → 0 < dwell →
    Real.log gain < rate * dwell →
    (∀ j y, lo * ‖y‖ ^ 2 ≤ W j y ∧ W j y ≤ hi * ‖y‖ ^ 2) →
    (∀ i j y, W j y ≤ gain * W i y) →
    (∀ j y, ∃ L : E →L[ℝ] ℝ, HasFDerivAt (W j) L y ∧ L (F j y) ≤ -rate * W j y) →
    ∀ (s : ℕ → ℝ) (m : ℕ → ι) (u : ℝ → E), schedule s →
      follows s (fun k => F (m k)) u → (∀ k : ℕ, (k : ℝ) ≤ chatter + s k / dwell) →
      0 < rate - Real.log gain / dwell ∧ ∀ t ≥ 0, ‖u t‖ ^ 2 ≤
        hi / lo * gain ^ chatter * Real.exp (-(rate - Real.log gain / dwell) * t) * ‖u 0‖ ^ 2

private abbrev State := Fin 2 → ℝ

private def energy (y : State) : ℝ := ∑ i, (y i) ^ 2

def hurwitz_pair_fast_switching_instability_counterexample : Prop :=
  ∃ A : Bool → Matrix (Fin 2) (Fin 2) ℝ,
    (∀ j, ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (a : State) (u : ℝ → State),
      IsForwardSolutionIci (fun y => A j *ᵥ y) a u →
      ∀ t ≥ 0, energy (u t) ≤ K * Real.exp (-r * t) * energy a) ∧
    ∃ (h : ℝ) (s : ℕ → ℝ) (m : ℕ → Bool) (a : State) (u : ℝ → State),
      0 < h ∧ (∀ k : ℕ, s k = (k : ℝ) * h) ∧ (∀ k, m (k + 1) = !(m k)) ∧
      a ≠ 0 ∧ u 0 = a ∧ schedule s ∧ follows s (fun k y => A (m k) *ᵥ y) u ∧
      Tendsto (fun t => energy (u t)) atTop atTop

private def boost (closed : Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  if closed then !![-1, 0; 0, -2] else !![-1, -1; 2, -2]

/-- Supply the rational factors for the two storage functions and their losses,
then bound the squared current and voltage deviations for every allowed switch sequence. -/
def switched_power_converter_certified_adt_stability : Prop :=
  ∃ P Q : Bool → RatLDLT 2,
    (∀ j, (P j).A = (if j then !![1, 0; 0, 1] else !![2, 0; 0, 1]) ∧
      (Q j).A = (if j then !![2, 0; 0, 4] else !![4, 0; 0, 4]) ∧
      (P j).verify = true ∧ (Q j).verify = true ∧
      (Q j).A = -((boost j)ᵀ * (P j).A + (P j).A * boost j)) ∧
    (∀ i j (y : State),
      let w := fun k => y ⬝ᵥ ((P k).realMatrix *ᵥ y)
      energy y ≤ w i ∧ w i ≤ 2 * energy y ∧ w j ≤ 2 * w i ∧
        2 * w i ≤ y ⬝ᵥ ((Q i).realMatrix *ᵥ y)) ∧
    Real.log 2 < 2 ∧
    ∀ (b : ℝ) (s : ℕ → ℝ) (m : ℕ → Bool) (u : ℝ → State), 0 ≤ b → schedule s →
      follows s (fun k y => ((boost (m k)).map (Rat.cast : ℚ → ℝ)) *ᵥ y) u →
      (∀ k : ℕ, (k : ℝ) ≤ b + s k) → ∀ t ≥ 0,
        energy (u t) ≤ 2 * (2 : ℝ) ^ b * Real.exp (-(2 - Real.log 2) * t) * energy (u 0)

end ComparatorChallenges.SwitchedAverageDwellTime
