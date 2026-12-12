import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Discrete trajectories, set tightening, and robust positive invariance -/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Set

section DiscreteSolutions

variable {E U W : Type*}

/-- A trajectory with prescribed initial state, control, and disturbance sequences. -/
def IsDiscreteSolution (f : E → U → W → E) (x₀ : E) (u : ℕ → U) (w : ℕ → W)
    (x : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ k, x (k + 1) = f (x k) (u k) (w k)

/-- The state obtained by iterating the controlled, disturbed dynamics. -/
def discreteFlow (f : E → U → W → E) (x₀ : E) (u : ℕ → U) (w : ℕ → W) : ℕ → E
  | 0 => x₀
  | k + 1 => f (discreteFlow f x₀ u w k) (u k) (w k)

theorem discreteFlow_isDiscreteSolution (f : E → U → W → E) (x₀ : E) (u : ℕ → U)
    (w : ℕ → W) : IsDiscreteSolution f x₀ u w (discreteFlow f x₀ u w) :=
  ⟨rfl, fun _ => rfl⟩

theorem isDiscreteSolution_eq_discreteFlow {f : E → U → W → E} {x₀ : E} {u : ℕ → U}
    {w : ℕ → W} {x : ℕ → E} (hx : IsDiscreteSolution f x₀ u w x) :
    x = discreteFlow f x₀ u w := by
  funext k
  induction k with
  | zero => exact hx.1
  | succ k ih => rw [hx.2 k, ih, discreteFlow]

end DiscreteSolutions

section SetTightening

variable {E : Type*}

/-- The set of sums of one element from each set. -/
def minkowskiAdd [Add E] (A B : Set E) : Set E :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z = a + b}

/-- The translations of `Z` contained in `X`, represented by their offsets. -/
def pontryaginDiff [Add E] (X Z : Set E) : Set E :=
  {x | ∀ z ∈ Z, x + z ∈ X}

theorem add_mem_of_mem_pontryaginDiff [Add E] {X Z : Set E} {x z : E}
    (hx : x ∈ pontryaginDiff X Z) (hz : z ∈ Z) : x + z ∈ X :=
  hx z hz

theorem pontryaginDiff_subset_of_zero_mem [AddZeroClass E] {X Z : Set E} (hZ : 0 ∈ Z) :
    pontryaginDiff X Z ⊆ X := by
  intro x hx
  simpa using hx 0 hZ

theorem minkowskiAdd_subset_iff_subset_pontryaginDiff [Add E] {A Z X : Set E} :
    minkowskiAdd A Z ⊆ X ↔ A ⊆ pontryaginDiff X Z := by
  constructor
  · intro h a ha z hz
    exact h ⟨a, ha, z, hz, rfl⟩
  · rintro h _ ⟨a, ha, z, hz, rfl⟩
    exact h ha z hz

/-- Tightening an input set by the feedback image allows every error in `Z`. -/
theorem image_add_mem_of_linear_pontryaginDiff {U : Type*} [Add U] (K : E → U)
    {Uset : Set U} {Z : Set E} {v : U} {e : E}
    (hv : v ∈ pontryaginDiff Uset (K '' Z)) (he : e ∈ Z) : v + K e ∈ Uset :=
  hv (K e) (mem_image_of_mem K he)

end SetTightening

section RobustInvariance

/-- Every admissible disturbance takes every state in `Z` back into `Z`. -/
def IsRobustPositivelyInvariant {E W : Type*} (f : E → W → E) (Wset : Set W)
    (Z : Set E) : Prop :=
  ∀ x ∈ Z, ∀ w ∈ Wset, f x w ∈ Z

theorem rpi_mem_of_sequence {E W : Type*} {f : E → W → E} {Wset : Set W} {Z : Set E}
    {x : ℕ → E} {w : ℕ → W} (hZ : IsRobustPositivelyInvariant f Wset Z) (hx : x 0 ∈ Z)
    (hstep : ∀ k, x (k + 1) = f (x k) (w k)) (hw : ∀ k, w k ∈ Wset) :
    ∀ k, x k ∈ Z := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih => exact hstep k ▸ hZ _ ih _ (hw k)

theorem closedBall_rpi_of_contraction {E : Type*} [SeminormedAddCommGroup E]
    {g : E → E} {ρ wBar : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (_hwBar : 0 ≤ wBar)
    (hg : ∀ e, ‖g e‖ ≤ ρ * ‖e‖) :
    IsRobustPositivelyInvariant (fun e w => g e + w) (Metric.closedBall 0 wBar)
      (Metric.closedBall 0 (wBar / (1 - ρ))) := by
  intro e he w hw
  rw [Metric.mem_closedBall, dist_zero_right] at he hw ⊢
  calc
    ‖g e + w‖ ≤ ‖g e‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ρ * (wBar / (1 - ρ)) + wBar :=
      add_le_add ((hg e).trans (mul_le_mul_of_nonneg_left he hρ)) hw
    _ = wBar / (1 - ρ) := by field_simp [sub_ne_zero.mpr hρ₁.ne']; ring

open Matrix

/-- Young's bound for the quadratic form of a real positive semidefinite matrix. -/
theorem quadraticForm_add_le_young {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (x w : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    (x + w) ⬝ᵥ (P *ᵥ (x + w)) ≤
      (1 + η) * (x ⬝ᵥ (P *ᵥ x)) + (1 + 1 / η) * (w ⬝ᵥ (P *ᵥ w)) := by
  have h := hP.dotProduct_mulVec_nonneg (η • x - w)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  simp only [mulVec_add, add_dotProduct, dotProduct_add]
  field_simp [hη]
  linarith only [h]

/-- A rational Young weight certifies invariance of a quadratic sublevel set. -/
theorem quadratic_ellipsoid_rpi {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {ρ r wBound η : ℝ} (hη : 0 < η)
    (hcontract : ∀ e, (A *ᵥ e) ⬝ᵥ (P *ᵥ (A *ᵥ e)) ≤ ρ ^ 2 * (e ⬝ᵥ (P *ᵥ e)))
    (hbudget : (1 + η) * (ρ ^ 2 * r) + (1 + 1 / η) * wBound ≤ r) :
    IsRobustPositivelyInvariant (fun e w => A *ᵥ e + w)
      {w | w ⬝ᵥ (P *ᵥ w) ≤ wBound} {e | e ⬝ᵥ (P *ᵥ e) ≤ r} := by
  intro e he w hw
  exact (quadraticForm_add_le_young hP (A *ᵥ e) w hη).trans <| le_trans
    (add_le_add (mul_le_mul_of_nonneg_left
      ((hcontract e).trans (mul_le_mul_of_nonneg_left he (sq_nonneg ρ))) (by positivity))
      (mul_le_mul_of_nonneg_left hw (by positivity))) hbudget

end RobustInvariance

end ControlPaperLib.Foundations
