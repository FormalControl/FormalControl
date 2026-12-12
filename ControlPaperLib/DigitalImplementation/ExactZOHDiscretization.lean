import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Foundations.GronwallAndComparison
import ControlPaperLib.DigitalImplementation.Assumptions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-! # Exact zero-order-hold discretization of real linear systems -/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open ControlPaperLib.Foundations Matrix Set
open scoped Matrix.Norms.Operator

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- State transition over a hold of duration `T`. -/
def zohMatrixA (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (T • A)

/-- Input transition for a constant control, also defined for singular generators. -/
def zohMatrixB (T : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ∫ s in (0 : ℝ)..T, zohMatrixA A s * B

@[simp] theorem zohMatrixA_zero : zohMatrixA A 0 = 1 := by
  simp [zohMatrixA]

theorem hasDerivAt_zohMatrixA_left (t : ℝ) :
    HasDerivAt (zohMatrixA A) (A * zohMatrixA A t) t :=
  hasDerivAt_exp_smul_const' A t

theorem hasDerivAt_zohMatrixA_right (t : ℝ) :
    HasDerivAt (zohMatrixA A) (zohMatrixA A t * A) t :=
  hasDerivAt_exp_smul_const A t

private theorem continuous_transition : Continuous (zohMatrixA A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_zohMatrixA_left A t).continuousAt

/-- The integral form of the input transition satisfies this identity even for singular A. -/
theorem mul_zohMatrixB (T : ℝ) :
    A * zohMatrixB A B T = (zohMatrixA A T - 1) * B := by
  let L := (mulLeftLinearMap (Fin m) ℝ A).toContinuousLinearMap
  let R := (mulRightLinearMap (Fin n) ℝ B).toContinuousLinearMap
  have hc : Continuous (fun t => zohMatrixA A t * B) :=
    (continuous_transition A).matrix_mul continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s => zohMatrixA A s * B)
      (A * (zohMatrixA A t * B)) t := by
    rw [← Matrix.mul_assoc]
    exact R.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_zohMatrixA_left A t)
  calc
    _ = ∫ t in (0 : ℝ)..T, A * (zohMatrixA A t * B) :=
      (L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 T)).symm
    _ = zohMatrixA A T * B - zohMatrixA A 0 * B :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_const.matrix_mul hc).intervalIntegrable 0 T)
    _ = _ := by rw [zohMatrixA_zero, Matrix.sub_mul]

/-- A left inverse gives the closed form for the input transition. -/
theorem zohMatrixB_of_left_inverse (C : Matrix (Fin n) (Fin n) ℝ) (hC : C * A = 1) (T : ℝ) :
    zohMatrixB A B T = C * (zohMatrixA A T - 1) * B := by
  rw [Matrix.mul_assoc, ← mul_zohMatrixB, ← Matrix.mul_assoc, hC, Matrix.one_mul]

private def matrixAction :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

private theorem mulVec_deriv {M : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {M' : Matrix (Fin n) (Fin m) ℝ} {x : ℝ → Fin m → ℝ} {x' : Fin m → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => M s *ᵥ x s) (M' *ᵥ x t + M t *ᵥ x') t :=
  (matrixAction.hasFDerivAt.comp_hasDerivAt t hM).clm_apply hx

private theorem transport_continuous (b : ℝ) {x : ℝ → Fin n → ℝ} {S : Set ℝ}
    (hc : ContinuousOn x S) : ContinuousOn (fun s => zohMatrixA A (b - s) *ᵥ x s) S := by
  have h : Continuous (fun p : ℝ × (Fin n → ℝ) => zohMatrixA A (b - p.1) *ᵥ p.2) :=
    ((continuous_transition A).comp (continuous_const.sub continuous_fst)).matrix_mulVec
      continuous_snd
  simpa only [Function.comp_def, id_eq] using h.comp_continuousOn (continuousOn_id.prodMk hc)

private theorem transport_deriv (b s : ℝ) (x : ℝ → Fin n → ℝ) (u : Fin m → ℝ)
    (hx : HasDerivAt x (A *ᵥ x s + B *ᵥ u) s) :
    HasDerivAt (fun r => zohMatrixA A (b - r) *ᵥ x r) ((zohMatrixA A (b - s) * B) *ᵥ u) s := by
  have he : HasDerivAt (fun r => zohMatrixA A (b - r)) (-(zohMatrixA A (b - s) * A)) s := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using!
      (hasDerivAt_zohMatrixA_right A (b - s)).scomp s ((hasDerivAt_id s).const_sub b)
  simpa only [neg_mulVec, mulVec_add, mulVec_mulVec, neg_add_cancel_left] using mulVec_deriv he hx

private theorem zoh_step_interior {a T : ℝ} (hT : 0 ≤ T) (u : Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (hc : ContinuousOn x (Icc a (a + T)))
    (hx : ∀ t ∈ Ioo a (a + T), HasDerivAt x (A *ᵥ x t + B *ᵥ u) t) :
    x (a + T) = zohMatrixA A T *ᵥ x a + zohMatrixB A B T *ᵥ u := by
  let b := a + T
  let F (s : ℝ) := zohMatrixA A (b - s) *ᵥ x s
  let G (t : ℝ) := (zohMatrixA A t * B) *ᵥ u
  have hcF : ContinuousOn F (Icc a b) := transport_continuous A b hc
  have hcM : Continuous (fun t => zohMatrixA A t * B) :=
    (continuous_transition A).matrix_mul continuous_const
  have hcG : Continuous G := hcM.matrix_mulVec continuous_const
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt F (G (b - s)) s :=
    transport_deriv A B b s x u (hx s hs)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show a ≤ b from le_add_of_nonneg_right hT) hcF hd
    ((hcG.comp (continuous_const.sub continuous_id)).intervalIntegrable a b)
  have hi : (∫ s in (0 : ℝ)..T, G s) = zohMatrixB A B T *ᵥ u :=
    ((Matrix.mulVecBilin (m := Fin n) ℝ ℝ).flip u).toContinuousLinearMap.intervalIntegral_comp_comm (hcM.intervalIntegrable 0 T)
  change (∫ s in a..b, G (b - s)) = F b - F a at h
  rw [intervalIntegral.integral_comp_sub_left G b, sub_self, show b - a = T by simp [b], hi] at h
  simp only [F, sub_self, zohMatrixA_zero, one_mulVec, show b - a = T by simp [b]] at h
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

/-- A constant input on one segment. The endpoint derivatives are one-sided. -/
theorem exact_zoh_step_formula {a T : ℝ} (hT : 0 ≤ T) (u : Fin m → ℝ)
    (x : ℝ → Fin n → ℝ)
    (hx : ∀ t ∈ Icc a (a + T),
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u) (Icc a (a + T)) t) :
    x (a + T) = zohMatrixA A T *ᵥ x a + zohMatrixB A B T *ᵥ u :=
  zoh_step_interior A B hT u x (fun t ht => (hx t ht).continuousWithinAt)
    (fun t ht => (hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))

/-- Agreement with the actual hold signal needs only continuity at switching instants. -/
theorem zoh_exact_sample_recurrence (s : SamplingSpec) (u : ℤ → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (k : ℤ)
    (hc : ContinuousOn x (Icc (k * s.period) ((k + 1 : ℤ) * s.period)))
    (hx : ∀ t ∈ Ioo (k * s.period) ((k + 1 : ℤ) * s.period),
      HasDerivAt x (A *ᵥ x t + B *ᵥ zohHold s u t) t) :
    x ((k + 1 : ℤ) * s.period) =
      zohMatrixA A s.period *ᵥ x (k * s.period) + zohMatrixB A B s.period *ᵥ u k := by
  have he : ((k + 1 : ℤ) : ℝ) * s.period = (k : ℝ) * s.period + s.period := by
    simp [add_mul]
  rw [he] at hc ⊢
  apply zoh_step_interior A B s.period_pos.le (u k) x hc
  intro t ht
  rw [← he] at ht
  simpa only [zohHold_const_on_Ico s u k ht.1.le ht.2] using hx t ht

/-- A piecewise solution with a possibly different constant input on each segment
satisfies the discrete recurrence at every nonnegative sample index. -/
theorem zoh_multistep_discrete_equivalence (s : SamplingSpec) (uSeq : ℕ → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ)
    (hx : ∀ k : ℕ, ∀ t ∈ Icc (k * s.period) ((k + 1 : ℕ) * s.period),
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ uSeq k)
        (Icc (k * s.period) ((k + 1 : ℕ) * s.period)) t) :
    ∀ k : ℕ, x ((k + 1 : ℕ) * s.period) =
      zohMatrixA A s.period *ᵥ x (k * s.period) + zohMatrixB A B s.period *ᵥ uSeq k := by
  intro k
  have hk := hx k
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hk ⊢
  exact exact_zoh_step_formula A B s.period_pos.le (uSeq k) x hk

private theorem flow_energy_deriv {P Q : Matrix (Fin n) (Fin n) ℝ}
    (h : SatisfiesContinuousLyapunov A P Q) {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t) t) :
    HasDerivAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (-(x t ⬝ᵥ (Q *ᵥ x t))) t := by
  have hp : HasDerivAt (fun s => P *ᵥ x s) (P *ᵥ (A *ᵥ x t)) t :=
    P.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx
  rw [← h.2, neg_mulVec, dotProduct_neg, neg_neg, add_mulVec, dotProduct_add,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm (P *ᵥ x t) (A *ᵥ x t)]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hp i)

/-- The exact sampled flow inherits the continuous Lyapunov energy bound.
Only the upper bound on P enters the decay rate. -/
theorem zoh_preserves_lyapunov_stability {P Q : Matrix (Fin n) (Fin n) ℝ}
    (h : SatisfiesContinuousLyapunov A P Q) {c₁ c₂ q₀ T : ℝ}
    (_hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀) (hT : 0 < T)
    (hP : ∀ w : Fin n → ℝ, c₁ * ∑ i, (w i)^2 ≤ w ⬝ᵥ (P *ᵥ w) ∧
      w ⬝ᵥ (P *ᵥ w) ≤ c₂ * ∑ i, (w i)^2)
    (hQ : ∀ w : Fin n → ℝ, q₀ * ∑ i, (w i)^2 ≤ w ⬝ᵥ (Q *ᵥ w))
    (v : Fin n → ℝ) :
    (zohMatrixA A T *ᵥ v) ⬝ᵥ (P *ᵥ (zohMatrixA A T *ᵥ v)) ≤
      Real.exp (-(q₀ / c₂) * T) * (v ⬝ᵥ (P *ᵥ v)) := by
  let x (t : ℝ) := zohMatrixA A t *ᵥ v
  have hx (t : ℝ) : HasDerivAt x (A *ᵥ x t) t := by
    simpa only [x, mulVec_mulVec, mulVec_zero, add_zero] using
      mulVec_deriv (hasDerivAt_zohMatrixA_left A t) (hasDerivAt_const t v)
  have hb (t : ℝ) : -(x t ⬝ᵥ (Q *ᵥ x t)) ≤ -(q₀ / c₂) * (x t ⬝ᵥ (P *ᵥ x t)) := by
    rw [neg_mul, neg_le_neg_iff]
    calc
      _ ≤ (q₀ / c₂) * (c₂ * ∑ i, (x t i)^2) :=
        mul_le_mul_of_nonneg_left (hP (x t)).2 (div_nonneg hq.le hc₂.le)
      _ = q₀ * ∑ i, (x t i)^2 := by rw [← mul_assoc, div_mul_cancel₀ _ hc₂.ne']
      _ ≤ _ := hQ (x t)
  have he := exp_decay_on_Icc (a := 0) (b := T) (k := -(q₀ / c₂))
    (V := fun t => x t ⬝ᵥ (P *ᵥ x t)) (d := fun t => -(x t ⬝ᵥ (Q *ᵥ x t)))
    (fun t _ => (flow_energy_deriv A h (hx t)).hasDerivWithinAt)
    (fun t _ => hb t) T (right_mem_Icc.mpr hT.le)
  simpa only [x, zohMatrixA_zero, one_mulVec, sub_zero] using he

/-- For a generator squaring to minus the identity, the transition returns to the
identity after a full period. Multiply the flow by the reverse rotation. -/
theorem zohMatrixA_two_pi_of_sq_neg_one (hA : A * A = -1) :
    zohMatrixA A (2 * Real.pi) = 1 := by
  let R (t : ℝ) := Real.cos t • (1 : Matrix (Fin n) (Fin n) ℝ) - Real.sin t • A
  have hR (t : ℝ) : HasDerivAt R (-(A * R t)) t := by
    have hd := ((Real.hasDerivAt_cos t).smul_const (1 : Matrix (Fin n) (Fin n) ℝ)).fun_sub
      ((Real.hasDerivAt_sin t).smul_const A)
    simpa only [R, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hA, smul_neg,
      neg_smul, neg_sub] using! hd
  let F (t : ℝ) := zohMatrixA A t * R t
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    simpa only [F, Matrix.mul_assoc, Matrix.mul_neg, add_neg_cancel] using!
      (hasDerivAt_zohMatrixA_right A t).fun_mul (hR t)
  have he := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) (2 * Real.pi) 0
  simpa [F, R, Real.cos_two_pi, Real.sin_two_pi] using he

/-- Before sampling, the two Kalman columns B and AB span the state space. -/
theorem harmonic_oscillator_controllable :
    Function.Surjective
      (controllabilityMatrix !![0, 1; -1, 0] !![0; 1] 2).mulVec := by
  intro v
  refine ⟨fun p => v (1 - p.1), ?_⟩
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      controllabilityMatrix, Matrix.mul_apply]

/-- Sampling the controllable harmonic oscillator once per period annihilates
the input matrix and hence every finite-horizon controllability Gramian. -/
theorem harmonic_oscillator_pathological_sampling :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let T := 2 * Real.pi
    zohMatrixA A T = 1 ∧ zohMatrixB A B T = 0 ∧
      ∀ N, controllabilityGramian (zohMatrixA A T) (zohMatrixB A B T) N = 0 := by
  intro A B T
  have hA : A * A = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have ha : zohMatrixA A T = 1 := zohMatrixA_two_pi_of_sq_neg_one A hA
  have hb : zohMatrixB A B T = 0 := by
    rw [zohMatrixB_of_left_inverse A B (-A) (by rw [Matrix.neg_mul, hA, neg_neg]), ha]
    simp
  exact ⟨ha, hb, fun N => by simp [hb, controllabilityGramian]⟩

end

end ControlPaperLib.DigitalImplementation
