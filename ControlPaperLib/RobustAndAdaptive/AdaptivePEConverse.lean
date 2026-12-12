import ControlPaperLib.RobustAndAdaptive.AdaptiveControl
import ControlPaperLib.Stability.LyapunovAndISS
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Basic.Sign.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Persistent excitation, scalar adaptive control and tracking energy

The gradient identifier is tested at arbitrary initial times. Its Euclidean
norm is written as the square root of a dot product. Scalar tracking is
embedded in the matched error system with two adjustable gains.
-/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open Matrix Filter Set MeasureTheory
open scoped Topology NNReal
open ControlPaperLib.Foundations ControlPaperLib.Stability

noncomputable section

variable {n m p : ℕ}

section LinearODE

open scoped Matrix.Norms.Operator

variable {A : ℝ → Matrix (Fin p) (Fin p) ℝ}

private def solvesOn (A : ℝ → Matrix (Fin p) (Fin p) ℝ) (x : ℝ → Fin p → ℝ)
    (l r : ℝ) : Prop :=
  ∀ t ∈ Ioo l r, HasDerivAt x (A t *ᵥ x t) t

private theorem matrix_lipschitz (hA : Continuous A) (l r : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc l r, LipschitzWith K (A t).mulVec := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn (s := Icc l r))
  refine ⟨C.toNNReal, fun t ht => lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_⟩
  rw [← mulVec_sub]
  exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
    ((hC t ht).trans (Real.le_coe_toNNReal C)) (norm_nonneg _))

-- A local lifespan independent of the initial vector follows by using a ball
-- whose radius scales with the size of that vector.
private theorem linear_local (hA : Continuous A) (s : ℝ) :
    ∃ l r, s ∈ Ioo l r ∧ ∀ u ∈ Ioo l r, ∀ v : Fin p → ℝ,
      ∃ x, x u = v ∧ solvesOn A x l r := by
  obtain ⟨K, hK⟩ := matrix_lipschitz hA (s - 1) (s + 1)
  let δ := (4 * ((K : ℝ) + 1))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : 4 * ((K : ℝ) + 1) * δ = 1 := mul_inv_cancel₀ (by positivity)
  have hle : δ ≤ 1 := by nlinarith [mul_nonneg K.coe_nonneg hδ.le]
  have hsub : Icc (s - δ) (s + δ) ⊆ Icc (s - 1) (s + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨s - δ, s + δ, ⟨by linarith, by linarith⟩, fun u hu v => ?_⟩
  let u₀ : Icc (s - δ) (s + δ) := ⟨u, Ioo_subset_Icc_self hu⟩
  let R := ‖v‖₊
  have hpic : IsPicardLindelof (fun t => (A t).mulVec) u₀ 0 (R + R) R
      (K * (R + R)) K := by
    refine ⟨fun t ht => (hK t (hsub ht)).lipschitzOnWith,
      fun x _ => (hA.matrix_mulVec (continuous_const (y := x))).continuousOn, ?_, ?_⟩
    · intro t ht x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simpa only [mulVec_zero, sub_zero, NNReal.coe_mul] using
        ((hK t (hsub ht)).norm_sub_le x 0).trans
          (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hx :
            ‖x - 0‖ ≤ ((R + R : ℝ≥0) : ℝ)) K.coe_nonneg)
    · change ((K * (R + R) : ℝ≥0) : ℝ) * max (s + δ - u) (u - (s - δ)) ≤
        ((R + R : ℝ≥0) : ℝ) - R
      rw [NNReal.coe_mul, NNReal.coe_add, add_sub_cancel_right]
      have hmax : max (s + δ - u) (u - (s - δ)) ≤ 2 * δ :=
        max_le (by linarith [hu.1]) (by linarith [hu.2])
      apply (mul_le_mul_of_nonneg_left hmax (by positivity :
        0 ≤ (K : ℝ) * (R + R : ℝ))).trans
      have hk : 4 * (K : ℝ) * δ ≤ 1 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hk R.coe_nonneg]
  obtain ⟨x, hx, hd⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := v) (by simp [Metric.mem_closedBall, R])
  exact ⟨x, hx, fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

private theorem linear_overlap (hA : Continuous A) {l r a b s : ℝ}
    {x y : ℝ → Fin p → ℝ} (hx : solvesOn A x l r) (hy : solvesOn A y a b)
    (hs : s ∈ Ioo l r ∩ Ioo a b) (he : x s = y s) :
    EqOn x y (Ioo l r ∩ Ioo a b) := by
  obtain ⟨K, hK⟩ := matrix_lipschitz hA (max l a) (min r b)
  rw [Ioo_inter_Ioo] at hs ⊢
  apply ODE_solution_unique_of_mem_Ioo (v := fun t => (A t).mulVec) (s := fun _ => univ)
    (fun t ht => (hK t (Ioo_subset_Icc_self ht)).lipschitzOnWith) hs _ _ he
  · intro t ht
    rw [← Ioo_inter_Ioo] at ht
    exact ⟨hx t ht.1, mem_univ _⟩
  · intro t ht
    rw [← Ioo_inter_Ioo] at ht
    exact ⟨hy t ht.2, mem_univ _⟩

-- Continue through overlapping intervals in both time directions. Uniqueness
-- makes the value at each time independent of the chosen interval.
private theorem linear_global (hA : Continuous A) (s : ℝ) (v : Fin p → ℝ) :
    ∃ x : ℝ → Fin p → ℝ, x s = v ∧ ∀ t, HasDerivAt x (A t *ᵥ x t) t := by
  let P (u w : ℝ) := ∀ z : Fin p → ℝ, ∃ l r x,
    u ∈ Ioo l r ∧ w ∈ Ioo l r ∧ x u = z ∧ solvesOn A x l r
  have hnear (u : ℝ) : ∀ᶠ w in 𝓝 u, P u w ∧ P w u := by
    obtain ⟨l, r, hu, h⟩ := linear_local hA u
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    constructor
    · intro z
      obtain ⟨x, hx, hd⟩ := h u hu z
      exact ⟨l, r, x, hu, hw, hx, hd⟩
    · intro z
      obtain ⟨x, hx, hd⟩ := h w hw z
      exact ⟨l, r, x, hw, hu, hx, hd⟩
  have htrans : IsTrans ℝ P := by
    constructor
    intro u w q huw hwq z
    obtain ⟨l, r, x, hu, hw, hx, hd⟩ := huw z
    obtain ⟨a, b, y, hw', hq, hy, hd'⟩ := hwq (x w)
    let f (t : ℝ) := if t ∈ Ioo l r then x t else y t
    have hfx : EqOn f x (Ioo l r) := fun _ ht => ite_eq_left ht
    have hfy : EqOn f y (Ioo a b) := by
      intro t ht
      by_cases ht' : t ∈ Ioo l r
      · exact (hfx ht').trans (linear_overlap hA hd hd' ⟨hw, hw'⟩ hy.symm ⟨ht', ht⟩)
      · exact ite_eq_right ht'
    refine ⟨min l a, max r b, f, ?_, ?_, (hfx hu).trans hx, ?_⟩
    · exact Ioo_subset_Ioo (min_le_left ..) (le_max_left ..) hu
    · exact Ioo_subset_Ioo (min_le_right ..) (le_max_right ..) hq
    · rw [solvesOn, ← Ioo_union_Ioo' (hw'.1.trans hw.2) (hw.1.trans hw'.2)]
      rintro t (ht | ht)
      · rw [hfx ht]
        exact (hd t ht).congr_of_eventuallyEq (hfx.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
      · rw [hfy ht]
        exact (hd' t ht).congr_of_eventuallyEq (hfy.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
  choose l r x hs ht hx hd using fun t => PreconnectedSpace.induction₂' P hnear htrans s t v
  refine ⟨fun t => x t t, hx s, fun t => ?_⟩
  apply (hd t t (ht t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (ht t)] with u hu
  exact linear_overlap hA (hd u) (hd t) ⟨hs u, hs t⟩ ((hx u).trans (hx t).symm) ⟨ht u, hu⟩

end LinearODE

private theorem dot_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (x i)

section Excitation

variable {Φ : ℝ → Matrix (Fin m) (Fin p) ℝ} {γ : ℝ}

private theorem continuous_extension (hΦ : ContinuousOn Φ (Ici 0)) :
    Continuous (fun t : ℝ => Φ (max 0 t)) :=
  hΦ.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)

/-- A continuous regressor has an identifier through every prescribed
time and parameter vector, including initial times later than zero. -/
theorem exists_gradient_identifier (hΦ : ContinuousOn Φ (Ici 0)) (γ s : ℝ)
    (v : Fin p → ℝ) : ∃ θ, θ s = v ∧ IsGradientIdentifier Φ γ θ := by
  let Ψ (t : ℝ) := Φ (max 0 t)
  have hc : Continuous Ψ := continuous_extension hΦ
  have hA : Continuous (fun t => -(γ • ((Ψ t)ᵀ * Ψ t))) :=
    ((continuous_const (y := γ)).smul (hc.matrix_transpose.matrix_mul hc)).neg
  obtain ⟨θ, hv, hd⟩ := linear_global hA s v
  refine ⟨θ, hv, fun t ht => ?_⟩
  simpa only [Ψ, max_eq_right ht, neg_mulVec, smul_mulVec, mulVec_mulVec] using
    (hd t).hasDerivWithinAt (s := Ici 0)

/-- Every solution given only from time `s` onward extends to the half-line
used by `IsGradientIdentifier`. Thus the uniform bound below applies to
trajectories with no prescribed history before the initial time. -/
theorem gradient_identifier_extension (hΦ : ContinuousOn Φ (Ici 0)) {s : ℝ} (hs : 0 ≤ s)
    {θ : ℝ → Fin p → ℝ}
    (hθ : ∀ t ≥ s, HasDerivWithinAt θ (-(γ • ((Φ t)ᵀ *ᵥ (Φ t *ᵥ θ t)))) (Ici s) t) :
    ∃ ψ, IsGradientIdentifier Φ γ ψ ∧ EqOn ψ θ (Ici s) := by
  obtain ⟨y, hy, hd⟩ := exists_gradient_identifier hΦ γ s (θ s)
  let ψ (t : ℝ) := if t < s then y t else θ t
  have hright : EqOn ψ θ (Ici s) := fun _ ht => ite_eq_right (not_lt.mpr ht)
  have hleft : EqOn ψ y (Icc 0 s) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · exact (hright self_mem_Ici).trans hy.symm
    · exact ite_eq_left h
  let F (t : ℝ) := -(γ • ((Φ t)ᵀ *ᵥ (Φ t *ᵥ ψ t)))
  have hl (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt ψ (F t) (Icc 0 s) t := by
    dsimp only [F]
    rw [hleft ht]
    exact ((hd t ht.1).mono Icc_subset_Ici_self).congr_of_mem (fun _ hu => hleft hu) ht
  have hr (t : ℝ) (ht : t ∈ Ici s) : HasDerivWithinAt ψ (F t) (Ici s) t := by
    dsimp only [F]
    rw [hright ht]
    exact (hθ t ht).congr_of_mem (fun _ hu => hright hu) ht
  refine ⟨ψ, fun t ht => ?_, hright⟩
  rcases lt_trichotomy t s with h | rfl | h
  · exact (hl t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio s, Iio_mem_nhds h, fun _ hu => ⟨hu.2, le_of_lt hu.1⟩⟩)
  · exact ((hl t ⟨ht, le_rfl⟩).union (hr t self_mem_Ici)).mono Ici_subset_Icc_union_Ici
  · exact ((hr t h.le).hasDerivAt (Ici_mem_nhds h)).hasDerivWithinAt

/-- Uniform exponential stability in the Euclidean norm, with the same
constants for all initial times, initial values and solutions. -/
def GradientIdentifierUES (Φ : ℝ → Matrix (Fin m) (Fin p) ℝ) (γ : ℝ) : Prop :=
  ∃ M ≥ (1 : ℝ), ∃ rate > (0 : ℝ), ∀ s ≥ 0, ∀ (v : Fin p → ℝ) θ,
    IsGradientIdentifier Φ γ θ → θ s = v → ∀ t ≥ s,
      √(θ t ⬝ᵥ θ t) ≤ M * Real.exp (-rate * (t - s)) * √(v ⬝ᵥ v)

private theorem sq_displacement_deriv {x : ℝ → Fin p → ℝ} {dx : Fin p → ℝ} {s : ℝ}
    (hx : HasDerivWithinAt x dx (Ici 0) s) (v : Fin p → ℝ) :
    HasDerivWithinAt (fun t => (x t - v) ⬝ᵥ (x t - v))
      (2 * ((x s - v) ⬝ᵥ dx)) (Ici 0) s := by
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro i _
  have hi := (hasDerivWithinAt_pi.mp hx i).sub_const (v i)
  convert hi.mul hi using 1
  ring

-- The negative quadratic term absorbs the mixed term. This avoids a
-- Grönwall factor and does not require an upper bound on the regressor.
private theorem gradient_displacement {θ : ℝ → Fin p → ℝ} (hγ : 0 < γ)
    (hΦ : ContinuousOn Φ (Ici 0)) (hx : IsGradientIdentifier Φ γ θ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (v : Fin p → ℝ) (hv : θ s = v) :
    (θ t - v) ⬝ᵥ (θ t - v) ≤ γ * ∫ r in s..t, (Φ r *ᵥ v) ⬝ᵥ (Φ r *ᵥ v) := by
  let d (r : ℝ) := 2 * ((θ r - v) ⬝ᵥ (-(γ • ((Φ r)ᵀ *ᵥ (Φ r *ᵥ θ r)))))
  have hd (r : ℝ) (hr : 0 ≤ r) := sq_displacement_deriv (hx r hr) v
  have hc : Continuous (fun r : ℝ => Φ (max 0 r) *ᵥ v) :=
    (continuous_extension hΦ).matrix_mulVec continuous_const
  have hi : ContinuousOn (fun r => γ * ((Φ r *ᵥ v) ⬝ᵥ (Φ r *ᵥ v))) (Icc s t) := by
    apply ((continuous_const (y := γ)).mul (hc.dotProduct hc)).continuousOn.congr
    intro r hr
    simp only [Pi.mul_apply, max_eq_right (hs.trans hr.1)]
  rw [← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun r => (θ r - v) ⬝ᵥ (θ r - v)) (g' := d) ht
    (fun r hr => (hd r (hs.trans hr.1)).continuousWithinAt.mono (fun _ h => hs.trans h.1))
    (fun r hr => (hd r (hs.trans hr.1.le)).mono (fun _ h => (hs.trans hr.1.le).trans
      (le_of_lt h))) hi.integrableOn_Icc
  simp only [hv, sub_self, zero_dotProduct, sub_zero] at h
  apply h
  intro r _
  dsimp only [d]
  rw [dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec,
    mulVec_sub]
  have hn := dot_nonneg (Φ r *ᵥ θ r - Φ r *ᵥ v)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (Φ r *ᵥ v) (Φ r *ᵥ θ r)] at hn ⊢
  linarith only [mul_nonneg hγ.le hn, mul_nonneg hγ.le (dot_nonneg (Φ r *ᵥ θ r))]

/-- The converse excitation theorem for a matrix regressor. A window
contracting by one half gives the PE lower bound `1 / (4 * γ)`. -/
theorem persistentlyExciting_of_gradient_identifier_ues
    (hγ : 0 < γ) (hΦ : ContinuousOn Φ (Ici 0)) (hues : GradientIdentifierUES Φ γ) :
    PersistentlyExciting Φ := by
  obtain ⟨M, _, rate, hr, hdec⟩ := hues
  have hlim : Tendsto (fun T : ℝ => M * Real.exp (-rate * T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hr))).const_mul M
  obtain ⟨T, hT, hhalf⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨T, hT, 1 / (4 * γ), by positivity, fun s hs v => ?_⟩
  obtain ⟨θ, hv, hx⟩ := exists_gradient_identifier hΦ γ s v
  have hst := le_add_of_nonneg_right (a := s) hT.le
  have h := hdec s hs v θ hx hv (s + T) hst
  rw [add_sub_cancel_left] at h
  have hsqr := (Real.sqrt_le_iff.mp (h.trans
    (mul_le_mul_of_nonneg_right hhalf.le (Real.sqrt_nonneg _)))).2
  rw [mul_pow, Real.sq_sqrt (dot_nonneg v)] at hsqr
  have hd := gradient_displacement hγ hΦ hx hs hst v hv
  have hn := dot_nonneg (θ (s + T) - v + θ (s + T))
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm v (θ (s + T))] at hn hd
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 4 * γ)]
  linarith only [hsqr, hd, hn]

private theorem window_to_exp (T : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (z : ℝ) :
    ρ ^ ⌊z / T⌋₊ ≤ (Real.exp (-Real.log ρ / 2) *
      Real.exp (-(-Real.log ρ / (2 * T)) * z)) ^ 2 := by
  have hf := mul_le_mul_of_nonpos_right (Nat.lt_floor_add_one (z / T)).le
    (Real.log_neg hρ.1 hρ.2).le
  rw [← Real.exp_add, sq, ← Real.exp_add]
  calc
    _ = Real.exp ((⌊z / T⌋₊ : ℝ) * Real.log ρ) := by
      rw [Real.exp_nat_mul, Real.exp_log hρ.1]
    _ ≤ Real.exp (z / T * Real.log ρ - Real.log ρ) :=
      Real.exp_le_exp.mpr (by linarith only [hf])
    _ = _ := by congr 1; ring

/-- For bounded continuous matrix regressors, PE is equivalent to
uniform exponential stability of the gradient identifier. -/
theorem gradient_identifier_ues_iff_persistentlyExciting
    (hγ : 0 < γ) (hb : BoundedRegressor Φ) (hΦ : ContinuousOn Φ (Ici 0)) :
    GradientIdentifierUES Φ γ ↔ PersistentlyExciting Φ := by
  refine ⟨persistentlyExciting_of_gradient_identifier_ues hγ hΦ, fun hpe => ?_⟩
  obtain ⟨T, hT, ρ, hρ, h⟩ := gradient_identifier_exponential_decay_under_pe hγ hb hpe
  have hr := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  refine ⟨Real.exp (-Real.log ρ / 2), Real.one_le_exp_iff.mpr (by positivity),
    -Real.log ρ / (2 * T), by positivity, fun s hs v θ hx hv t ht => ?_⟩
  have hk := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hT.le))
  have hd := (h θ hx).1 s hs ⌊(t - s) / T⌋₊ t (by linarith only [hk])
  rw [hv] at hd
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (dot_nonneg v)]
  exact hd.trans (mul_le_mul_of_nonneg_right (window_to_exp T hρ (t - s)) (dot_nonneg v))

end Excitation

section TrackingEnergy

variable {A P Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {Φ : ℝ → Matrix (Fin m) (Fin p) ℝ} {γ q : ℝ}
  {e : ℝ → Fin n → ℝ} {θ : ℝ → Fin p → ℝ}

private theorem dissipation_continuous (Q : Matrix (Fin n) (Fin n) ℝ)
    (he : ContinuousOn e (Ici 0)) :
    ContinuousOn (fun t => e t ⬝ᵥ (Q *ᵥ e t)) (Ici 0) := by
  have hc : Continuous (fun v : Fin n → ℝ => v ⬝ᵥ (Q *ᵥ v)) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact hc.comp_continuousOn he

/-- Exact energy balance on every finite forward interval, with no
boundedness or continuity assumption on the regressor. -/
theorem mrac_tracking_energy_identity (h : SatisfiesContinuousLyapunov A P Q)
    (hγ : 0 < γ) (hs : IsMRACSolution A P B Φ γ e θ) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, e t ⬝ᵥ (Q *ᵥ e t)) =
      mracEnergy P γ (e 0) (θ 0) - mracEnergy P γ (e T) (θ T) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :=
    mracEnergy_hasDerivWithinAt h hγ (hs t ht).1 (hs t ht).2
  have hc := dissipation_continuous Q (e := e) (fun t ht => (hs t ht).1.continuousWithinAt)
  have hi := (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT (μ := volume)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (f := fun t => mracEnergy P γ (e t) (θ t))
    (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)) hi.neg
  rw [intervalIntegral.integral_neg] at heq
  linarith only [heq]

/-- Nonnegative storage gives a uniform bound for the integrated tracking loss. -/
theorem mrac_tracking_energy_bound (h : SatisfiesContinuousLyapunov A P Q)
    (hγ : 0 < γ) (hs : IsMRACSolution A P B Φ γ e θ)
    (hP : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, e t ⬝ᵥ (Q *ᵥ e t)) ≤ mracEnergy P γ (e 0) (θ 0) := by
  rw [mrac_tracking_energy_identity h hγ hs T hT]
  exact sub_le_self _ (add_nonneg (hP _) (mul_nonneg (one_div_pos.mpr hγ).le (dot_nonneg _)))

/-- Coercivity of the tracking loss upgrades the uniform finite-horizon
bound to square integrability on the entire half-line. -/
theorem mrac_tracking_memLp_two (h : SatisfiesContinuousLyapunov A P Q)
    (hγ : 0 < γ) (hs : IsMRACSolution A P B Φ γ e θ)
    (hP : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) (hq : 0 < q)
    (hQ : ∀ v, q * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v)) :
    MemLp e 2 (volume.restrict (Ici 0)) := by
  have hc : ContinuousOn e (Ici 0) := fun t ht => (hs t ht).1.continuousWithinAt
  apply memLp_pi_iff.mpr
  intro i
  have hi : ContinuousOn (fun t => e t i) (Ici 0) :=
    (continuous_apply i).comp_continuousOn hc
  have hi₂ : ContinuousOn (fun t => (e t i)^2) (Ici 0) := hi.pow 2
  apply (memLp_two_iff_integrable_sq (hi.aestronglyMeasurable measurableSet_Ici)).mpr
  apply (integrableOn_Ici_iff_integrableOn_Ioi ..).mpr
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (mracEnergy P γ (e 0) (θ 0) / q) 0 (b := id)
    (fun T => (hi₂.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [id_eq, Real.norm_eq_abs, abs_sq]
  rw [le_div_iff₀' hq, ← intervalIntegral.integral_const_mul]
  refine le_trans (intervalIntegral.integral_mono_on hT
    ((hi₂.const_mul q).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hT)
    ((dissipation_continuous Q hc).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hT) ?_)
    (mrac_tracking_energy_bound h hγ hs hP T hT)
  intro t _
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => (e t j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hq.le).trans
    (hQ (e t))

end TrackingEnergy

section ScalarMRAC

variable {a b am bm γ : ℝ} {x xm r θx θr : ℝ → ℝ}

/-- Ideal state feedback gain for the scalar plant. -/
def scalarIdealStateGain (a b am : ℝ) : ℝ := (-am - a) / b

/-- Ideal feedforward gain for the scalar plant. -/
def scalarIdealReferenceGain (b bm : ℝ) : ℝ := bm / b

/-- The ideal gains reproduce both coefficients of the reference model. -/
theorem scalar_mrac_matching (a am bm : ℝ) (hb : b ≠ 0) :
    a + b * scalarIdealStateGain a b am = -am ∧
    b * scalarIdealReferenceGain b bm = bm := by
  simp only [scalarIdealStateGain, scalarIdealReferenceGain, mul_div_cancel₀ _ hb]
  exact ⟨by ring, trivial⟩

/-- Plant with feedback input `θx * x + θr * r`, reference model and two
adaptation laws. Only the sign of the input coefficient enters the laws. -/
def IsScalarMRACSolution (a b am bm γ : ℝ) (x xm r θx θr : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivWithinAt x (a * x t + b * (θx t * x t + θr t * r t)) (Ici 0) t ∧
    HasDerivWithinAt xm (-am * xm t + bm * r t) (Ici 0) t ∧
    HasDerivWithinAt θx (-(SignType.sign b : ℝ) * γ * (x t - xm t) * x t) (Ici 0) t ∧
    HasDerivWithinAt θr (-(SignType.sign b : ℝ) * γ * (x t - xm t) * r t) (Ici 0) t

/-- Regressor formed from the actual plant state and the command. -/
def scalarMRACRegressor (x r : ℝ → ℝ) (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![x t, r t]

/-- The two parameter estimates relative to their matching values. -/
def scalarMRACParameterError (a b am bm : ℝ) (θx θr : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![θx t - scalarIdealStateGain a b am, θr t - scalarIdealReferenceGain b bm]

/-- Scalar Lyapunov function in the original controller coordinates. -/
def scalarMRACEnergy (a b am bm γ : ℝ) (x xm θx θr : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t - xm t)^2 / 2 + |b| / (2 * γ) *
    ((θx t - scalarIdealStateGain a b am)^2 + (θr t - scalarIdealReferenceGain b bm)^2)

/-- Matching converts the plant and model equations to the tracking error equation. -/
theorem scalar_mrac_error_equation (hb : b ≠ 0)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s - xm s)
      (-am * (x t - xm t) + b * ((θx t - scalarIdealStateGain a b am) * x t +
        (θr t - scalarIdealReferenceGain b bm) * r t)) (Ici 0) t := by
  obtain ⟨hx, hm, _⟩ := hs t ht
  obtain ⟨h₁, h₂⟩ := scalar_mrac_matching a am bm hb
  convert hx.fun_sub hm using 1
  linarith only [congrArg (· * x t) h₁, congrArg (· * r t) h₂]

private theorem scalar_adaptation_gain (hb : b ≠ 0) (γ e z : ℝ) :
    -(2 * γ / |b| * (z * (b * (1 / 2 * e)))) = -(SignType.sign b : ℝ) * γ * e * z := by
  have h := abs_ne_zero.mpr hb
  field_simp
  linarith only [congrArg (· * (γ * e * z)) (abs_mul_sign b)]

/-- The original closed loop gives a matched MRAC solution. With storage
weight `P = 1/2`, the matched adaptation gain is `2γ / |b|`. -/
theorem scalar_mrac_matched (hb : b ≠ 0)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr) :
    IsMRACSolution !![-am] !![1 / 2] !![b] (scalarMRACRegressor x r) (2 * γ / |b|)
      (fun t => ![x t - xm t]) (scalarMRACParameterError a b am bm θx θr) := by
  intro t ht
  constructor
  · apply hasDerivWithinAt_pi.mpr
    intro i
    simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      scalarMRACRegressor, scalarMRACParameterError, of_apply, cons_val_fin_one, cons_val_zero,
      cons_val_one]
    convert scalar_mrac_error_equation hb hs t ht using 1
    ring
  · rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_one,
      transpose_apply, scalarMRACRegressor, scalarMRACParameterError, of_apply, cons_val_fin_one,
      cons_val_zero, cons_val_one, scalar_adaptation_gain hb]
    exact ⟨(hs t ht).2.2.1.sub_const _, (hs t ht).2.2.2.sub_const _⟩

private theorem scalar_lyapunov (am : ℝ) :
    SatisfiesContinuousLyapunov !![-am] !![1 / 2] !![am] := by
  constructor
  · ext i j
    simp [Matrix.transpose_apply]
  · ext i j
    simp [Matrix.mul_apply]
    ring

private theorem scalar_form (c : ℝ) (v : Fin 1 → ℝ) :
    v ⬝ᵥ (!![c] *ᵥ v) = c * (v 0)^2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_one, of_apply, cons_val_zero]
  ring

private theorem scalar_lower (am : ℝ) (v : Fin 1 → ℝ) :
    am * ∑ i, (v i)^2 ≤ v ⬝ᵥ (!![am] *ᵥ v) := by
  rw [scalar_form, Fin.sum_univ_one]

private theorem scalar_storage_bounds (v : Fin 1 → ℝ) :
    1 / 2 * ∑ i, (v i)^2 ≤ v ⬝ᵥ (!![1 / 2] *ᵥ v) ∧
    v ⬝ᵥ (!![1 / 2] *ᵥ v) ≤ 1 / 2 * ∑ i, (v i)^2 := by
  simp only [scalar_form, Fin.sum_univ_one, le_refl, and_self]

private theorem scalar_storage_nonneg (v : Fin 1 → ℝ) : 0 ≤ v ⬝ᵥ (!![1 / 2] *ᵥ v) := by
  rw [scalar_form]
  positivity

private theorem scalar_energy_eq (a b am bm γ : ℝ) (x xm θx θr : ℝ → ℝ) (t : ℝ) :
    mracEnergy !![1 / 2] (2 * γ / |b|) ![x t - xm t]
      (scalarMRACParameterError a b am bm θx θr t) = scalarMRACEnergy a b am bm γ x xm θx θr t := by
  rw [mracEnergy, scalar_form, one_div (2 * γ / |b|), inv_div]
  simp only [scalarMRACEnergy, scalarMRACParameterError, dotProduct, Fin.sum_univ_two,
    cons_val_zero, cons_val_one]
  ring

/-- The scalar Lyapunov derivative loses exactly `am * e²`. -/
theorem scalar_mrac_energy_hasDerivWithinAt (hb : b ≠ 0) (hγ : 0 < γ)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (scalarMRACEnergy a b am bm γ x xm θx θr)
      (-(am * (x t - xm t)^2)) (Ici 0) t := by
  have hm := scalar_mrac_matched hb hs t ht
  simpa only [scalar_energy_eq, scalar_form, cons_val_zero] using
    mracEnergy_hasDerivWithinAt (scalar_lyapunov am)
      (show 0 < 2 * γ / |b| by positivity) hm.1 hm.2

/-- Every finite horizon spends at most the initial storage on tracking. -/
theorem scalar_mrac_tracking_energy_bound (hb : b ≠ 0) (hγ : 0 < γ)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, am * (x t - xm t)^2) ≤ scalarMRACEnergy a b am bm γ x xm θx θr 0 := by
  simpa only [scalar_energy_eq, scalar_form, cons_val_zero] using
    mrac_tracking_energy_bound (scalar_lyapunov am) (by positivity)
      (scalar_mrac_matched hb hs) scalar_storage_nonneg T hT

/-- For a stable reference model the scalar tracking error belongs to
`L²([0, ∞))`, even before imposing a uniform command bound. -/
theorem scalar_mrac_tracking_memLp_two (hb : b ≠ 0) (ham : 0 < am) (hγ : 0 < γ)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr) :
    MemLp (fun t => x t - xm t) 2 (volume.restrict (Ici 0)) := by
  have hm := mrac_tracking_memLp_two (scalar_lyapunov am) (by positivity)
    (scalar_mrac_matched hb hs) scalar_storage_nonneg ham (scalar_lower am)
  exact memLp_pi_iff.mp hm 0

private theorem scalar_forced_upper {y f : ℝ → ℝ} {C : ℝ} (ham : 0 < am) (hC : 0 ≤ C)
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (-am * y t + f t) (Ici 0) t)
    (hf : ∀ t ≥ 0, f t ≤ C) (t : ℝ) (ht : 0 ≤ t) :
    y t ≤ |y 0| + C / am := by
  have h := exp_decay_with_bias_le_on_Ici (V := y) (d := fun s => -am * y s + f s)
    ham hC hy (fun s hs => add_le_add le_rfl (hf s hs)) t ht
  have he : Real.exp (-am * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ham.le) ht)
  exact h.trans (add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self _)
    (Real.exp_pos _).le).trans (mul_le_of_le_one_left (abs_nonneg _) he)) le_rfl)

/-- Stability of the reference model and the command bound alone control
the model state, independently of the plant and controller. -/
theorem scalar_reference_model_bound {R : ℝ} (ham : 0 < am)
    (hm : ∀ t ≥ 0, HasDerivWithinAt xm (-am * xm t + bm * r t) (Ici 0) t)
    (hr : ∀ t ≥ 0, |r t| ≤ R) (t : ℝ) (ht : 0 ≤ t) :
    |xm t| ≤ |xm 0| + |bm| * R / am := by
  have hC := mul_nonneg (abs_nonneg bm) ((abs_nonneg _).trans (hr 0 le_rfl))
  have hb (s : ℝ) (hs : 0 ≤ s) : |bm * r s| ≤ |bm| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hr s hs) (abs_nonneg _)
  apply abs_le.mpr
  constructor
  · have hn (s : ℝ) (hs : 0 ≤ s) :
        HasDerivWithinAt (fun u => -xm u) (-am * -xm s + -(bm * r s)) (Ici 0) s := by
      convert (hm s hs).fun_neg using 1
      ring
    have h := scalar_forced_upper (y := fun s => -xm s) (f := fun s => -(bm * r s))
      ham hC hn (fun s hs => (neg_le_abs _).trans (hb s hs)) t ht
    rw [abs_neg] at h
    exact neg_le.mp h
  · exact scalar_forced_upper (f := fun s => bm * r s) ham hC hm
      (fun s hs => (le_abs_self _).trans (hb s hs)) t ht

/-- Tracking and parameter errors are bounded by the initial Lyapunov
function, without any a priori bound on the plant state or regressor. -/
theorem scalar_mrac_errors_bounded (hb : b ≠ 0) (ham : 0 < am) (hγ : 0 < γ)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr) :
    let V₀ := scalarMRACEnergy a b am bm γ x xm θx θr 0
    ∀ t ≥ 0, |x t - xm t| ≤ √(2 * V₀) ∧
      |θx t - scalarIdealStateGain a b am| ≤ √(2 * γ / |b| * V₀) ∧
      |θr t - scalarIdealReferenceGain b bm| ≤ √(2 * γ / |b| * V₀) := by
  intro V₀ t ht
  have hg : 0 < 2 * γ / |b| := by positivity
  have h := mrac_errors_bounded (scalar_lyapunov am) hg (scalar_mrac_matched hb hs)
    ham (scalar_lower am) scalar_storage_bounds t ht
  rw [scalar_energy_eq, Fin.sum_univ_one, Fin.sum_univ_two] at h
  let dx := θx t - scalarIdealStateGain a b am
  let dr := θr t - scalarIdealReferenceGain b bm
  change 1 / 2 * (x t - xm t)^2 + 1 / (2 * γ / |b|) * (dx^2 + dr^2) ≤ V₀ at h
  have he : (x t - xm t)^2 ≤ 2 * V₀ := by
    linarith only [h, mul_nonneg (one_div_pos.mpr hg).le (add_nonneg (sq_nonneg dx) (sq_nonneg dr))]
  have hp : dx^2 + dr^2 ≤ 2 * γ / |b| * V₀ := by
    rw [← div_le_iff₀' hg, div_eq_inv_mul, ← one_div]
    exact (le_add_of_nonneg_left (by positivity)).trans h
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs (θx t - _),
    ← Real.sqrt_sq_eq_abs (θr t - _)]
  exact ⟨Real.sqrt_le_sqrt he, Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg dr)).trans hp),
    Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg dx)).trans hp)⟩

private theorem abs_le_of_error {u v E D : ℝ} (he : |u - v| ≤ E) (hv : |v| ≤ D) :
    |u| ≤ E + D := by
  simpa only [sub_add_cancel] using (abs_add_le (u - v) v).trans (add_le_add he hv)

/-- A bounded command suffices for bounded plant, model, estimates and
regressor, and for asymptotic tracking by Barbalat's lemma. Continuity
of the command is unnecessary once the differential equations hold. -/
theorem scalar_mrac_tracking (hb : b ≠ 0) (ham : 0 < am) (hγ : 0 < γ)
    (hs : IsScalarMRACSolution a b am bm γ x xm r θx θr)
    (hr : ∃ R, ∀ t ≥ 0, |r t| ≤ R) :
    (∃ E D U : ℝ, ∀ t ≥ 0, |x t - xm t| ≤ E ∧
      |θx t - scalarIdealStateGain a b am| ≤ D ∧
      |θr t - scalarIdealReferenceGain b bm| ≤ D ∧
      |θx t| ≤ D + |scalarIdealStateGain a b am| ∧
      |θr t| ≤ D + |scalarIdealReferenceGain b bm| ∧
      |xm t| ≤ U ∧ |x t| ≤ E + U) ∧
    BoundedRegressor (scalarMRACRegressor x r) ∧
    Tendsto (fun t => x t - xm t) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hr
  let V₀ := scalarMRACEnergy a b am bm γ x xm θx θr 0
  let E := √(2 * V₀)
  let D := √(2 * γ / |b| * V₀)
  let U := |xm 0| + |bm| * R / am
  have herr := scalar_mrac_errors_bounded hb ham hγ hs
  have hm (t : ℝ) (ht : 0 ≤ t) : |xm t| ≤ U :=
    scalar_reference_model_bound ham (fun s h => (hs s h).2.1) hR t ht
  have hx (t : ℝ) (ht : 0 ≤ t) : |x t| ≤ E + U :=
    abs_le_of_error (herr t ht).1 (hm t ht)
  have hΦ : BoundedRegressor (scalarMRACRegressor x r) := by
    refine ⟨(E + U)^2 + R^2, fun t ht => ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    change (x t)^2 + (r t)^2 ≤ _
    simpa only [sq_abs] using add_le_add
      (pow_le_pow_left₀ (abs_nonneg _) (hx t ht) 2) (pow_le_pow_left₀ (abs_nonneg _) (hR t ht) 2)
  refine ⟨⟨E, D, U, fun t ht => ?_⟩, hΦ, ?_⟩
  · obtain ⟨he, hdx, hdr⟩ := herr t ht
    exact ⟨he, hdx, hdr, abs_le_of_error hdx le_rfl, abs_le_of_error hdr le_rfl,
      hm t ht, hx t ht⟩
  · have hlim := (mrac_tracking_error_tendsto_zero (scalar_lyapunov am) (by positivity)
      (scalar_mrac_matched hb hs) ham (scalar_lower am) (by norm_num)
      scalar_storage_bounds hΦ).2
    exact tendsto_pi_nhds.mp hlim 0

end ScalarMRAC

end

end ControlPaperLib.RobustAndAdaptive
