import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.DigitalImplementation.Assumptions
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Sliding-mode reaching, equivalent dynamics, and saturation -/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open ControlPaperLib.Foundations ControlPaperLib.DigitalImplementation Matrix Set

noncomputable section

section Reaching

variable {s ds : ℝ → ℝ} {a t η φ : ℝ}

/-- On an excursion outside the layer, the mean value theorem bounds the drop in
`|s|`. Neither endpoint needs a derivative. -/
private theorem excursion_bound (hφ : 0 ≤ φ) (hat : a < t)
    (hc : ContinuousOn s (Icc a t))
    (hout : ∀ u ∈ Ioo a t, φ < |s u|)
    (hder : ∀ u ∈ Ioo a t, HasDerivAt s (ds u) u)
    (hreach : ∀ u ∈ Ioo a t, s u * ds u ≤ -η * |s u|) :
    |s t| - |s a| ≤ -η * (t - a) := by
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope (fun u => |s u|)
    (fun u => (SignType.sign (s u) : ℝ) * ds u) hat hc.abs
    (fun u hu => (hasDerivAt_abs (abs_pos.mp (hφ.trans_lt (hout u hu)))).comp u (hder u hu))
  apply (div_le_iff₀ (sub_pos.mpr hat)).mp
  rw [← heq]
  apply (mul_le_mul_iff_right₀ (hφ.trans_lt (hout u hu))).mp
  rw [← mul_assoc, abs_mul_sign, mul_comm |s u|]
  exact hreach u hu

/-- If the endpoint is outside, start the comparison at the last visit to the
closed layer, or at the initial time when there was no visit. -/
private theorem layer_bound (hφ : 0 ≤ φ) (hη : 0 ≤ η) (hat : a ≤ t)
    (hc : ContinuousOn s (Ici a))
    (hd : ∀ u > a, φ < |s u| → HasDerivAt s (ds u) u)
    (hr : ∀ u > a, φ < |s u| → s u * ds u ≤ -η * |s u|)
    (ht : |s a| - φ ≤ (t - a) * η) : |s t| ≤ φ := by
  by_contra! hout
  let visits := {u ∈ Icc a t | |s u| ≤ φ}
  have hstart : ∃ b ∈ Icc a t, |s b| - φ ≤ (t - b) * η ∧
      ∀ u ∈ Ioo b t, φ < |s u| := by
    by_cases hv : visits.Nonempty
    · have hcompact : IsCompact visits := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.isClosed_le (hc.abs.mono Icc_subset_Ici_self) continuousOn_const)
        (fun _ h => h.1)
      obtain ⟨b, hb, hmax⟩ := hcompact.exists_isGreatest hv
      refine ⟨b, hb.1, (sub_nonpos.mpr hb.2).trans
        (mul_nonneg (sub_nonneg.mpr hb.1.2) hη), fun u hu => ?_⟩
      exact lt_of_not_ge fun h => hu.1.not_ge (hmax ⟨⟨hb.1.1.trans hu.1.le, hu.2.le⟩, h⟩)
    · exact ⟨a, left_mem_Icc.mpr hat, ht,
        fun u hu => lt_of_not_ge fun h => hv ⟨u, Ioo_subset_Icc_self hu, h⟩⟩
  obtain ⟨b, hb, hbt, haway⟩ := hstart
  rcases hb.2.eq_or_lt with he | hlt
  · rw [he, sub_self, zero_mul] at hbt
    exact hout.not_ge (sub_nonpos.mp hbt)
  have hdrop := excursion_bound hφ hlt (hc.mono fun _ h => hb.1.trans h.1) haway
    (fun u hu => hd u (hb.1.trans_lt hu.1) (haway u hu))
    (fun u hu => hr u (hb.1.trans_lt hu.1) (haway u hu))
  linarith only [hdrop, hbt, hout]

/-- Utkin's reaching condition guarantees contact by `|s 0| / η`, even when the
derivative is undefined at contact. -/
theorem sliding_reaching_finite_time (hη : 0 < η) (hc : ContinuousOn s (Ici 0))
    (hd : ∀ t ≥ 0, s t ≠ 0 → HasDerivWithinAt s (ds t) (Ici 0) t)
    (hr : ∀ t ≥ 0, s t ≠ 0 → s t * ds t ≤ -η * |s t|) :
    ∃ T ∈ Icc 0 (|s 0| / η), s T = 0 := by
  have ht := div_nonneg (abs_nonneg (s 0)) hη.le
  refine ⟨_, right_mem_Icc.mpr ht, abs_nonpos_iff.mp ?_⟩
  exact layer_bound le_rfl hη.le ht hc
    (fun u hu h => (hd u hu.le (abs_pos.mp h)).hasDerivAt (Ici_mem_nhds hu))
    (fun u hu h => hr u hu.le (abs_pos.mp h)) (by rw [sub_zero, sub_zero, div_mul_cancel₀ _ hη.ne'])

/-- Nonpositive radial velocity off the manifold suffices to prevent departure. -/
theorem sliding_manifold_invariant {T : ℝ} (hT : s T = 0) (hc : ContinuousOn s (Ici T))
    (hd : ∀ t ≥ T, s t ≠ 0 → HasDerivWithinAt s (ds t) (Ici T) t)
    (hr : ∀ t ≥ T, s t ≠ 0 → s t * ds t ≤ 0) :
    ∀ t ≥ T, s t = 0 := by
  intro t ht
  apply abs_nonpos_iff.mp
  exact layer_bound le_rfl le_rfl ht hc
    (fun u hu h => (hd u hu.le (abs_pos.mp h)).hasDerivAt (Ici_mem_nhds hu))
    (fun u hu h => by simpa using hr u hu.le (abs_pos.mp h)) (by simp [hT])

end Reaching

section EquivalentControl

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (C : Matrix (Fin m) (Fin n) ℝ) (CBinv : Matrix (Fin m) (Fin m) ℝ)

/-- Equivalent input compensating a matched disturbance in the input channel. -/
def equivalentControl (x : Fin n → ℝ) (d : Fin m → ℝ) : Fin m → ℝ :=
  -(CBinv *ᵥ (C *ᵥ (A *ᵥ x))) - d

/-- Velocity projected along the input directions onto the sliding manifold. -/
def equivalentDynamics (x : Fin n → ℝ) : Fin n → ℝ :=
  ((1 - B * CBinv * C) * A) *ᵥ x

/-- Pointwise cancellation for a control-affine plant, with arbitrary drift `v = f x`. -/
theorem equivalentControl_affine_projection (v : Fin n → ℝ) (d : Fin m → ℝ) :
    v + B *ᵥ ((-(CBinv *ᵥ (C *ᵥ v)) - d) + d) = (1 - B * CBinv * C) *ᵥ v := by
  simp only [sub_add_cancel, mulVec_neg, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  rw [sub_eq_add_neg]

/-- The closed-loop velocity equals the same projected linear field for every `d`. -/
theorem equivalentDynamics_indep_disturbance (x : Fin n → ℝ) (d : Fin m → ℝ) :
    A *ᵥ x + B *ᵥ (equivalentControl A C CBinv x d + d) =
      equivalentDynamics A B C CBinv x := by
  rw [equivalentDynamics, ← mulVec_mulVec]
  exact equivalentControl_affine_projection B C CBinv (A *ᵥ x) d

/-- The projected velocity is tangent to every level set of the sliding output. -/
theorem equivalentDynamics_tangent (hinv : (C * B) * CBinv = 1) (x : Fin n → ℝ) :
    C *ᵥ (equivalentDynamics A B C CBinv x) = 0 := by
  simp only [equivalentDynamics, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_one, hinv, Matrix.one_mul, sub_self, Matrix.zero_mul, zero_mulVec]

/-- A trajectory starting in the kernel remains there and solves the autonomous
projected equation, for any matched disturbance signal. -/
theorem equivalentControl_matched_invariance (hinv : (C * B) * CBinv = 1)
    {x : ℝ → Fin n → ℝ} {d : ℝ → Fin m → ℝ} (h0 : C *ᵥ x 0 = 0)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x
      (A *ᵥ x t + B *ᵥ (equivalentControl A C CBinv (x t) (d t) + d t)) (Ici 0) t) :
    IsForwardSolutionIci (equivalentDynamics A B C CBinv) (x 0) x ∧
      ∀ t ≥ 0, C *ᵥ x t = 0 := by
  have hsol : IsForwardSolutionIci (equivalentDynamics A B C CBinv) (x 0) x := by
    refine ⟨rfl, fun t ht => ?_⟩
    rw [← equivalentDynamics_indep_disturbance A B C CBinv (x t) (d t)]
    exact hx t ht
  have hzero : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => C *ᵥ x u) 0 (Ici 0) t := by
    intro t ht
    have hv := hasDerivWithinAt_pi.mp (hsol.2 t ht)
    rw [← equivalentDynamics_tangent A B C CBinv hinv (x t)]
    exact hasDerivWithinAt_pi.mpr fun i =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hv j).const_mul (C i j)
  refine ⟨hsol, fun t ht => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f' := fun _ => 0)
    hzero (fun _ _ => norm_zero.le) (convex_Ici (0 : ℝ)) self_mem_Ici ht
  simpa [h0] using h

/-- In regular coordinates the surface constraint eliminates the second block
from the first block's differential equation. -/
theorem regularForm_sliding_dynamics (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {z₁ : ℝ → Fin n → ℝ} {z₂ : ℝ → Fin m → ℝ}
    (hs : ∀ t ≥ 0, z₂ t = -(K *ᵥ z₁ t))
    (hz : ∀ t ≥ 0, HasDerivWithinAt z₁ (A₁₁ *ᵥ z₁ t + A₁₂ *ᵥ z₂ t) (Ici 0) t) :
    IsForwardSolutionIci (fun z => (A₁₁ - A₁₂ * K) *ᵥ z) (z₁ 0) z₁ := by
  refine ⟨rfl, fun t ht => ?_⟩
  dsimp only
  rw [sub_mulVec, ← mulVec_mulVec, sub_eq_add_neg, ← mulVec_neg, ← hs t ht]
  exact hz t ht

end EquivalentControl

section BoundaryLayer

variable {φ K dBar η : ℝ}

/-- Outside the layer the saturated input has unit magnitude and the sign of `y`. -/
private theorem saturated_radial_bound {y d : ℝ} (hφ : 0 < φ) (hy : φ < |y|)
    (hd : |d| ≤ dBar) (hK : dBar + η ≤ K) :
    y * (-K * clampSat (InputSaturationSpec.symmetric 1 zero_le_one) (y / φ) + d) ≤
      -η * |y| := by
  have hsat : y * clampSat (InputSaturationSpec.symmetric 1 zero_le_one) (y / φ) = |y| := by
    change y * max (-1) (min 1 (y / φ)) = |y|
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h] at hy ⊢
      have hdiv : 1 ≤ y / φ := (le_div_iff₀ hφ).mpr (by simpa using hy.le)
      rw [min_eq_left hdiv, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), mul_one]
    · rw [abs_of_neg h] at hy ⊢
      have hdiv : y / φ ≤ -1 := (div_le_iff₀ hφ).mpr (by linarith)
      rw [max_eq_left ((min_le_right _ _).trans hdiv), mul_neg_one]
  have hdist : y * d ≤ |y| * dBar :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  rw [mul_add, mul_left_comm y (-K), hsat]
  linarith only [hdist, mul_le_mul_of_nonneg_right hK (abs_nonneg y)]

/-- A saturated switching law with gain margin `η` reaches the closed layer by
the stated deadline and keeps the sliding variable inside for all later times. -/
theorem boundaryLayer_sliding_ultimate_bound {s d : ℝ → ℝ} (hφ : 0 < φ) (hη : 0 < η)
    (hK : dBar + η ≤ K) (hd : ∀ t ≥ 0, |d t| ≤ dBar)
    (hs : ∀ t ≥ 0, HasDerivWithinAt s
      (-K * clampSat (InputSaturationSpec.symmetric 1 zero_le_one) (s t / φ) + d t) (Ici 0) t) :
    ∃ T ∈ Icc 0 (max 0 ((|s 0| - φ) / η)), ∀ t ≥ T, |s t| ≤ φ := by
  refine ⟨_, right_mem_Icc.mpr (le_max_left _ _), fun t ht => ?_⟩
  apply layer_bound hφ.le hη.le ((le_max_left _ _).trans ht)
    (fun u hu => (hs u hu).continuousWithinAt)
    (fun u hu _ => (hs u hu.le).hasDerivAt (Ici_mem_nhds hu))
  · exact fun u hu hout => saturated_radial_bound hφ hout (hd u hu.le) hK
  · rw [sub_zero]
    exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans ht)

end BoundaryLayer

end

end ControlPaperLib.RobustAndAdaptive
