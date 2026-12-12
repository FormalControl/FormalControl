import ControlPaperLib.DigitalImplementation.EventAndQuantization
import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Foundations.GronwallAndComparison
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Control barrier functions and half-space safety filters -/

set_option autoImplicit false

namespace ControlPaperLib.Safety

open Set ControlPaperLib.Foundations ControlPaperLib.DigitalImplementation
open scoped Matrix

noncomputable section

structure ControlAffineSystem (n m : ℕ) where
  f : (Fin n → ℝ) → Fin n → ℝ
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ

def ControlAffineSystem.dynamics {n m : ℕ} (sys : ControlAffineSystem n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  sys.f x + sys.g x *ᵥ u

section Trajectories

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cbfResidual (h : E → ℝ) (Dh : E → E →L[ℝ] ℝ) (vf : E → U → E)
    (γ : ℝ) (x : E) (u : U) : ℝ :=
  Dh x (vf x u) + γ * h x

variable {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {vf : E → U → E}
    {γ : ℝ} {x : ℝ → E} {u : ℝ → U}

/-- Nonnegative CBF residual along a controlled solution preserves the safe set. -/
theorem cbf_forward_invariance {x₀ : E} (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hx : IsControlledSolutionIci vf u x₀ x) (h₀ : 0 ≤ h (x 0))
    (hr : ∀ t ≥ 0, 0 ≤ cbfResidual h Dh vf γ (x t) (u t)) :
    ∀ t ≥ 0, 0 ≤ h (x t) := by
  intro t ht
  apply (mul_nonneg (Real.exp_pos _).le h₀).trans
  apply exp_lower_bound_on_Ici (V := fun s => h (x s)) (γ := γ)
    (fun s hs => (hh _).comp_hasDerivWithinAt s (hx.2 s hs)) _ t ht
  intro s hs
  linarith only [show 0 ≤ Dh (x s) (vf (x s) (u s)) + γ * h (x s) from hr s hs]

private theorem cbf_segment_invariance {a b : ℝ} (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (vf (x t) (u t)) (Ico a b) t)
    (hr : ∀ t ∈ Ico a b, 0 ≤ cbfResidual h Dh vf γ (x t) (u t))
    (ha : 0 ≤ h (x a)) : ∀ t ∈ Icc a b, 0 ≤ h (x t) := by
  by_cases hab : a < b
  · have interiorSafe (t : ℝ) (ht : t ∈ Ico a b) : 0 ≤ h (x t) := by
      have hsub : Icc a t ⊆ Ico a b := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
      apply (mul_nonneg (Real.exp_pos _).le ha).trans
      apply exp_lower_bound_on_Icc (V := fun s => h (x s)) (γ := γ)
        (fun s hs => (hh _).comp_hasDerivWithinAt s ((hx s (hsub hs)).mono hsub))
        _ t (right_mem_Icc.mpr ht.1)
      intro s hs
      linarith only [show 0 ≤ Dh (x s) (vf (x s) (u s)) + γ * h (x s) from hr s (hsub hs)]
    have hcont : ContinuousOn (fun t => h (x t)) (Icc a b) :=
      (continuous_iff_continuousAt.mpr fun z => (hh z).continuousAt).comp_continuousOn hc
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 0))
    have hsub : Ico a b ⊆ Icc a b ∩ (fun t => h (x t)) ⁻¹' Ici 0 :=
      fun t ht => ⟨Ico_subset_Icc_self ht, interiorSafe t ht⟩
    have hsafe := closure_minimal hsub hclosed
    rw [closure_Ico hab.ne] at hsafe
    exact fun t ht => (hsafe ht).2
  · intro t ht
    have heq : t = a := (ht.2.trans (le_of_not_gt hab)).antisymm ht.1
    simpa only [heq] using ha

/-- A held input needs a residual certificate only before the next update.
Continuity of the state carries safety to the right endpoint. -/
theorem zoh_cbf_segment_invariance {a b : ℝ} {held : U} (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Ico a b, HasDerivWithinAt x (vf (x t) held) (Ico a b) t)
    (hr : ∀ t ∈ Ico a b, 0 ≤ cbfResidual h Dh vf γ (x t) held)
    (ha : 0 ≤ h (x a)) : ∀ t ∈ Icc a b, 0 ≤ h (x t) :=
  cbf_segment_invariance (u := fun _ => held) hh hc hx hr ha

/-- Safety across an unbounded event schedule. Each interval may have its own input law. -/
theorem cbf_piecewise_invariance (s : EventTriggerSchedule) (hs : s.IsZenoFree)
    {input : ℕ → ℝ → U} (hh : ∀ z, HasFDerivAt h (Dh z) z) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ k, ∀ t ∈ Ico (s.time k) (s.time (k + 1)),
      HasDerivWithinAt x (vf (x t) (input k t)) (Ico (s.time k) (s.time (k + 1))) t)
    (hr : ∀ k, ∀ t ∈ Ico (s.time k) (s.time (k + 1)),
      0 ≤ cbfResidual h Dh vf γ (x t) (input k t))
    (h₀ : 0 ≤ h (x 0)) : ∀ t ≥ 0, 0 ≤ h (x t) := by
  have segment (k : ℕ) := cbf_segment_invariance hh
    (hc.mono (show Icc (s.time k) (s.time (k + 1)) ⊆ Ici 0 from
      fun _ ht => (s.time_nonneg k).trans ht.1)) (hx k) (hr k)
  have safeAtEvent (k : ℕ) : 0 ≤ h (x (s.time k)) := by
    induction k with
    | zero => simpa only [s.time_zero] using h₀
    | succ k ih => exact segment k ih _ (right_mem_Icc.mpr (s.strictMono (Nat.lt_succ_self k)).le)
  intro t ht
  obtain ⟨k, hkt, htk⟩ := s.exists_interval_of_isZenoFree hs t ht
  exact segment k (safeAtEvent k) t ⟨hkt, htk.le⟩

/-- Periodic sampling with an arbitrary sequence of held inputs. -/
theorem periodic_cbf_invariance (s : SamplingSpec) {held : ℕ → U}
    (hh : ∀ z, HasFDerivAt h (Dh z) z) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ k : ℕ, let I := Ico ((k : ℝ) * s.period) (((k + 1 : ℕ) : ℝ) * s.period)
                   ∀ t ∈ I, HasDerivWithinAt x (vf (x t) (held k)) I t)
    (hr : ∀ k : ℕ, ∀ t ∈ Ico ((k : ℝ) * s.period) (((k + 1 : ℕ) : ℝ) * s.period),
      0 ≤ cbfResidual h Dh vf γ (x t) (held k))
    (h₀ : 0 ≤ h (x 0)) : ∀ t ≥ 0, 0 ≤ h (x t) := by
  let events : EventTriggerSchedule := ⟨fun k => (k : ℝ) * s.period, by simp,
    fun _ _ hlt => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) s.period_pos⟩
  exact cbf_piecewise_invariance events (Filter.Tendsto.atTop_mul_const s.period_pos
    tendsto_natCast_atTop_atTop) (input := fun k _ => held k) hh hc hx hr h₀

variable [NormedAddCommGroup U]

/-- A margin at a reference state and input covers bounded errors in both quantities. -/
theorem robust_cbf_residual_nonneg_of_lipschitz {z zRef : E} {v vRef : U}
    {Lx Lu dX dU : ℝ} (hLx : 0 ≤ Lx) (hLu : 0 ≤ Lu)
    (hlip : |cbfResidual h Dh vf γ z v - cbfResidual h Dh vf γ zRef vRef| ≤
      Lx * ‖z - zRef‖ + Lu * ‖v - vRef‖)
    (hmargin : Lx * dX + Lu * dU ≤ cbfResidual h Dh vf γ zRef vRef)
    (hx : ‖z - zRef‖ ≤ dX) (hu : ‖v - vRef‖ ≤ dU) :
    0 ≤ cbfResidual h Dh vf γ z v := by
  have herr := hlip.trans ((add_le_add (mul_le_mul_of_nonneg_left hx hLx)
    (mul_le_mul_of_nonneg_left hu hLu)).trans hmargin)
  linarith only [(abs_le.mp herr).1]

/-- An observer's residual margin implies safety even if state and applied input
differ from their reference values between events. -/
theorem robust_piecewise_cbf_invariance (s : EventTriggerSchedule) (hs : s.IsZenoFree)
    {input : ℕ → ℝ → U} {xRef : ℕ → ℝ → E} {uRef : ℕ → ℝ → U}
    {Lx Lu : ℝ} {dX dU : ℕ → ℝ → ℝ} (hLx : 0 ≤ Lx) (hLu : 0 ≤ Lu)
    (hh : ∀ z, HasFDerivAt h (Dh z) z) (hc : ContinuousOn x (Ici 0))
    (hx : ∀ k, ∀ t ∈ Ico (s.time k) (s.time (k + 1)),
      HasDerivWithinAt x (vf (x t) (input k t)) (Ico (s.time k) (s.time (k + 1))) t)
    (hlip : ∀ k, ∀ t ∈ Ico (s.time k) (s.time (k + 1)),
      |cbfResidual h Dh vf γ (x t) (input k t) - cbfResidual h Dh vf γ (xRef k t) (uRef k t)| ≤
        Lx * ‖x t - xRef k t‖ + Lu * ‖input k t - uRef k t‖)
    (herr : ∀ k, ∀ t ∈ Ico (s.time k) (s.time (k + 1)),
      ‖x t - xRef k t‖ ≤ dX k t ∧ ‖input k t - uRef k t‖ ≤ dU k t)
    (hmargin : ∀ k, ∀ t ∈ Ico (s.time k) (s.time (k + 1)),
      Lx * dX k t + Lu * dU k t ≤ cbfResidual h Dh vf γ (xRef k t) (uRef k t))
    (h₀ : 0 ≤ h (x 0)) : ∀ t ≥ 0, 0 ≤ h (x t) :=
  cbf_piecewise_invariance s hs hh hc hx (fun k t ht =>
    robust_cbf_residual_nonneg_of_lipschitz hLx hLu (hlip k t ht) (hmargin k t ht)
      (herr k t ht).1 (herr k t ht).2) h₀

end Trajectories

section Projection

variable {m : ℕ}

/-- Projection of the nominal input onto a single affine CBF constraint. -/
def halfSpaceSafetyFilter (a : Fin m → ℝ) (b : ℝ) (uNom : Fin m → ℝ) : Fin m → ℝ :=
  let margin := a ⬝ᵥ uNom + b
  if 0 ≤ margin then uNom else uNom - (margin / (a ⬝ᵥ a)) • a

variable {a uNom : Fin m → ℝ} {b : ℝ}

theorem halfSpaceSafetyFilter_eq_nominal (h : 0 ≤ a ⬝ᵥ uNom + b) :
    halfSpaceSafetyFilter a b uNom = uNom := ite_eq_left h

theorem halfSpaceSafetyFilter_residual (ha : a ≠ 0) :
    a ⬝ᵥ halfSpaceSafetyFilter a b uNom + b = max 0 (a ⬝ᵥ uNom + b) := by
  by_cases h : 0 ≤ a ⬝ᵥ uNom + b
  · rw [halfSpaceSafetyFilter_eq_nominal h, max_eq_right h]
  · rw [halfSpaceSafetyFilter, ite_eq_right h, max_eq_left (le_of_not_ge h),
      dotProduct_sub, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.mpr ha)]
    ring

theorem halfSpaceSafetyFilter_feasible (ha : a ≠ 0) :
    0 ≤ a ⬝ᵥ halfSpaceSafetyFilter a b uNom + b := by
  rw [halfSpaceSafetyFilter_residual ha]
  exact le_max_left _ _

private theorem projection_displacement_nonneg (ha : a ≠ 0) {v : Fin m → ℝ}
    (hv : 0 ≤ a ⬝ᵥ v + b) :
    0 ≤ (halfSpaceSafetyFilter a b uNom - uNom) ⬝ᵥ (v - halfSpaceSafetyFilter a b uNom) := by
  by_cases h : 0 ≤ a ⬝ᵥ uNom + b
  · simp [halfSpaceSafetyFilter_eq_nominal h]
  · let p := halfSpaceSafetyFilter a b uNom
    have boundary : a ⬝ᵥ p + b = 0 :=
      (halfSpaceSafetyFilter_residual ha).trans (max_eq_left (le_of_not_ge h))
    have hd : p - uNom = -((a ⬝ᵥ uNom + b) / (a ⬝ᵥ a)) • a := by
      simp only [p, halfSpaceSafetyFilter, ite_eq_right h, neg_smul]
      abel
    change 0 ≤ (p - uNom) ⬝ᵥ (v - p)
    rw [hd, smul_dotProduct, smul_eq_mul, dotProduct_sub]
    exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)))) (by linarith only [boundary, hv])

/-- Squared distance to a feasible competitor splits into the squared displacement,
the squared distance to the projection, and a nonnegative cross term. -/
private theorem projection_distance_bound (ha : a ≠ 0) {v : Fin m → ℝ}
    (hv : 0 ≤ a ⬝ᵥ v + b) :
    let p := halfSpaceSafetyFilter a b uNom
    (∑ i, (p i - uNom i)^2) + (v - p) ⬝ᵥ (v - p) ≤ ∑ i, (v i - uNom i)^2 := by
  let p := halfSpaceSafetyFilter a b uNom
  have cross : 0 ≤ (p - uNom) ⬝ᵥ (v - p) := projection_displacement_nonneg ha hv
  have expand (i : Fin m) : (v i - uNom i)^2 =
      (p i - uNom i)^2 + (v i - p i) * (v i - p i) + 2 * ((p i - uNom i) * (v i - p i)) := by
    ring
  dsimp only
  change (∑ i, (p i - uNom i)^2) + (v - p) ⬝ᵥ (v - p) ≤ _
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) cross)

theorem halfSpaceSafetyFilter_minimal_norm (ha : a ≠ 0) (v : Fin m → ℝ)
    (hv : 0 ≤ a ⬝ᵥ v + b) :
    (∑ i, (halfSpaceSafetyFilter a b uNom i - uNom i)^2) ≤ ∑ i, (v i - uNom i)^2 :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans
    (projection_distance_bound ha hv)

theorem halfSpaceSafetyFilter_unique_minimizer (ha : a ≠ 0) (v : Fin m → ℝ)
    (hv : 0 ≤ a ⬝ᵥ v + b)
    (heq : (∑ i, (halfSpaceSafetyFilter a b uNom i - uNom i)^2) = ∑ i, (v i - uNom i)^2) :
    v = halfSpaceSafetyFilter a b uNom := by
  let p := halfSpaceSafetyFilter a b uNom
  have hd := projection_distance_bound (uNom := uNom) ha hv
  dsimp only at hd
  rw [heq] at hd
  have hz : (v - p) ⬝ᵥ (v - p) = 0 :=
    le_antisymm ((add_le_iff_nonpos_right _).mp hd)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg ((v - p) i))
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)

end Projection

end

end ControlPaperLib.Safety
