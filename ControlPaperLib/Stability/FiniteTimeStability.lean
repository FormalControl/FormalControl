import ControlPaperLib.Stability.LyapunovAndISS
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Sign

/-! # Finite-time and fixed-time Lyapunov estimates -/

set_option autoImplicit false

namespace ControlPaperLib.Stability

open ControlPaperLib.Foundations Set

/-- Bhat–Bernstein settling-time estimate in terms of the initial energy. -/
noncomputable def finiteTimeSettlingBound (c α v₀ : ℝ) : ℝ :=
  v₀ ^ (1 - α) / (c * (1 - α))

/-- Polyakov's uniform estimate, splitting the energy range at one. -/
noncomputable def fixedTimeSettlingBound (c₁ c₂ α β : ℝ) : ℝ :=
  1 / (c₁ * (1 - α)) + 1 / (c₂ * (β - 1))

section Scalar

variable {V d : ℝ → ℝ} {c α : ℝ}

/-- The energy cannot increase, including at a zero of the energy. -/
theorem finiteTime_antitone_of_lyapunov (hc : 0 < c)
    (hV : ∀ t ≥ 0, 0 ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, d t ≤ -c * V t ^ α) : AntitoneOn V (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) ?_
  intro t ht
  exact (hdec t (interior_subset ht)).trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) (Real.rpow_nonneg (hV t (interior_subset ht)) _))

/-- Once zero is attained, nonnegativity and monotonicity force persistence. -/
theorem finiteTime_zero_of_eq_zero (hV : ∀ t ≥ 0, 0 ≤ V t) (hanti : AntitoneOn V (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (hzero : V T = 0) : ∀ t ≥ T, V t = 0 :=
  fun t ht => le_antisymm ((hanti hT (hT.trans ht) ht).trans_eq hzero) (hV t (hT.trans ht))

-- Only interior points need a nonzero base. This also covers the first zero when α < 1.
private theorem power_increment {a b p : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hcont : ∀ t ∈ Icc a b, V t ≠ 0 ∨ 0 ≤ 1 - p)
    (hpos : ∀ t ∈ Ioo a b, 0 < V t) :
    ∃ s ∈ Ioo a b, V b ^ (1 - p) - V a ^ (1 - p) =
      d s * V s ^ (-p) * (1 - p) * (b - a) := by
  have hc : ContinuousOn V (Icc a b) := fun t ht =>
    (hd t (ha.trans ht.1)).continuousWithinAt.mono (fun _ h => ha.trans h.1)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ (fun t => d t * (1 - p) *
    V t ^ (1 - p - 1)) hab (hc.rpow_const hcont) fun t ht =>
      ((hd t (ha.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt ht.1))).rpow_const
        (Or.inl (hpos t ht).ne')
  refine ⟨s, hs, ?_⟩
  rw [show 1 - p - 1 = -p by ring] at he
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he]
  ring

private theorem normalized_decay {p v u : ℝ} (hv : 0 < v) (hu : u ≤ -c * v ^ p) :
    u * v ^ (-p) ≤ -c := by
  refine (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hv.le (-p))).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, mul_one]

private theorem finiteTime_decay_from (hα : α < 1)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, d t ≤ -c * V t ^ α) (hanti : AntitoneOn V (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < V b) :
    V b ^ (1 - α) ≤ V a ^ (1 - α) - c * (1 - α) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpos (s : ℝ) (hs : s ∈ Ioo a b) : 0 < V s :=
    hb.trans_le (hanti (ha.trans hs.1.le) (ha.trans hab) hs.2.le)
  obtain ⟨s, hs, he⟩ := power_increment ha hlt hd
    (fun _ _ => Or.inr (sub_nonneg.mpr hα.le)) hpos
  have h := normalized_decay (hpos s hs) (hdec s (ha.trans hs.1.le))
  linarith only [he, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hα.le)) (sub_nonneg.mpr hab)]

/-- The clipped power estimate holds on the entire forward ray. -/
theorem finiteTime_decay_of_lyapunov (hc : 0 < c) (hα : α < 1)
    (hV : ∀ t ≥ 0, 0 ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, d t ≤ -c * V t ^ α) :
    ∀ t ≥ 0, V t ^ (1 - α) ≤ max 0 (V 0 ^ (1 - α) - c * (1 - α) * t) := by
  intro t ht
  rcases (hV t ht).eq_or_lt with he | hp
  · rw [← he, Real.zero_rpow (sub_pos.mpr hα).ne']
    exact le_max_left _ _
  · apply le_max_of_le_right
    simpa only [sub_zero] using finiteTime_decay_from hα hd hdec
      (finiteTime_antitone_of_lyapunov hc hV hd hdec) le_rfl ht hp

/-- Bhat–Bernstein finite-time convergence, including the bound itself. -/
theorem finiteTime_settling_of_lyapunov (hc : 0 < c) (_hα₀ : 0 < α) (hα : α < 1)
    (hV : ∀ t ≥ 0, 0 ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, d t ≤ -c * V t ^ α) :
    ∀ t ≥ finiteTimeSettlingBound c α (V 0), V t = 0 := by
  intro t ht
  have hk := mul_pos hc (sub_pos.mpr hα)
  have ht₀ := (div_nonneg (Real.rpow_nonneg (hV 0 le_rfl) (1 - α)) hk.le).trans ht
  have h := finiteTime_decay_of_lyapunov hc hα hV hd hdec t ht₀
  have hle := (div_le_iff₀ hk).mp ht
  rw [mul_comm t] at hle
  rw [max_eq_left (sub_nonpos.mpr hle)] at h
  exact ((hV t ht₀).eq_or_lt.resolve_right fun hp =>
    (Real.rpow_pos_of_pos hp _).not_ge h).symm

/-- The superlinear term bounds the time to the unit sublevel independently of the initial
energy. The sublinear term then gives finite-time convergence within that sublevel. -/
theorem fixedTime_settling_of_lyapunov {c₁ c₂ β : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (_hα₀ : 0 < α) (hα : α < 1) (hβ : 1 < β)
    (hV : ∀ t ≥ 0, 0 ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hdec : ∀ t ≥ 0, d t ≤ -c₁ * V t ^ α - c₂ * V t ^ β) :
    ∀ t ≥ fixedTimeSettlingBound c₁ c₂ α β, V t = 0 := by
  have h₁ (t : ℝ) (ht : 0 ≤ t) : d t ≤ -c₁ * V t ^ α :=
    (hdec t ht).trans (sub_le_self _ (mul_nonneg hc₂.le (Real.rpow_nonneg (hV t ht) _)))
  have hanti := finiteTime_antitone_of_lyapunov hc₁ hV hd h₁
  let B := 1 / (c₂ * (β - 1))
  have hk := mul_pos hc₂ (sub_pos.mpr hβ)
  have hB : 0 < B := div_pos one_pos hk
  have hunit : V B ≤ 1 := by
    by_contra! hbig
    have hp (s : ℝ) (hs : s ∈ Icc 0 B) : 0 < V s :=
      (zero_lt_one.trans hbig).trans_le (hanti hs.1 hB.le hs.2)
    obtain ⟨s, hs, he⟩ := power_increment (p := β) le_rfl hB hd
      (fun t ht => Or.inl (hp t ht).ne') (fun t ht => hp t (Ioo_subset_Icc_self ht))
    have h₂ : d s ≤ -c₂ * V s ^ β := by
      linarith only [hdec s hs.1.le, mul_nonneg hc₁.le (Real.rpow_nonneg (hV s hs.1.le) α)]
    have hn := normalized_decay (hp s (Ioo_subset_Icc_self hs)) h₂
    have hinc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_right hn (sub_nonpos.mpr hβ.le)) hB.le
    have htime : c₂ * (β - 1) * B = 1 := mul_div_cancel₀ _ hk.ne'
    linarith only [he, hinc, htime, Real.rpow_pos_of_pos (hp 0 (left_mem_Icc.mpr hB.le)) (1 - β),
      Real.rpow_le_one_of_one_le_of_nonpos hbig.le (sub_nonpos.mpr hβ.le)]
  intro t ht
  have ha := mul_pos hc₁ (sub_pos.mpr hα)
  have htime : 1 / (c₁ * (1 - α)) ≤ t - B := le_sub_iff_add_le.mpr ht
  have hBt := sub_nonneg.mp ((div_pos one_pos ha).le.trans htime)
  rcases (hV t (hB.le.trans hBt)).eq_or_lt with he | hp
  · exact he.symm
  · have h := finiteTime_decay_from hα hd h₁ hanti hB.le hBt hp
    linarith only [h, (div_le_iff₀ ha).mp htime, Real.rpow_pos_of_pos hp (1 - α),
      Real.rpow_le_one (hV B hB.le) hunit (sub_nonneg.mpr hα.le)]

end Scalar

/-- Class K bounds imply positive definiteness. Every forward solution is at the origin
from the stated time onward, and the origin is Lyapunov stable. -/
theorem finiteTime_stability_of_lyapunov {ι : Type*} [Fintype ι]
    {vf : (ι → ℝ) → (ι → ℝ)} {V : (ι → ℝ) → ℝ} {DV : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {α₁ α₂ : ℝ → ℝ} {c α : ℝ}
    (h₁ : IsClassK α₁) (h₂ : IsClassK α₂)
    (hb : ∀ z, α₁ ‖z‖ ≤ V z ∧ V z ≤ α₂ ‖z‖)
    (hc : 0 < c) (hα₀ : 0 < α) (hα : α < 1)
    (hd : ∀ z, HasFDerivAt V (DV z) z)
    (hflow : ∀ z, DV z (vf z) ≤ -c * V z ^ α) :
    IsLyapunovStable vf ∧ ∀ a x, IsForwardSolutionIci vf a x →
      ∀ t ≥ finiteTimeSettlingBound c α (V a), x t = 0 := by
  have hV (z : ι → ℝ) : 0 ≤ V z := (h₁.nonneg (norm_nonneg z)).trans (hb z).1
  refine ⟨lyapunov_stability_of_nonincreasing_energy h₁ h₂ hb hd
    (fun z => (hflow z).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (Real.rpow_nonneg (hV z) _))), ?_⟩
  intro a x hx t ht
  have h := finiteTime_settling_of_lyapunov (V := fun s => V (x s)) hc hα₀ hα
    (fun s _ => hV (x s)) (fun s hs => (hd _).comp_hasDerivWithinAt s (hx.2 s hs))
    (fun s _ => hflow (x s)) t (by simpa only [hx.1] using ht)
  exact by_contra fun hne => (h₁.pos (norm_pos_iff.mpr hne)).not_ge ((hb _).1.trans_eq h)

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {vf : E → E} {a : E} {x : ℝ → E} {T : ℝ}

/-- Reverse Grönwall on the compact trajectory image rules out a first arrival from
a nonzero initial state, even when the field is only locally Lipschitz. -/
theorem no_finiteTime_convergence_of_locallyLipschitz (hlip : LocallyLipschitz vf)
    (heq : vf 0 = 0) (hT : 0 ≤ T) (hx : IsForwardSolutionOn vf a (Icc 0 T) x)
    (hzero : x T = 0) : a = 0 := by
  have hcont : ContinuousOn x (Icc 0 T) := fun s hs => (hx.2 s hs).continuousWithinAt
  obtain ⟨L, hL⟩ := hlip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hcont)
  have hmap : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) :=
    fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => x (T - r)) (-vf (x (T - s))) (Icc 0 T) s := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using
      (hx.2 _ (hmap hs)).scomp s ((hasDerivWithinAt_id s (Icc 0 T)).const_sub T) hmap
  have hk : 0 < (L : ℝ) + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  have h := norm_sub_le_of_linear_growth (M₀ := 0) hk hd (by
    intro s hs
    have hbound := hL.norm_sub_le (mem_image_of_mem x (hmap hs))
      (mem_image_of_mem x (right_mem_Icc.mpr hT))
    simp only [hzero, heq, sub_zero] at hbound
    simp only [norm_neg, sub_zero, hzero, zero_add]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))) T (right_mem_Icc.mpr hT)
  simpa [hzero, hx.1] using h

/-- A globally Lipschitz field fixing zero cannot carry a nonzero initial state to zero
at any finite forward time. -/
theorem no_finiteTime_convergence_of_lipschitz {L : NNReal} (hlip : LipschitzWith L vf)
    (heq : vf 0 = 0) (hx : IsForwardSolutionOn vf a (Ici 0) x) (ha : a ≠ 0) :
    ∀ t ≥ 0, x t ≠ 0 := by
  intro t ht hzero
  exact ha (no_finiteTime_convergence_of_locallyLipschitz hlip.locallyLipschitz heq ht
    ⟨hx.1, fun s hs => (hx.2 s hs.1).mono Icc_subset_Ici_self⟩ hzero)

end Uniqueness

section SignedPower

variable {α a : ℝ} {x : ℝ → ℝ}

-- At a zero the velocity also vanishes, so taking the absolute value preserves
-- the zero derivative even though the absolute value itself has a corner.
private theorem signedPower_abs_deriv (hα : 0 < α)
    (hx : IsForwardSolutionOn (fun z : ℝ => -Real.sign z * |z| ^ α) a (Ici 0) x)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => |x s|) (-1 * |x t| ^ α) (Ici 0) t := by
  have hd : HasDerivWithinAt x (-Real.sign (x t) * |x t| ^ α) (Ici 0) t := hx.2 t ht
  rcases lt_trichotomy (x t) 0 with hn | hz | hp
  · have he := hd.continuousWithinAt.eventually (gt_mem_nhds hn)
    rw [Real.sign_of_neg hn, neg_neg, one_mul] at hd
    rw [neg_one_mul]
    exact hd.neg.congr_of_eventuallyEq (he.mono fun _ h => abs_of_neg h) (abs_of_neg hn)
  · rw [hasDerivWithinAt_iff_isLittleO] at hd ⊢
    simpa only [hz, Real.sign_zero, neg_zero, zero_mul, abs_zero, Real.zero_rpow hα.ne',
      mul_zero, smul_zero, sub_zero, Real.norm_eq_abs] using hd.norm_left
  · have he := hd.continuousWithinAt.eventually (lt_mem_nhds hp)
    rw [Real.sign_of_pos hp] at hd
    exact hd.congr_of_eventuallyEq (he.mono fun _ h => abs_of_pos h) (abs_of_pos hp)

/-- Every forward solution of the signed-power equation stays within its initial
radius and reaches zero for the first time at exactly the Bhat–Bernstein bound. -/
theorem signedPower_finiteTime_stability (hα₀ : 0 < α) (hα : α < 1)
    (hx : IsForwardSolutionOn (fun z : ℝ => -Real.sign z * |z| ^ α) a (Ici 0) x) :
    ∀ t ≥ 0, |x t| ≤ |a| ∧ (x t = 0 ↔ |a| ^ (1 - α) / (1 - α) ≤ t) := by
  have hd := signedPower_abs_deriv hα₀ hx
  have hV (s : ℝ) (_hs : 0 ≤ s) := abs_nonneg (x s)
  have hanti := finiteTime_antitone_of_lyapunov (α := α) one_pos hV hd (fun _ _ => le_rfl)
  intro t ht
  refine ⟨by simpa only [hx.1] using hanti (le_refl (0 : ℝ)) ht ht, ?_⟩
  constructor
  · intro hz
    have hc : ContinuousOn x (Icc 0 t) :=
      fun s hs => (hx.2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hclosed : IsClosed {s | s ∈ Icc 0 t ∧ x s = 0} :=
      isClosed_Icc.isClosed_eq hc continuousOn_const
    have hcompact := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
    obtain ⟨b, hb, hmin⟩ := hcompact.exists_isLeast ⟨t, right_mem_Icc.mpr ht, hz⟩
    have hpow := sub_pos.mpr hα
    rcases hb.1.1.eq_or_lt with he | hpos
    · have ha : a = 0 := hx.1.symm.trans ((congrArg x he).trans hb.2)
      simpa only [ha, abs_zero, Real.zero_rpow hpow.ne', zero_div] using ht
    have hne (s : ℝ) (hs : s ∈ Ioo 0 b) : 0 < |x s| :=
      abs_pos.mpr fun hs₀ => hs.2.not_ge (hmin ⟨⟨hs.1.le, hs.2.le.trans hb.1.2⟩, hs₀⟩)
    obtain ⟨s, hs, he⟩ := power_increment le_rfl hpos hd (fun _ _ => Or.inr hpow.le) hne
    rw [hb.2, abs_zero, Real.zero_rpow hpow.ne', hx.1, mul_assoc (-1 : ℝ),
      ← Real.rpow_add (hne s hs), add_neg_cancel, Real.rpow_zero] at he
    exact (div_le_iff₀ hpow).mpr (by
      linarith only [he, mul_le_mul_of_nonneg_right hb.1.2 hpow.le])
  · intro htime
    have h := finiteTime_settling_of_lyapunov one_pos hα₀ hα hV hd (fun _ _ => le_rfl)
    exact abs_eq_zero.mp (h t (by simpa only [finiteTimeSettlingBound, hx.1, one_mul] using htime))

end SignedPower

end ControlPaperLib.Stability
