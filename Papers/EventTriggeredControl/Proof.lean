import Papers.EventTriggeredControl.Statement
import ControlPaperLib.Foundations.GronwallAndComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Papers.EventTriggeredControl

open Set Filter ControlPaperLib.DigitalImplementation ControlPaperLib.Foundations
open scoped Topology

theorem etc_uniform_miet_and_zeno_exclusion_proved : etc_uniform_miet_and_zeno_exclusion := by
  intro E _ _ s f x L σ hL hσ hf _ hx hd htrigger
  have hK : 0 < 2 * L := by positivity
  have hden : 0 < 1 + σ := by positivity
  have harg : 1 < 1 + 2 * σ / (1 + σ) := lt_add_of_pos_right _ (by positivity)
  have hmiet : s.HasUniformMIET (Real.log (1 + 2 * σ / (1 + σ)) / (2 * L)) := by
    refine ⟨div_pos (Real.log_pos harg) hK, fun k => ?_⟩
    let a := s.time k
    let b := s.time (k + 1)
    have hab : a ≤ b := (s.strictMono (Nat.lt_succ_self k)).le
    -- Use ‖x'‖ ≤ L * ‖x a‖ + 2 * L * ‖x t - x a‖ on this hold.
    have drift := norm_sub_le_of_linear_growth (M₀ := L * ‖x a‖) hK (hd k) (by
      intro t _
      apply (hf (x t) (x a - x t)).trans
      rw [norm_sub_rev (x a)]
      linarith only [mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (x t) (x a)) hL.le])
      b (right_mem_Icc.mpr hab)
    rw [norm_sub_rev (x b), show L * ‖x a‖ / (2 * L) = ‖x a‖ / 2 from
      (div_eq_iff hK.ne').mpr (by ring)] at drift
    rw [div_le_iff₀ hK, mul_comm _ (2 * L), Real.log_le_iff_le_exp (zero_lt_one.trans harg),
      ← le_sub_iff_add_le', div_le_iff₀ hden]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (hx k))
    linarith only [mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (x a) (x b)) hσ.le,
      htrigger k, mul_le_mul_of_nonneg_right drift hden.le]
  exact ⟨hmiet, s.isZenoFree_of_hasUniformMIET hmiet⟩

theorem etc_inter_event_exponential_and_iss_stability_proved :
    etc_inter_event_exponential_and_iss_stability := by
  intro E U _ _ _ s f x w V DV α₁ α₂ c γe γw θ δ W hs _ h₁ h₂ hc _ hγw _ hθ hδ _ _
    hD hV hdiss hw hseg
  let rate := (1 - θ) * c / α₂
  let bias := δ + γw * W ^ 2
  have hr : 0 < rate := div_pos (mul_pos (sub_pos.mpr hθ) hc) h₂
  have hb : 0 ≤ bias := add_nonneg hδ (mul_nonneg hγw (sq_nonneg _))
  -- Retain the transient bias term while chaining the estimates across events.
  have chain := piecewise_exp_decay_with_bias (V := fun t => V (x t)) (lam := rate)
    (c := bias) s.time_zero s.strictMono (by
      intro k
      apply exp_decay_with_bias_on_Icc hr.ne' (d := fun t =>
        DV (x t) (f (x t) (x (s.time k) - x t) (w t)))
      · exact fun t ht => (hD _).comp_hasDerivWithinAt t (hseg k t ht).1
      intro t ht
      have hu := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hw t ((s.time_nonneg k).trans ht.1)) 2) hγw
      have hdec := mul_le_mul_of_nonneg_left (hV (x t)).2 hr.le
      rw [← mul_assoc, show rate * α₂ = (1 - θ) * c from div_mul_cancel₀ _ h₂.ne'] at hdec
      apply (hdiss _ _ _).trans
      dsimp only [bias]
      linarith only [hdec, hu, (hseg k t ht).2])
  have bound (t : ℝ) (ht : 0 ≤ t) :
      α₁ * ‖x t‖ ^ 2 ≤ Real.exp (-rate * t) * V (x 0) + bias / rate := by
    obtain ⟨k, hkt, htk⟩ := s.exists_interval_of_isZenoFree hs t ht
    apply ((hV _).1.trans (chain k t ⟨hkt, htk.le⟩)).trans
    linarith only [mul_nonneg (div_nonneg hb hr.le) (Real.exp_pos (-rate * t)).le]
  refine ⟨hr, bound, fun hδ₀ hW₀ t ht => ?_⟩
  have he := bound t ht
  rw [show bias = 0 by simp [bias, hδ₀, hW₀], zero_div, add_zero] at he
  have h := he.trans (mul_le_mul_of_nonneg_left (hV (x 0)).2 (Real.exp_pos _).le)
  calc
    ‖x t‖ ^ 2 ≤ (Real.exp (-rate * t) * (α₂ * ‖x 0‖ ^ 2)) / α₁ :=
      (le_div_iff₀ h₁).mpr (by rwa [mul_comm _ α₁])
    _ = _ := by ring

-- Matching adjacent curves gives continuity up to, but excluding, the accumulation time.
private theorem glue_holds (s : EventTriggerSchedule) (hs : Tendsto s.time atTop (𝓝 1))
    (curve : ℕ → ℝ → ℝ) (hc : ∀ k, Continuous (curve k))
    (hmatch : ∀ k, curve k (s.time (k + 1)) = curve (k + 1) (s.time (k + 1))) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Ico 0 1) ∧
      ∀ k, EqOn x (curve k) (Icc (s.time k) (s.time (k + 1))) := by
  let index := fun t => Classical.epsilon fun k => t ∈ Ico (s.time k) (s.time (k + 1))
  let x := fun t => curve (index t) t
  have hhalf (k : ℕ) : EqOn x (curve k) (Ico (s.time k) (s.time (k + 1))) := by
    intro t ht
    have hi : t ∈ Ico (s.time (index t)) (s.time (index t + 1)) :=
      Classical.epsilon_spec (p := fun j => t ∈ Ico (s.time j) (s.time (j + 1))) ⟨k, ht⟩
    have heq : index t = k := le_antisymm
      (Nat.le_of_lt_succ (s.strictMono.lt_iff_lt.mp (hi.1.trans_lt ht.2)))
      (Nat.le_of_lt_succ (s.strictMono.lt_iff_lt.mp (ht.1.trans_lt hi.2)))
    simp only [x, heq]
  have hpiece (k : ℕ) : EqOn x (curve k) (Icc (s.time k) (s.time (k + 1))) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact (hhalf (k + 1) (left_mem_Ico.mpr (s.strictMono (Nat.lt_succ_self _)))).trans
        (hmatch k).symm
    · exact hhalf k ⟨ht.1, hlt⟩
  have hcont (n : ℕ) : ContinuousOn x (Icc 0 (s.time n)) := by
    induction n with
    | zero => simp [s.time_zero]
    | succ n ih =>
      rw [← Icc_union_Icc_eq_Icc (s.time_nonneg n) (s.strictMono (Nat.lt_succ_self n)).le]
      exact ih.union_of_isClosed ((hc n).continuousOn.congr (hpiece n)) isClosed_Icc isClosed_Icc
  refine ⟨x, ?_, hpiece⟩
  intro t ht
  obtain ⟨n, hn⟩ := (hs.eventually_const_lt ht.2).exists
  apply (hcont n t ⟨ht.1, hn.le⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hn))) (fun _ hr => ⟨hr.1.1, hr.2⟩)

private noncomputable def relativeError (h : ℝ) : ℝ :=
  (1 - Real.exp (-2 * h)) / (1 + Real.exp (-2 * h))

private theorem relativeError_zero : relativeError 0 = 0 := by simp [relativeError]

private theorem relativeError_strictMono : StrictMono relativeError := by
  intro a b hab
  unfold relativeError
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [Real.exp_lt_exp.mpr (show -2 * b < -2 * a by linarith)]

private theorem hold_error {h z y : ℝ} (hh : 0 ≤ h)
    (hy : y = z * (1 + Real.exp (-2 * h)) / 2) :
    ‖z - y‖ = relativeError h * ‖y‖ := by
  have hr := relativeError_zero.ge.trans (relativeError_strictMono.monotone hh)
  have he : z - y = relativeError h * y := by
    rw [hy, relativeError, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    ring
  rw [he, norm_mul, Real.norm_of_nonneg hr]

theorem etc_zero_threshold_zeno_accumulation_counterexample_proved :
    etc_zero_threshold_zeno_accumulation_counterexample := by
  unfold etc_zero_threshold_zeno_accumulation_counterexample
  intro gap σ
  let time := fun k : ℕ => 1 - (1 / 2 : ℝ) ^ k
  have hgap (k : ℕ) : time (k + 1) - time k = gap k := by
    dsimp only [time, gap]
    rw [pow_succ]
    ring
  have hpos (k : ℕ) : 0 < gap k := by dsimp only [gap]; positivity
  let s : EventTriggerSchedule := ⟨time, by simp [time], strictMono_nat_of_lt_succ
    (fun k => sub_pos.mp ((hgap k).symm ▸ hpos k))⟩
  have hstep (k : ℕ) : s.time (k + 1) - s.time k = gap k := hgap k
  have hlt (k : ℕ) : s.time k < 1 := sub_lt_self _ (by positivity)
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs : Tendsto s.time atTop (𝓝 1) := by
    simpa only [sub_zero] using hpow.const_sub 1
  have hlim : Tendsto gap atTop (𝓝 0) := hpow.comp (tendsto_add_atTop_nat 1)
  -- Each completed hold contributes one positive factor to the next event value.
  let sample := fun k : ℕ => ∏ i ∈ Finset.range k, (1 + Real.exp (-2 * gap i)) / 2
  let curve := fun (k : ℕ) (t : ℝ) => sample k * (1 + Real.exp (-2 * (t - s.time k))) / 2
  have hsample (k : ℕ) : 0 < sample k := Finset.prod_pos fun i _ => by positivity
  have hstart (k : ℕ) : curve k (s.time k) = sample k := by
    simp only [curve, sub_self, mul_zero, Real.exp_zero]
    ring
  have hmatch (k : ℕ) : curve k (s.time (k + 1)) = curve (k + 1) (s.time (k + 1)) := by
    rw [hstart]
    dsimp only [curve, sample]
    rw [hstep, Finset.prod_range_succ]
    ring
  have hd (k : ℕ) (t : ℝ) :
      HasDerivAt (curve k) (-curve k t + (sample k - curve k t)) t := by
    have he := (((hasDerivAt_id t).sub_const (s.time k)).const_mul (-2)).exp
    apply (((he.const_add 1).const_mul (sample k)).div_const 2).congr_deriv
    dsimp [curve]
    ring
  obtain ⟨x, hc, hpiece⟩ := glue_holds s hs curve
    (fun k => continuous_iff_continuousAt.mpr fun t => (hd k t).continuousAt) hmatch
  have hx (k : ℕ) : x (s.time k) = sample k :=
    (hpiece k (left_mem_Icc.mpr (s.strictMono (Nat.lt_succ_self k)).le)).trans (hstart k)
  refine ⟨s, x, fun _ => rfl, hlt, hs, ?_, ?_, ?_, ?_, hc, ?_⟩
  · intro hz
    obtain ⟨k, _, hk⟩ := exists_le_of_tendsto_atTop hz 0 1
    exact (hlt k).not_ge hk
  · exact fun k => relativeError_zero.ge.trans_lt (relativeError_strictMono (hpos k))
  · have hr : Continuous relativeError := by
      unfold relativeError
      fun_prop (disch := intro h; positivity)
    change Tendsto (relativeError ∘ gap) atTop (𝓝 0)
    simpa only [relativeError_zero] using (hr.tendsto 0).comp hlim
  · simpa [s.time_zero, sample] using hx 0
  intro k
  have hform (t : ℝ) (ht : t ∈ Icc (s.time k) (s.time (k + 1))) :
      x t = x (s.time k) * (1 + Real.exp (-2 * (t - s.time k))) / 2 := by
    rw [hx k]
    exact hpiece k ht
  have ha : 0 < x (s.time k) := (hx k).symm ▸ hsample k
  refine ⟨ha, fun t ht => ⟨hform t ht, ?_⟩, ?_, ?_⟩
  · apply ((hd k t).hasDerivWithinAt.congr_of_mem (hpiece k) ht).congr_deriv
    dsimp only
    rw [hpiece k ht, hx k]
  · intro t ht
    have hy := hform t (Ico_subset_Icc_self ht)
    have hypos : 0 < x t := by rw [hy]; positivity
    rw [hold_error (sub_nonneg.mpr ht.1) hy]
    apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr hypos.ne')
    exact relativeError_strictMono ((sub_lt_sub_right ht.2 _).trans_eq (hstep k))
  · have hle := (s.strictMono (Nat.lt_succ_self k)).le
    rw [hold_error (sub_nonneg.mpr hle) (hform _ (right_mem_Icc.mpr hle)), hstep k]
    rfl

end Papers.EventTriggeredControl
