import Papers.SampledDataCBF.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace Papers.SampledDataCBF

open Set ControlPaperLib.DigitalImplementation

private def tick (s : SamplingSpec) (n : ℕ) : ℝ := n * s.period

private theorem tick_succ (s : SamplingSpec) (n : ℕ) :
    tick s (n + 1) = tick s n + s.period := by simp [tick, add_mul]

private theorem tick_le_succ (s : SamplingSpec) (n : ℕ) : tick s n ≤ tick s (n + 1) := by
  rw [tick_succ]
  linarith [s.period_pos]

private theorem tick_nonneg (s : SamplingSpec) (n : ℕ) : 0 ≤ tick s n :=
  mul_nonneg (Nat.cast_nonneg _) s.period_pos.le

private theorem mem_sample_interval (s : SamplingSpec) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, t ∈ Ico (tick s n) (tick s (n + 1)) := by
  refine ⟨⌊t / s.period⌋₊, (le_div_iff₀ s.period_pos).mp (Nat.floor_le (div_nonneg ht s.period_pos.le)), ?_⟩
  simpa only [tick, Nat.cast_add, Nat.cast_one] using
    (div_lt_iff₀ s.period_pos).mp (Nat.lt_floor_add_one (t / s.period))

private theorem sample_induction (s : SamplingSpec) (P : ℝ → Prop) (h₀ : P 0)
    (step : ∀ n, P (tick s n) → ∀ t ∈ Icc (tick s n) (tick s (n + 1)), P t) :
    ∀ t ≥ 0, P t := by
  have samples (n : ℕ) : P (tick s n) := by
    induction n with
    | zero => simpa [tick] using h₀
    | succ n ih => exact step n ih _ (right_mem_Icc.mpr (tick_le_succ s n))
  intro t ht
  obtain ⟨n, hn⟩ := mem_sample_interval s ht
  exact step n (samples n) t (Ico_subset_Icc_self hn)

private theorem sampleTime_on (s : SamplingSpec) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ico (tick s n) (tick s (n + 1))) : sampleTime s t = tick s n := by
  apply sampleTime_const_on_Ico s (n : ℤ) (by simpa [tick] using ht.1)
    (by simpa [tick] using ht.2)

private theorem segment_monotone {b c : ℝ} {g v : ℝ → ℝ}
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (v t) (Icc b c) t)
    (hv : ∀ t ∈ Ioo b c, 0 ≤ v t) : MonotoneOn g (Icc b c) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun t ht => (hg t ht).continuousWithinAt) (f' := v)
  · intro t ht
    exact (hg t (interior_subset ht)).mono interior_subset
  · simpa only [interior_Icc] using hv

theorem sampledDataCBF_zoh_interSample_invariance_proved :
    sampledDataCBF_zoh_interSample_invariance := by
  intro E U _ _ s f h D k x x₀ γ L M dh hD sol h₀ hγ hperiod hL hM hlip hspeed hsample
  obtain ⟨hinit, _, hseg⟩ := sol
  apply sample_induction s (fun t => 0 ≤ h (x t)) (hinit.symm ▸ h₀)
  intro n hstart
  let b := tick s n
  let c := tick s (n + 1)
  let u := k (x b)
  have hdx : ∀ t ∈ Icc b c, HasDerivWithinAt x (f (x t) u) (Icc b c) t := by
    simpa only [b, c, tick, Nat.cast_add, Nat.cast_one, u] using hseg n
  have disp := norm_image_sub_le_of_norm_deriv_le_segment' hdx (C := M) (by
    intro t ht
    have hs := hspeed t ((tick_nonneg s n).trans ht.1)
    simpa only [zohSampledFeedback, sampleTime_on s n ht] using hs)
  -- The sampled margin bounds the derivative below by a constant over this hold.
  let slope := γ * h (x b)
  have mono : MonotoneOn (fun t => h (x t) + slope * t) (Icc b c) := by
    apply segment_monotone (v := fun t => dh (x t) u + slope)
    · intro t ht
      exact ((hD _).comp_hasDerivWithinAt t (hdx t ht)).add
        (by simpa using ((hasDerivAt_id t).const_mul slope).hasDerivWithinAt)
    · intro t ht
      have hdist := disp t (Ioo_subset_Icc_self ht)
      have htime : t - b ≤ s.period := by
        have := ht.2.le
        dsimp only [c] at this
        rw [tick_succ] at this
        linarith
      have hvar := (abs_le.mp (hlip (x t) (x b) u)).1
      have hbound := mul_le_mul_of_nonneg_left
        (hdist.trans (mul_le_mul_of_nonneg_left htime hM)) hL
      have hs := hsample n
      change L * M * s.period ≤ dh (x b) u + slope at hs
      linarith only [hvar, hbound, hs, mul_assoc L M s.period]
  intro t ht
  have hm := mono (left_mem_Icc.mpr (tick_le_succ s n)) ht ht.1
  have htime : t - b ≤ s.period := by
    have := ht.2
    change t ≤ tick s (n + 1) at this
    rw [tick_succ] at this
    linarith
  have hfac : 0 ≤ 1 - γ * (t - b) :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left htime hγ.le).trans hperiod)
  change h (x b) + slope * b ≤ h (x t) + slope * t at hm
  dsimp only [slope] at hm
  change 0 ≤ h (x b) at hstart
  nlinarith only [hm, mul_nonneg hstart hfac]

private theorem barrier_on_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {D : E → E →L[ℝ] ℝ} {x v : ℝ → E} {γ b c : ℝ}
    (hD : ∀ z, HasFDerivAt h (D z) z)
    (hx : ∀ t ∈ Icc b c, HasDerivWithinAt x (v t) (Icc b c) t)
    (hr : ∀ t ∈ Ioo b c, 0 ≤ D (x t) (v t) + γ * h (x t))
    (hb : 0 ≤ h (x b)) : ∀ t ∈ Icc b c, 0 ≤ h (x t) := by
  have mono : MonotoneOn (fun t => Real.exp (γ * t) * h (x t)) (Icc b c) := by
    apply segment_monotone (v := fun t => Real.exp (γ * t) * (D (x t) (v t) + γ * h (x t)))
    · intro t ht
      have he : HasDerivAt (fun r => Real.exp (γ * r)) (Real.exp (γ * t) * γ) t := by
        simpa using ((hasDerivAt_id t).const_mul γ).exp
      apply (he.hasDerivWithinAt.mul ((hD _).comp_hasDerivWithinAt t (hx t ht))).congr_deriv
      dsimp
      ring
    · exact fun t ht => mul_nonneg (Real.exp_pos _).le (hr t ht)
  intro t ht
  have hm := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (Real.exp_pos _).le hb).trans hm) (Real.exp_pos _)

theorem sampledDataCBF_digital_assumptions_invariance_proved :
    sampledDataCBF_digital_assumptions_invariance := by
  intro E _ _ a f h D k x y x₀ γ Lx Lu K M T d ε R hD sol h₀ hmeas hhist _ hLx hLu hK hM
    hk hRx hRu hspeed hsample
  obtain ⟨hdT, hinit, _, hseg⟩ := sol
  change d ≤ T at hdT
  have hd : 0 ≤ d := a.actuationDelay.delay_nonneg
  have hT : 0 < T := a.sampling.period_pos
  let b := tick a.sampling
  let sw := fun n => b n + d
  let held := fun q => clampSat a.saturation (k (y q))
  have next (n : ℕ) : b (n + 1) = b n + T := tick_succ ..
  have hpre (n : ℕ) : ∀ t ∈ Icc (b n) (sw n),
      HasDerivWithinAt x (f (x t) (held (b n - T))) (Icc (b n) (sw n)) t := (hseg n).1
  have hpost (n : ℕ) : ∀ t ∈ Icc (sw n) (b (n + 1)),
      HasDerivWithinAt x (f (x t) (held (b n))) (Icc (sw n) (b (n + 1))) t := by
    simpa only [sw, b, tick, Nat.cast_add, Nat.cast_one, held, T, d] using (hseg n).2
  -- Each speed bound uses the applied input only up to the next switch.
  -- The segment mean value estimate then includes the right endpoint.
  have preDist (n : ℕ) := norm_image_sub_le_of_norm_deriv_le_segment' (hpre n) (C := M) (by
    intro t ht
    have hprev : sampleTime a.sampling (t - d) = b n - T := by
      have hi : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by norm_num
      have hj : ((((n : ℤ) - 1 + 1 : ℤ) : ℝ)) = n := by norm_num
      have hs := sampleTime_const_on_Ico a.sampling ((n : ℤ) - 1) (t := t - d)
      rw [hi, hj] at hs
      change t ∈ Ico ((n : ℝ) * T) ((n : ℝ) * T + d) at ht
      change sampleTime _ _ = (n : ℝ) * T - T
      rw [hs (by change ((n : ℝ) - 1) * T ≤ t - d; linarith [ht.1])
        (by change t - d < (n : ℝ) * T; linarith [ht.2])]
      ring
    have hs := hspeed t ((tick_nonneg _ n).trans ht.1)
    change ‖f (x t) (held (sampleTime a.sampling (t - d)))‖ ≤ M at hs
    rwa [hprev] at hs)
  have postDist (n : ℕ) := norm_image_sub_le_of_norm_deriv_le_segment' (hpost n) (C := M) (by
    intro t ht
    have hi : t - d ∈ Ico (b n) (b (n + 1)) := by
      have hl := ht.1
      change b n + d ≤ t at hl
      exact ⟨by linarith, by linarith [ht.2]⟩
    have hs := hspeed t ((tick_nonneg _ n).trans (by linarith [hi.1]))
    change ‖f (x t) (held (sampleTime a.sampling (t - d)))‖ ≤ M at hs
    rwa [sampleTime_on _ n hi] at hs)
  have displacement (n : ℕ) (t : ℝ) (ht : t ∈ Icc (b n) (b (n + 1))) :
      ‖x t - x (b n)‖ ≤ M * (t - b n) := by
    by_cases hs : t ≤ sw n
    · exact preDist n t ⟨ht.1, hs⟩
    · have h₁ := preDist n (sw n) (right_mem_Icc.mpr (by dsimp [sw]; linarith))
      have h₂ := postDist n t ⟨(not_le.mp hs).le, ht.2⟩
      linarith only [norm_sub_le_norm_sub_add_norm_sub (x t) (x (sw n)) (x (b n)), h₁, h₂]
  -- Compare the applied residual with the nominal residual at its source sample.
  have residual (n : ℕ) (q t : ℝ) (hm : ‖y q - x (b n)‖ ≤ ε)
      (hx : ‖x t - x (b n)‖ ≤ M * (T + d)) : 0 ≤ R (x t) (held q) := by
    let z := x (b n)
    let u := clampSat a.saturation (k z)
    have hu : |held q - u| ≤ K * ε :=
      ((clampSat_lipschitz_one _ _ _).trans (hk _ _)).trans (mul_le_mul_of_nonneg_left hm hK)
    have hx' := (abs_le.mp (hRx (x t) z (held q) (clampSat_mem ..))).1
    have hu' := (abs_le.mp (hRu z (held q) u (clampSat_mem ..) (clampSat_mem ..))).1
    have hs := hsample n
    change Lx * M * (T + d) + Lu * K * ε ≤ R z u at hs
    change ‖x t - z‖ ≤ M * (T + d) at hx
    linarith only [hx', hu', hs, mul_le_mul_of_nonneg_left hx hLx,
      mul_le_mul_of_nonneg_left hu hLu, mul_assoc Lx M (T + d), mul_assoc Lu K ε]
  apply sample_induction a.sampling (fun t => 0 ≤ h (x t)) (hinit.symm ▸ h₀)
  intro n hstart
  have pre : ∀ t ∈ Icc (b n) (sw n), 0 ≤ h (x t) := by
    apply barrier_on_segment hD (hpre n) (γ := γ) _ hstart
    intro t ht
    have hs := ht.2
    change t < b n + d at hs
    cases n with
    | zero =>
      have hz : b 0 = 0 := by simp [b, tick]
      apply residual 0 (b 0 - T) t
      · rw [hz, zero_sub, hinit]
        exact hhist (by linarith [ht.1])
      · exact (preDist 0 t (Ioo_subset_Icc_self ht)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hM)
    | succ j =>
      rw [next, add_sub_cancel_right]
      apply residual j (b j) t (hmeas _ (tick_nonneg _ j))
      have h₁ := displacement j (b (j + 1)) (right_mem_Icc.mpr (tick_le_succ _ j))
      have h₂ := preDist (j + 1) t (Ioo_subset_Icc_self ht)
      have htri := norm_sub_le_norm_sub_add_norm_sub (x t) (x (b (j + 1))) (x (b j))
      have hage : t - b j ≤ T + d := by rw [next] at hs; linarith
      linarith only [h₁, h₂, htri, mul_le_mul_of_nonneg_left hage hM]
  intro t ht
  by_cases hs : t ≤ sw n
  · exact pre t ⟨ht.1, hs⟩
  · apply barrier_on_segment hD (hpost n) (γ := γ) _ (pre _ (right_mem_Icc.mpr
        (by dsimp [sw]; linarith))) t ⟨(not_le.mp hs).le, ht.2⟩
    intro r hr
    have hl : b n ≤ r := by have := hr.1; change b n + d < r at this; linarith
    apply residual n (b n) r (hmeas _ (tick_nonneg _ n))
    apply (displacement n r ⟨hl, hr.2.le⟩).trans
    apply mul_le_mul_of_nonneg_left _ hM
    have := hr.2
    rw [next] at this
    linarith

theorem sampledDataCBF_critical_period_violation_proved :
    sampledDataCBF_critical_period_violation := by
  dsimp only [sampledDataCBF_critical_period_violation]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun z => by ring, by norm_num, hlog, ?_⟩
  intro s hT
  -- At sample n, the distance from 1 is (2 - exp T)^n.
  let curve := fun (n : ℕ) (t : ℝ) =>
    1 - (2 - Real.exp (t - tick s n)) * (2 - Real.exp s.period) ^ n
  let x := fun t => curve ⌊t / s.period⌋₊ t
  have hpiece (n : ℕ) : EqOn x (curve n) (Icc (tick s n) (tick s (n + 1))) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hn : ⌊t / s.period⌋₊ = n := by
        apply (Nat.floor_eq_iff (div_nonneg ((tick_nonneg s n).trans ht.1) s.period_pos.le)).mpr
        exact ⟨(le_div_iff₀ s.period_pos).mpr ht.1,
          (div_lt_iff₀ s.period_pos).mpr (by simpa [tick] using hlt)⟩
      simp only [x, hn]
    · have hn : ⌊tick s (n + 1) / s.period⌋₊ = n + 1 := by
        rw [tick, mul_div_cancel_right₀ _ s.period_pos.ne', Nat.floor_natCast]
      simp only [x, hn, curve, sub_self, Real.exp_zero, pow_succ]
      rw [tick_succ, add_sub_cancel_left]
      ring
  have hd (n : ℕ) (t : ℝ) :
      HasDerivAt (curve n) (Real.exp (t - tick s n) * (2 - Real.exp s.period) ^ n) t := by
    have he := ((hasDerivAt_id t).sub_const (tick s n)).exp
    simpa [curve] using (((he.const_sub 2).mul_const ((2 - Real.exp s.period) ^ n)).const_sub 1)
  have hcont (n : ℕ) : ContinuousOn x (Icc 0 (tick s n)) := by
    induction n with
    | zero => simp [tick]
    | succ n ih =>
      rw [← Icc_union_Icc_eq_Icc (tick_nonneg s n) (tick_le_succ s n)]
      apply ih.union_of_isClosed _ isClosed_Icc isClosed_Icc
      apply ContinuousOn.congr _ (hpiece n)
      exact fun t _ => (hd n t).continuousAt.continuousWithinAt
  have first (t : ℝ) (ht : t ∈ Icc 0 s.period) : x t = Real.exp t - 1 := by
    have he := hpiece 0 (by simpa [tick] using ht)
    simp only [curve, tick, Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one] at he
    linarith
  refine ⟨x, ⟨?_, ?_, ?_⟩, first, ?_, ?_⟩
  · rw [first 0 (left_mem_Icc.mpr s.period_pos.le), Real.exp_zero, sub_self]
  · intro t ht
    obtain ⟨n, hn⟩ := mem_sample_interval s ht
    exact (hcont (n + 1) t ⟨ht, hn.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hn.2)))
  · intro n
    change ∀ t ∈ Icc (tick s n) (((n : ℝ) + 1) * s.period), _
    rw [show ((n : ℝ) + 1) * s.period = tick s (n + 1) by simp [tick]]
    intro t ht
    apply ((hd n t).hasDerivWithinAt.congr_of_mem (hpiece n) ht).congr_deriv
    change _ = x t + (1 - 2 * x (tick s n))
    rw [hpiece n ht, hpiece n (left_mem_Icc.mpr (tick_le_succ s n))]
    simp only [curve, sub_self, Real.exp_zero]
    ring
  · rw [first _ ⟨hlog.le, hT.le⟩, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · let t := (Real.log 2 + s.period) / 2
    have ht : t ∈ Ioo 0 s.period := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    refine ⟨t, ht, ?_⟩
    rw [first t (Ioo_subset_Icc_self ht)]
    have he := Real.exp_lt_exp.mpr (show Real.log 2 < t by dsimp [t]; linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    linarith

end Papers.SampledDataCBF
