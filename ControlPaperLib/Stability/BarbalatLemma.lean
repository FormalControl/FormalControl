import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Barbalat's lemma and Lyapunov descent on the forward half-line -/

set_option autoImplicit false

namespace ControlPaperLib.Stability

open Filter Set MeasureTheory
open scoped Topology

variable {f f' F V d g : ℝ → ℝ} {L : ℝ}

-- A fixed-width secant slope tends to zero. At a mean-value point it bounds the
-- signal, and uniform continuity transfers this bound to the left endpoint.
private theorem tendsto_zero_of_abs_le_abs_deriv
    (hf : UniformContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt F (d t) t)
    (hbound : ∀ t > 0, |f t| ≤ |d t|) (hlim : Tendsto F atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hf (ε / 2) (half_pos hε)
  let w := δ / 2
  have hw : 0 < w := half_pos hδ
  have hslope : Tendsto (fun t => (F (t + w) - F t) / w) atTop (𝓝 0) := by
    have hshift := hlim.comp (tendsto_atTop_add_const_right atTop w tendsto_id)
    simpa only [Function.comp_def, id_eq, sub_self, zero_div] using
      (hshift.sub hlim).div_const w
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp hslope (ε / 2) (half_pos hε)] with t ht hs
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope F d (lt_add_of_pos_right t hw)
    (fun s h => (hd s (ht.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => hd s (ht.trans h.1))
  rw [add_sub_cancel_left] at heq
  have htc : dist t c < δ := by
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    exact (sub_lt_iff_lt_add'.mpr hc.2).trans (half_lt_self hδ)
  have hc₀ := ht.trans hc.1
  have hsmall : dist (f c) 0 < ε / 2 := by
    rw [Real.dist_eq, sub_zero] at hs ⊢
    rw [← heq] at hs
    exact (hbound c hc₀).trans_lt hs
  exact (dist_triangle (f t) (f c) 0).trans_lt
    (by simpa only [add_halves] using add_lt_add (hu t ht.le c hc₀.le htc) hsmall)

/-- Barbalat's lemma for a uniformly continuous signal with a convergent primitive. -/
theorem barbalat_of_tendsto_antiderivative
    (hf : UniformContinuousOn f (Ici 0))
    (hF : ∀ t ≥ 0, HasDerivWithinAt F (f t) (Ici 0) t)
    (hlim : Tendsto F atTop (𝓝 L)) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_abs_le_abs_deriv hf (d := f)
    (fun t ht => (hF t ht.le).hasDerivAt (Ici_mem_nhds ht)) (fun _ _ => le_rfl) hlim

/-- Barbalat's lemma for a convergent improper interval integral. -/
theorem barbalat_of_tendsto_integral
    (hf : UniformContinuousOn f (Ici 0))
    (hint : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (hlim : Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_of_abs_le_abs_deriv hf (d := f) ?_ (fun _ _ => le_rfl) hlim
  intro t ht
  have hc : ContinuousOn f (Ioi 0) := hf.continuousOn.mono Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right (hint t ht.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))

/-- A bounded forward derivative gives uniform continuity on the whole half-line. -/
theorem uniformContinuousOn_of_bounded_deriv
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hb : ∃ M, ∀ t ≥ 0, |f' t| ≤ M) : UniformContinuousOn f (Ici 0) := by
  obtain ⟨M, hM⟩ := hb
  have hM₀ := (abs_nonneg _).trans (hM 0 le_rfl)
  apply LipschitzOnWith.uniformContinuousOn (K := ⟨M, hM₀⟩)
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd
  intro t ht
  change ‖f' t‖ ≤ M
  exact (Real.norm_eq_abs _).trans_le (hM t ht)

/-- Bounded-derivative form of Barbalat's lemma for a convergent primitive. -/
theorem barbalat_of_bounded_deriv_of_tendsto_antiderivative
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hb : ∃ M, ∀ t ≥ 0, |f' t| ≤ M)
    (hF : ∀ t ≥ 0, HasDerivWithinAt F (f t) (Ici 0) t)
    (hlim : Tendsto F atTop (𝓝 L)) : Tendsto f atTop (𝓝 0) :=
  barbalat_of_tendsto_antiderivative (uniformContinuousOn_of_bounded_deriv hd hb) hF hlim

/-- Bounded derivatives also ensure integrability on every finite forward interval. -/
theorem barbalat_of_bounded_deriv_of_tendsto_integral
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hb : ∃ M, ∀ t ≥ 0, |f' t| ≤ M)
    (hlim : Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hf := uniformContinuousOn_of_bounded_deriv hd hb
  exact barbalat_of_tendsto_integral hf (fun _ ht =>
    (hf.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht) hlim

private theorem exists_limit_of_lyapunov_descent
    (hb : ∃ vMin, ∀ t ≥ 0, vMin ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hle : ∀ t ≥ 0, d t ≤ 0) : ∃ l, Tendsto V atTop (𝓝 l) := by
  obtain ⟨vMin, hmin⟩ := hb
  have ha : AntitoneOn V (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hle t (interior_subset ht))
  have hm : Antitone (fun t => V (max 0 t)) :=
    fun s t h => ha (le_max_left 0 s) (le_max_left 0 t) (max_le_max_left 0 h)
  have hlow : BddBelow (range (fun t => V (max 0 t))) := by
    refine ⟨vMin, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hmin _ (le_max_left _ _)
  refine ⟨_, (tendsto_atTop_ciInf hm hlow).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [max_eq_right ht]

/-- Uniformly continuous nonnegative dissipation vanishes along a lower-bounded
Lyapunov trajectory. The derivative itself need not be uniformly continuous. -/
theorem tendsto_zero_of_lyapunov_descent
    (hb : ∃ vMin, ∀ t ≥ 0, vMin ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hle : ∀ t ≥ 0, d t ≤ -g t) (hg : ∀ t ≥ 0, 0 ≤ g t)
    (hu : UniformContinuousOn g (Ici 0)) : Tendsto g atTop (𝓝 0) := by
  obtain ⟨_, hlim⟩ := exists_limit_of_lyapunov_descent hb hd
    (fun t ht => (hle t ht).trans (neg_nonpos.mpr (hg t ht)))
  refine tendsto_zero_of_abs_le_abs_deriv hu (d := d)
    (fun t ht => (hd t ht.le).hasDerivAt (Ici_mem_nhds ht)) ?_ hlim
  intro t ht
  simpa only [abs_neg] using abs_le_abs_of_nonpos (neg_nonpos.mpr (hg t ht.le)) (hle t ht.le)

/-- A uniformly continuous nonpositive derivative of a lower-bounded Lyapunov
trajectory converges to zero. -/
theorem tendsto_deriv_zero_of_lyapunov_descent
    (hb : ∃ vMin, ∀ t ≥ 0, vMin ≤ V t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hle : ∀ t ≥ 0, d t ≤ 0) (hu : UniformContinuousOn d (Ici 0)) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨_, hlim⟩ := exists_limit_of_lyapunov_descent hb hd hle
  exact barbalat_of_tendsto_antiderivative hu hd hlim

/-- Changing the value of `1 / (t + 1)` at zero breaks uniform continuity while
preserving both decay and logarithmic divergence of the integral. -/
theorem exists_tendsto_zero_with_divergent_integral :
    ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) ∧ ¬ UniformContinuousOn f (Ici 0) ∧
      (∀ t ≥ 0, IntervalIntegrable f volume 0 t) ∧
      Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) atTop atTop := by
  let r (t : ℝ) := (t + 1)⁻¹
  let u (t : ℝ) := if t = 0 then (0 : ℝ) else r t
  have heq : r =ᵐ[volume] u := by
    filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with t ht
    exact (ite_eq_right (show t ≠ 0 from ht)).symm
  have hc : ContinuousOn r (Ici 0) :=
    (continuousOn_id.add continuousOn_const).inv₀ fun _ ht =>
      (add_pos_of_nonneg_of_pos ht zero_lt_one).ne'
  have hi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable r volume 0 t :=
    (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  refine ⟨u, ?_, ?_, fun t ht => (hi t ht).congr_ae (ae_restrict_of_ae heq), ?_⟩
  · apply hshift.inv_tendsto_atTop.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (ite_eq_right ht.ne').symm
  · intro hu
    have hr : Tendsto u (𝓝[>] 0) (𝓝 (r 0)) := by
      apply ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_right (ne_of_gt ht)).symm
    have h := tendsto_nhds_unique hr
      ((hu.continuousOn 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    simp [r, u] at h
  · apply (Real.tendsto_log_atTop.comp hshift).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun y => Real.log (y + 1)) (r x) x := by
      rw [uIcc_of_le ht]
      intro x hx
      simpa [r] using ((hasDerivAt_id' x).add_const 1).log
        (add_pos_of_nonneg_of_pos hx.1 zero_lt_one).ne'
    rw [← intervalIntegral.integral_congr_ae (a := 0) (b := t)
      (heq.mono fun _ h _ => h), intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi t ht)]
    simp

/-- Unit spikes at the natural numbers have zero integral on every interval
but fail to decay. Thus the uniform continuity assumption cannot be dropped. -/
theorem exists_convergent_integral_without_decay :
    ∃ f : ℝ → ℝ, (∀ t ≥ 0, IntervalIntegrable f volume 0 t) ∧
      Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 0) ∧
      ¬ Tendsto f atTop (𝓝 0) ∧ ¬ UniformContinuousOn f (Ici 0) := by
  classical
  let S := range (fun n : ℕ => (n : ℝ))
  let u := S.indicator (fun _ => (1 : ℝ))
  have heq : u =ᵐ[volume] fun _ => 0 :=
    ((countable_range _).ae_notMem volume).mono fun _ ht => indicator_of_notMem ht _
  have hi : ∀ t ≥ 0, IntervalIntegrable u volume 0 t :=
    fun _ _ => intervalIntegrable_const.congr_ae (ae_restrict_of_ae heq.symm)
  have hlim : Tendsto (fun t => ∫ s in (0 : ℝ)..t, u s) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun t => by
      change 0 = ∫ s in (0 : ℝ)..t, u s
      rw [intervalIntegral.integral_congr_ae (heq.mono fun _ h _ => h)]
      simp
  have hnot : ¬ Tendsto u atTop (𝓝 0) := by
    intro h
    have hone : ∀ n : ℕ, u n = 1 := fun n => indicator_of_mem (mem_range_self n) _
    have hzero := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simp only [Function.comp_def, hone] at hzero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)
  exact ⟨u, hi, hlim, hnot, fun hu => hnot (barbalat_of_tendsto_integral hu hi hlim)⟩

end ControlPaperLib.Stability
