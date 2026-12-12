import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.Stability.BarbalatLemma
import ControlPaperLib.DigitalImplementation.Assumptions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Block

/-! # Stability for systems with a bounded history

The comparison estimates are stated along forward solutions. All time bounds
are uniform in the starting time and in the trajectory subject to the indicated
bounds. A constant discrete delay is used only for the matrix criterion.

Reference: Gu, Kharitonov and Chen, *Stability of Time-Delay Systems* (2003).
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open ControlPaperLib.Foundations Set Filter Matrix
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {h s t : ℝ}
  {u v w : ℝ → ℝ}

/-- The history with local time coordinate in `[-h, 0]`. -/
def historySeg (_h : ℝ) (x : ℝ → E) (t : ℝ) : ℝ → E := fun θ => x (t + θ)

/-- The maximum of a scalar signal in the current delay window. -/
def windowMax (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ θ : Icc (-h) 0, f (t + θ)

/-- Supremum norm on the history segment, including its right endpoint. -/
def historyNorm (h : ℝ) (x : ℝ → E) (t : ℝ) : ℝ :=
  windowMax h (fun r => ‖x r‖) t

private theorem window_bdd {f : ℝ → ℝ} (hf : ContinuousOn f (Ici (-h))) (ht : 0 ≤ t) :
    BddAbove (range fun θ : Icc (-h) 0 => f (t + θ)) := by
  have hc : Continuous (fun θ : Icc (-h) 0 => f (t + θ)) :=
    hf.comp_continuous (continuous_const.add continuous_subtype_val) fun θ =>
      show -h ≤ t + θ from θ.property.1.trans (le_add_of_nonneg_left ht)
  exact (isCompact_range hc).bddAbove

theorem le_windowMax {f : ℝ → ℝ} (hf : ContinuousOn f (Ici (-h))) (ht : 0 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Icc (-h) 0) : f (t + θ) ≤ windowMax h f t :=
  le_ciSup (window_bdd hf ht) ⟨θ, hθ⟩

theorem windowMax_le {f : ℝ → ℝ} {b : ℝ} (hh : 0 ≤ h)
    (hb : ∀ θ ∈ Icc (-h) 0, f (t + θ) ≤ b) : windowMax h f t ≤ b := by
  let : Nonempty (Icc (-h) 0) := ⟨⟨0, neg_nonpos.mpr hh, le_rfl⟩⟩
  exact ciSup_le fun θ => hb θ θ.property

theorem norm_le_historyNorm (hh : 0 ≤ h) (hx : ContinuousOn x (Ici (-h))) (ht : 0 ≤ t) :
    ‖x t‖ ≤ historyNorm h x t := by
  simpa only [add_zero, historyNorm] using
    le_windowMax hx.norm ht (θ := 0) ⟨neg_nonpos.mpr hh, le_rfl⟩

theorem historyNorm_eq_iSup (hh : 0 ≤ h) (hx : ContinuousOn x (Ici (-h))) (ht : 0 ≤ t) :
    historyNorm h x t = ⨆ θ ∈ Icc (-h) 0, ‖x (t + θ)‖ := by
  apply ciSup_subtype (window_bdd hx.norm ht)
  rw [Real.sSup_empty]
  exact (norm_nonneg _).trans (norm_le_historyNorm hh hx ht)

private theorem small_radius (hv : IsClassK v) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, v δ < b := by
  obtain ⟨d, hd, he⟩ := Metric.continuousWithinAt_iff.mp (hv.continuousOn 0 self_mem_Ici) b hb
  refine ⟨d / 2, half_pos hd, ?_⟩
  simpa [hv.zero_eq, Real.dist_eq, abs_of_nonneg (hv.nonneg (half_pos hd).le)] using
    he (half_pos hd).le (by simpa [Real.dist_eq, abs_of_pos hd] using half_lt_self hd)

private theorem norm_lt_of_energy (hu : IsClassK u) {ε : ℝ} (hε : 0 < ε)
    {z : E} (hl : u ‖z‖ < u ε) : ‖z‖ < ε :=
  lt_of_not_ge fun he => hl.not_ge (hu.strictMonoOn.monotoneOn hε.le (norm_nonneg _) he)

private theorem state_limit (hu : IsClassK u) {f : ℝ → ℝ}
    (hb : ∀ t ≥ 0, u ‖x t‖ ≤ f t) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), hf.eventually_lt_const (hu.pos hε)] with t ht hlt
  rw [dist_zero_right]
  exact norm_lt_of_energy hu hε ((hb t ht).trans_lt hlt)

private theorem uniform_stability (hu : IsClassK u) (hv : IsClassK v) (hh : 0 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → ContinuousOn x (Ici (-h)) →
      historyNorm h x s < δ → ∀ t ≥ s, u ‖x t‖ ≤ v (historyNorm h x s) → ‖x t‖ < ε := by
  obtain ⟨δ, hd, he⟩ := small_radius hv (hu.pos hε)
  refine ⟨δ, hd, fun x s hs hx hi t _ hb => norm_lt_of_energy hu hε ?_⟩
  have hn := (norm_nonneg _).trans (norm_le_historyNorm hh hx hs)
  exact hb.trans_lt ((hv.strictMonoOn hn hd.le hi).trans he)

private theorem radius_bound (hu : IsClassKInf u) (b : ℝ) : ∃ B > 0, b < u B :=
  ((eventually_gt_atTop (0 : ℝ)).and (hu.tendsto_atTop.eventually (eventually_gt_atTop b))).exists

private theorem descent_on {f d : ℝ → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (d t) (Ici 0) t)
    (hle : ∀ t ∈ Icc a b, d t ≤ -c) : f b + c * (b - a) ≤ f a := by
  have hs : Icc a b ⊆ Ici 0 := fun _ ht => ha.trans ht.1
  have hg (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r => f r + c * r) (d t + c * 1) (Icc a b) t :=
    ((hd t (hs ht)).mono hs).add ((hasDerivWithinAt_id t _).const_mul c)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hg t ht).continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).mono interior_subset)
    (fun t ht => by linarith only [hle t (interior_subset ht)])
  linarith only [hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

section Krasovskii

variable {V : (ℝ → E) → ℝ}

/-- The sandwich and dissipation inequalities restricted to the histories
of a solution. No differentiability on the space of histories is required. -/
structure KrasovskiiAlong (h : ℝ) (V : (ℝ → E) → ℝ) (u v w : ℝ → ℝ) (x : ℝ → E) : Prop where
  continuous : ContinuousOn x (Ici (-h))
  bounds : ∀ t ≥ 0, u ‖x t‖ ≤ V (historySeg h x t) ∧
    V (historySeg h x t) ≤ v (historyNorm h x t)
  descent : ∃ d : ℝ → ℝ, ∀ t ≥ 0,
    HasDerivWithinAt (fun r => V (historySeg h x r)) (d t) (Ici 0) t ∧ d t ≤ -w ‖x t‖

theorem KrasovskiiAlong.antitone (hx : KrasovskiiAlong h V u v w x) (hw : IsClassK w) :
    AntitoneOn (fun t => V (historySeg h x t)) (Ici 0) := by
  obtain ⟨d, hd⟩ := hx.descent
  intro s hs t _ hst
  simpa only [zero_mul, add_zero] using descent_on (c := 0) hs hst
    (fun r hr => (hd r hr).1) (fun r hr => (hd r (le_trans hs hr.1)).2.trans
      (neg_le_neg (hw.nonneg (norm_nonneg _))))

private theorem KrasovskiiAlong.estimate (hx : KrasovskiiAlong h V u v w x) (hw : IsClassK w)
    (hs : 0 ≤ s) (hst : s ≤ t) : u ‖x t‖ ≤ v (historyNorm h x s) :=
  (hx.bounds t (hs.trans hst)).1.trans
    ((hx.antitone hw hs (hs.trans hst) hst).trans (hx.bounds s hs).2)

/-- Stability with one radius for every solution and every forward start time. -/
theorem krasovskii_uniform_stability (hh : 0 ≤ h) (hu : IsClassK u) (hv : IsClassK v)
    (hw : IsClassK w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → KrasovskiiAlong h V u v w x →
      historyNorm h x s < δ → ∀ t ≥ s, ‖x t‖ < ε := by
  obtain ⟨δ, hd, he⟩ := uniform_stability (E := E) hu hv hh hε
  exact ⟨δ, hd, fun x s hs hx hi t ht => he x s hs hx.continuous hi t ht (hx.estimate hw hs ht)⟩

/-- A radially unbounded lower comparison gives a common bound on every
bounded set of initial histories. -/
theorem krasovskii_uniform_boundedness (hh : 0 ≤ h) (hu : IsClassKInf u) (hv : IsClassK v)
    (hw : IsClassK w) (R : ℝ) :
    ∃ B > 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → KrasovskiiAlong h V u v w x →
      historyNorm h x s ≤ R → ∀ t ≥ s, ‖x t‖ < B := by
  obtain ⟨B, hB, hb⟩ := radius_bound hu (v R)
  refine ⟨B, hB, fun x s hs hx hi t ht => norm_lt_of_energy hu.toIsClassK hB ?_⟩
  have hn := (norm_nonneg _).trans (norm_le_historyNorm hh hx.continuous hs)
  exact (hx.estimate hw hs ht).trans_lt
    ((hv.strictMonoOn.monotoneOn hn (hn.trans hi) hi).trans_lt hb)

variable [NormedSpace ℝ E] {K : ℝ}

/-- A bound on the forward velocity, including the right derivative at zero. -/
def VelocityBound (x : ℝ → E) (K : ℝ) : Prop :=
  ∃ dx : ℝ → E, ∀ t ≥ 0, HasDerivWithinAt x (dx t) (Ici 0) t ∧ ‖dx t‖ ≤ K

/-- Barbalat's lemma applied to the dissipation, not to the time derivative
of the storage functional. -/
theorem krasovskii_tendsto (hh : 0 ≤ h) (hu : IsClassKInf u) (hv : IsClassK v)
    (hw : IsClassK w) (hx : KrasovskiiAlong h V u v w x) (hk : VelocityBound x K) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := krasovskii_uniform_boundedness (V := V) hh hu hv hw (historyNorm h x 0)
  obtain ⟨dx, hd⟩ := hk
  have hK := (norm_nonneg _).trans (hd 0 le_rfl).2
  have hl : LipschitzOnWith ⟨K, hK⟩ x (Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2)
  have hwc := (isCompact_Icc (a := 0) (b := B)).uniformContinuousOn_of_continuous
    (hw.continuousOn.mono Icc_subset_Ici_self)
  have hc : UniformContinuousOn (fun t => w ‖x t‖) (Ici 0) :=
    hwc.comp (uniformContinuous_norm.comp_uniformContinuousOn hl.uniformContinuousOn)
      fun t ht => ⟨norm_nonneg _, (hb x 0 le_rfl hx le_rfl t ht).le⟩
  obtain ⟨d, hder⟩ := hx.descent
  exact state_limit hw (fun _ _ => le_rfl) (ControlPaperLib.Stability.tendsto_zero_of_lyapunov_descent
    ⟨0, fun t ht => (hu.toIsClassK.nonneg (norm_nonneg _)).trans (hx.bounds t ht).1⟩
    (fun t ht => (hder t ht).1) (fun t ht => (hder t ht).2)
    (fun _ _ => hw.nonneg (norm_nonneg _)) hc)


end Krasovskii

-- Above a fixed positive threshold each step lowers the common upper bound.
-- The number of steps depends only on the initial bound and the decrement.
private theorem finite_steps {f : ℝ → ℝ} {D m b B : ℝ} {N : ℕ}
    (hs : 0 ≤ s) (hD : 0 ≤ D) (hb : 0 < b) (hN : B < N * m)
    (hstart : ∀ r ≥ s, f r ≤ B)
    (hstep : ∀ a ≥ 0, ∀ C : ℝ, (∀ r ≥ a, b ≤ f r → f r ≤ C) →
      ∀ t ≥ a + D, b ≤ f t → f t ≤ C - m)
    (ht : s + N * D ≤ t) : f t < b := by
  have levels (n : ℕ) : ∀ r ≥ s + n * D, b ≤ f r → f r ≤ B - n * m := by
    induction n with
    | zero => simpa using fun r hr (_ : b ≤ f r) => hstart r hr
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, ← add_assoc, ← sub_sub]
      exact hstep _ (add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hD)) _ ih
  exact lt_of_not_ge fun he => by linarith only [levels N t ht he, hb, hN, he]

section UniformAttraction

variable [NormedSpace ℝ E] {V : (ℝ → E) → ℝ} {K δ τ : ℝ}

-- A large state somewhere in the first window forces a whole interval
-- of dissipation, even if that point is at the very end of the window.
private theorem krasovskii_drop (hh : 0 ≤ h) (hv : IsClassK v) (hw : IsClassK w)
    (hx : KrasovskiiAlong h V u v w x) (hk : VelocityBound x K)
    (hd : 0 < δ) (hτ : 0 < τ) (hsize : K * τ ≤ δ / 2)
    (hs : 0 ≤ s) (ht : s + (h + τ) ≤ t) (hlarge : v δ < V (historySeg h x t)) :
    V (historySeg h x t) + w (δ / 2) * τ ≤ V (historySeg h x s) := by
  have hm := hx.antitone hw
  have hsh := add_nonneg hs hh
  have hhigh : ∃ θ ∈ Icc (-h) 0, δ < ‖x (s + h + θ)‖ := by
    by_contra! hsmall
    have hmax : historyNorm h x (s + h) ≤ δ := windowMax_le hh hsmall
    have hnn := (norm_nonneg _).trans (norm_le_historyNorm hh hx.continuous hsh)
    have hst : s + h ≤ t := by linarith
    exact hlarge.not_ge ((hm hsh (hsh.trans hst) hst).trans
      ((hx.bounds _ hsh).2.trans (hv.strictMonoOn.monotoneOn hnn hd.le hmax)))
  obtain ⟨θ, ⟨hl, hr⟩, hθ⟩ := hhigh
  let a := s + h + θ
  have hsa : s ≤ a := by dsimp [a]; linarith
  have hat : a + τ ≤ t := by dsimp [a]; linarith
  have ha := hs.trans hsa
  have haτ := add_nonneg ha hτ.le
  obtain ⟨dx, hdx⟩ := hk
  obtain ⟨d, hder⟩ := hx.descent
  have hlow (r : ℝ) (hr : r ∈ Icc a (a + τ)) : δ / 2 ≤ ‖x r‖ := by
    have hK := (norm_nonneg _).trans (hdx 0 le_rfl).2
    have he := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hdx z hz).1) (fun z hz => (hdx z hz).2) (ha.trans hr.1) ha
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.1)] at he
    have hdist := he.trans (mul_le_mul_of_nonneg_left (show -(a - r) ≤ τ by linarith [hr.2]) hK)
    change δ < ‖x a‖ at hθ
    linarith only [norm_le_norm_sub_add (x a) (x r), hθ, hdist, hsize]
  have drop := descent_on (c := w (δ / 2)) ha (le_add_of_nonneg_right hτ.le)
    (fun r h => (hder r h).1) (fun r hr => (hder r (ha.trans hr.1)).2.trans
      (neg_le_neg (hw.strictMonoOn.monotoneOn (half_pos hd).le (norm_nonneg _) (hlow r hr))))
  rw [add_sub_cancel_left] at drop
  exact (add_le_add_left (hm haτ (haτ.trans hat) hat) _).trans (drop.trans (hm hs ha hsa))

/-- A uniform attraction time for the whole bounded family. Each step takes
`h + τ` and removes at least `w (δ / 2) * τ` while the target is missed. -/
theorem krasovskii_uniform_attraction (hh : 0 ≤ h) (hu : IsClassKInf u) (hv : IsClassK v)
    (hw : IsClassK w) {ε : ℝ} (hε : 0 < ε) (R : ℝ) (hK : 0 ≤ K) :
    ∃ T ≥ 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → KrasovskiiAlong h V u v w x →
      VelocityBound x K → historyNorm h x s ≤ R → ∀ t ≥ s + T, ‖x t‖ < ε := by
  have hb := hu.toIsClassK.pos hε
  obtain ⟨δ, hd, he⟩ := small_radius hv hb
  let τ := (δ / 2) / (K + 1)
  have hτ : 0 < τ := div_pos (half_pos hd) (by positivity)
  have hsize : K * τ ≤ δ / 2 := by
    calc
      _ ≤ (K + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
      _ = δ / 2 := mul_div_cancel₀ _ (by positivity)
  let m := w (δ / 2) * τ
  have hm : 0 < m := mul_pos (hw.pos (half_pos hd)) hτ
  obtain ⟨N, hN⟩ := exists_nat_gt (v R / m)
  have hD := add_nonneg hh hτ.le
  have hT := mul_nonneg (Nat.cast_nonneg N) hD
  refine ⟨N * (h + τ), hT, fun x s hs hx hk hi t ht => norm_lt_of_energy hu.toIsClassK hε ?_⟩
  have hn := (norm_nonneg _).trans (norm_le_historyNorm hh hx.continuous hs)
  apply (hx.bounds t ((add_nonneg hs hT).trans ht)).1.trans_lt
  refine finite_steps (f := fun r => V (historySeg h x r)) hs hD hb ((div_lt_iff₀ hm).mp hN)
    (fun r hr => (hx.antitone hw hs (hs.trans hr) hr).trans
      ((hx.bounds s hs).2.trans (hv.strictMonoOn.monotoneOn hn (hn.trans hi) hi))) ?_ ht
  intro a ha C hC r hr hhigh
  have har := (le_add_of_nonneg_right hD).trans hr
  have hle := hx.antitone hw ha (ha.trans har) har
  exact le_sub_iff_add_le.mpr ((krasovskii_drop hh hv hw hx hk hd hτ hsize ha hr
    (he.trans_le hhigh)).trans (hC a le_rfl (hhigh.trans hle)))

end UniformAttraction


section Razumikhin

variable {q : ℝ} {V : E → ℝ}

-- The maximizer may be the right endpoint. The slope from the left still
-- bounds every two-sided derivative there.
private theorem tilted_max {f : ℝ → ℝ} {k : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn f (Icc s t)) (hlt : f s - k * s < f t - k * t) :
    ∃ r ∈ Ioc s t, (∀ z ∈ Icc s t, f z - k * z ≤ f r - k * r) ∧
      ∀ d, HasDerivAt f d r → k ≤ d := by
  let g (z : ℝ) := f z - k * z
  have hg : ContinuousOn g (Icc s t) := hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hg
  have hs : s < r := hr.1.lt_of_ne fun he => by
    subst r
    exact hlt.not_ge (hm (right_mem_Icc.mpr hst))
  refine ⟨r, ⟨hs, hr.2⟩, isMaxOn_iff.mp hm, fun d hd => ?_⟩
  have hder : HasDerivAt g (d - k * 1) r := hd.sub ((hasDerivAt_id' r).const_mul k)
  have hn : 0 ≤ d - k * 1 := by
    apply ge_of_tendsto (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE r))
    filter_upwards [Ioo_mem_nhdsLT hs] with z hz
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ⟨hz.1.le, hz.2.le.trans hr.2⟩))
      (sub_nonpos.mpr hz.2.le)
  simpa using sub_nonneg.mp hn

/-- The weak Razumikhin condition alone makes the sliding maximum
nonincreasing. The derivative is needed only at current window maxima. -/
theorem razumikhin_window_antitone {f : ℝ → ℝ} (hh : 0 ≤ h) (hc : ContinuousOn f (Ici (-h)))
    (hd : ∀ r > 0, (∀ θ ∈ Icc (-h) 0, f (r + θ) ≤ f r) →
      ∃ d, HasDerivAt f d r ∧ d ≤ 0) : AntitoneOn (windowMax h f) (Ici 0) := by
  intro s hs t _ hst
  have old (z : ℝ) (hl : s - h ≤ z) (hr : z ≤ s) : f z ≤ windowMax h f s := by
    simpa only [add_sub_cancel] using
      le_windowMax hc hs (θ := z - s) ⟨by linarith, by linarith⟩
  have future (b : ℝ) (hb : s < b) : f b ≤ windowMax h f s := by
    by_contra! hbig
    obtain ⟨k, hk, hk'⟩ := exists_between
      (div_pos (sub_pos.mpr hbig) (sub_pos.mpr hb))
    have htilt : windowMax h f s - k * s < f b - k * b := by
      linarith only [(lt_div_iff₀ (sub_pos.mpr hb)).mp hk']
    have hstart := old s (sub_le_self _ hh) le_rfl
    have hsub : Icc s b ⊆ Ici (-h) :=
      fun _ hz => (neg_nonpos.mpr hh).trans (le_trans hs hz.1)
    obtain ⟨r, hr, hm, hder⟩ := tilted_max (k := k) hb.le (hc.mono hsub)
      (by linarith only [hstart, htilt])
    have hgr : windowMax h f s ≤ f r := by
      linarith only [htilt, hm b (right_mem_Icc.mpr hb.le), mul_le_mul_of_nonneg_left hr.1.le hk.le]
    have hguard (θ : ℝ) (hθ : θ ∈ Icc (-h) 0) : f (r + θ) ≤ f r := by
      have hu := add_le_of_nonpos_right (a := r) hθ.2
      rcases le_total (r + θ) s with h | h
      · exact (old _ (by linarith [hθ.1, hr.1]) h).trans hgr
      · linarith only [hm _ ⟨h, hu.trans hr.2⟩, mul_le_mul_of_nonneg_left hu hk.le]
    obtain ⟨d, hd', hle⟩ := hd r (lt_of_le_of_lt hs hr.1) hguard
    exact hk.not_ge ((hder d hd').trans hle)
  apply windowMax_le hh
  intro θ hθ
  rcases le_or_gt (t + θ) s with h | h
  · exact old _ (by linarith [hθ.1]) h
  · exact future _ h

/-- A pointwise Lyapunov function along a trajectory. The case `q = 1`,
`w = 0` encodes the weak condition, with no strict decrease assumed. -/
structure RazumikhinAlong (h q : ℝ) (V : E → ℝ) (u v w : ℝ → ℝ) (x : ℝ → E) : Prop where
  continuous : ContinuousOn x (Ici (-h))
  energy : ContinuousOn (fun t => V (x t)) (Ici (-h))
  bounds : ∀ t ≥ -h, u ‖x t‖ ≤ V (x t) ∧ V (x t) ≤ v ‖x t‖
  descent : ∀ t > 0, (∀ θ ∈ Icc (-h) 0, V (x (t + θ)) ≤ q * V (x t)) →
    ∃ d, HasDerivAt (fun r => V (x r)) d t ∧ d ≤ -w ‖x t‖

private theorem RazumikhinAlong.estimate (hx : RazumikhinAlong h q V u v w x)
    (hh : 0 ≤ h) (hq : 1 ≤ q) (hu : IsClassK u) (hv : IsClassK v)
    (hw : ∀ r ≥ 0, 0 ≤ w r) (hs : 0 ≤ s) (hst : s ≤ t) :
    V (x t) ≤ v (historyNorm h x s) := by
  have hm : AntitoneOn (windowMax h (fun r => V (x r))) (Ici 0) := by
    apply razumikhin_window_antitone hh hx.energy
    intro r hr hmax
    have hn := (hu.nonneg (norm_nonneg _)).trans (hx.bounds r ((neg_nonpos.mpr hh).trans hr.le)).1
    obtain ⟨d, hd, hle⟩ := hx.descent r hr fun θ hθ =>
      (hmax θ hθ).trans (le_mul_of_one_le_left hn hq)
    exact ⟨d, hd, hle.trans (neg_nonpos.mpr (hw _ (norm_nonneg _)))⟩
  have ht := hs.trans hst
  have hc := le_windowMax hx.energy ht (θ := 0) ⟨neg_nonpos.mpr hh, le_rfl⟩
  rw [add_zero] at hc
  refine hc.trans ((hm hs ht hst).trans (windowMax_le hh ?_))
  intro θ hθ
  have hle : ‖x (s + θ)‖ ≤ historyNorm h x s := le_windowMax hx.continuous.norm hs hθ
  exact (hx.bounds _ (hθ.1.trans (le_add_of_nonneg_left hs))).2.trans
    (hv.strictMonoOn.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans hle) hle)

/-- Uniform stability, in particular under the weak Razumikhin condition. -/
theorem razumikhin_uniform_stability (hh : 0 ≤ h) (hq : 1 ≤ q)
    (hu : IsClassK u) (hv : IsClassK v) (hw : ∀ r ≥ 0, 0 ≤ w r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → RazumikhinAlong h q V u v w x →
      historyNorm h x s < δ → ∀ t ≥ s, ‖x t‖ < ε := by
  obtain ⟨δ, hd, he⟩ := uniform_stability (E := E) hu hv hh hε
  refine ⟨δ, hd, fun x s hs hx hi t ht => he x s hs hx.continuous hi t ht ?_⟩
  exact (hx.bounds t ((neg_nonpos.mpr hh).trans (hs.trans ht))).1.trans
    (hx.estimate hh hq hu hv hw hs ht)


-- A step lasts one unit of descent plus a full delay. If the new level
-- fails, a maximum with slope at least -m lies in the final unit interval.
-- Its whole history lies below the old level, so the strict guard fires.
private theorem razumikhin_step (hh : 0 ≤ h) (hq : 1 < q) (hv : IsClassK v) (hw : IsClassK w)
    (hx : RazumikhinAlong h q V u v w x) {a C b m δ : ℝ} (ha : 0 ≤ a)
    (hd : 0 < δ) (hsmall : v δ < b) (hm : 0 < m)
    (hgap : m ≤ (q - 1) * b) (hslope : m < w δ)
    (hC : ∀ r ≥ a, b ≤ V (x r) → V (x r) ≤ C)
    (ht : a + (h + 1) ≤ t) (hbig : b ≤ V (x t)) : V (x t) ≤ C - m := by
  by_contra! hfail
  have upper (r : ℝ) (hr : a ≤ r) : V (x r) ≤ C := by
    rcases le_total b (V (x r)) with h | h
    · exact hC r hr h
    · exact h.trans (hbig.trans (hC t (by linarith) hbig))
  have hsub : Icc (t - 1) t ⊆ Ici (-h) := fun z hz =>
    show -h ≤ z by linarith [hz.1]
  have hl : t - 1 ≤ t := sub_le_self t one_pos.le
  obtain ⟨r, hr, hmax, hder⟩ := tilted_max (k := -m) hl (hx.energy.mono hsub)
    (by linarith only [upper (t - 1) (by linarith), hfail])
  have hrt : V (x t) ≤ V (x r) := by
    linarith only [hmax t (right_mem_Icc.mpr hl), mul_le_mul_of_nonneg_left hr.2 hm.le]
  have hguard (θ : ℝ) (hθ : θ ∈ Icc (-h) 0) : V (x (r + θ)) ≤ q * V (x r) := by
    apply (upper (r + θ) (by linarith [hr.1, hθ.1])).trans
    have hmul := mul_le_mul_of_nonneg_left (hbig.trans hrt) (sub_nonneg.mpr hq.le)
    linarith only [hmul, hgap, hfail, hrt]
  have hr₀ : 0 < r := by linarith [hr.1]
  have hdle : δ ≤ ‖x r‖ := by
    by_contra! hlt
    have hle := (hx.bounds r ((neg_nonpos.mpr hh).trans hr₀.le)).2
    exact hsmall.not_ge (hbig.trans (hrt.trans (hle.trans
      (hv.strictMonoOn.monotoneOn (norm_nonneg _) hd.le hlt.le))))
  obtain ⟨d, hd', hle⟩ := hx.descent r hr₀ hguard
  linarith only [hder d hd', hle, hslope, hw.strictMonoOn.monotoneOn hd.le (norm_nonneg _) hdle]

/-- Uniform finite-time entry below any positive energy level, by a
staircase of height `min ((q - 1) * b) (w δ / 2)` and width `h + 1`. -/
theorem razumikhin_energy_attraction (hh : 0 ≤ h) (hq : 1 < q)
    (hu : IsClassK u) (hv : IsClassK v) (hw : IsClassK w) {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∃ T ≥ 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → RazumikhinAlong h q V u v w x →
      historyNorm h x s ≤ R → ∀ t ≥ s + T, V (x t) < b := by
  obtain ⟨δ, hd, he⟩ := small_radius hv hb
  let m := min ((q - 1) * b) (w δ / 2)
  have hm : 0 < m := lt_min (mul_pos (sub_pos.mpr hq) hb) (half_pos (hw.pos hd))
  obtain ⟨N, hN⟩ := exists_nat_gt (v R / m)
  have hD := add_nonneg hh one_pos.le
  refine ⟨N * (h + 1), mul_nonneg (Nat.cast_nonneg _) hD, fun x s hs hx hi t ht => ?_⟩
  have hn := (norm_nonneg _).trans (norm_le_historyNorm hh hx.continuous hs)
  refine finite_steps (f := fun r => V (x r)) hs hD hb ((div_lt_iff₀ hm).mp hN)
    (fun r hr => (hx.estimate hh hq.le hu hv (fun _ => hw.nonneg) hs hr).trans
      (hv.strictMonoOn.monotoneOn hn (hn.trans hi) hi)) ?_ ht
  exact fun _ ha _ hC _ hr => razumikhin_step hh hq hv hw hx ha hd he hm
    (min_le_left _ _) ((min_le_right _ _).trans_lt (half_lt_self (hw.pos hd))) hC hr

/-- Uniform attraction for bounded sets of histories, with no bound on
the velocity of the state. -/
theorem razumikhin_uniform_attraction (hh : 0 ≤ h) (hq : 1 < q)
    (hu : IsClassKInf u) (hv : IsClassK v) (hw : IsClassK w) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ T ≥ 0, ∀ (x : ℝ → E) (s : ℝ), 0 ≤ s → RazumikhinAlong h q V u v w x →
      historyNorm h x s ≤ R → ∀ t ≥ s + T, ‖x t‖ < ε := by
  obtain ⟨T, hT, he⟩ := razumikhin_energy_attraction (V := V) hh hq hu.toIsClassK hv hw
    (hu.toIsClassK.pos hε) R
  refine ⟨T, hT, fun x s hs hx hi t ht => norm_lt_of_energy hu.toIsClassK hε ?_⟩
  exact (hx.bounds t ((neg_nonpos.mpr hh).trans ((add_nonneg hs hT).trans ht))).1.trans_lt
    (he x s hs hx hi t ht)

/-- Strict Razumikhin descent implies convergence of both the energy and the state. -/
theorem razumikhin_tendsto (hh : 0 ≤ h) (hq : 1 < q)
    (hu : IsClassKInf u) (hv : IsClassK v) (hw : IsClassK w)
    (hx : RazumikhinAlong h q V u v w x) :
    Tendsto (fun t => V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  have hlo (t : ℝ) (ht : 0 ≤ t) := (hx.bounds t ((neg_nonpos.mpr hh).trans ht)).1
  have hlim : Tendsto (fun t => V (x t)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hb.trans_le ((hu.toIsClassK.nonneg (norm_nonneg _)).trans (hlo t ht))
    · intro b hb
      obtain ⟨T, _, he⟩ := razumikhin_energy_attraction (V := V) hh hq hu.toIsClassK hv hw hb
        (historyNorm h x 0)
      exact (eventually_ge_atTop (0 + T)).mono (he x 0 le_rfl hx le_rfl)
  exact ⟨hlim, state_limit hu.toIsClassK hlo hlim⟩

end Razumikhin


section LinearDelay

variable {ι : Type*} [Fintype ι]

private theorem continuous_quad (P : Matrix ι ι ℝ) :
    Continuous (fun z : ι → ℝ => z ⬝ᵥ (P *ᵥ z)) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private theorem quad_nonnegative {P : Matrix ι ι ℝ} (hp : P.PosDef) (z : ι → ℝ) :
    0 ≤ z ⬝ᵥ (P *ᵥ z) := by
  simpa only [star_trivial] using hp.posSemidef.dotProduct_mulVec_nonneg z

-- Work in the ambient Pi norm for comparison with historyNorm. The
-- Euclidean bound on the block form is derived separately below.
private theorem quad_bounds {P : Matrix ι ι ℝ} (hp : P.PosDef) :
    ∃ a > 0, ∃ b > 0, ∀ z : ι → ℝ,
      a * ‖z‖ ^ 2 ≤ z ⬝ᵥ (P *ᵥ z) ∧ z ⬝ᵥ (P *ᵥ z) ≤ b * ‖z‖ ^ 2 := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  let F (z : ι → ℝ) := z ⬝ᵥ (P *ᵥ z)
  have hpos (z : ι → ℝ) (hz : z ∈ S) : 0 < F z := by
    have hn : z ≠ 0 := by
      intro he
      have h := Metric.mem_sphere.mp hz
      simp [he] at h
    simpa only [F, star_trivial] using hp.dotProduct_mulVec_pos hn
  have hext : ∃ a > 0, ∃ b > 0, ∀ z ∈ S, a ≤ F z ∧ F z ≤ b := by
    by_cases hs : S.Nonempty
    · obtain ⟨x, hx, hl⟩ := (isCompact_sphere _ _).exists_isMinOn hs (continuous_quad P).continuousOn
      obtain ⟨y, hy, hu⟩ := (isCompact_sphere _ _).exists_isMaxOn hs (continuous_quad P).continuousOn
      exact ⟨F x, hpos x hx, F y, hpos y hy, fun _ hz => ⟨hl hz, hu hz⟩⟩
    · exact ⟨1, one_pos, 1, one_pos, fun z hz => (hs ⟨z, hz⟩).elim⟩
  obtain ⟨a, ha, b, hb, he⟩ := hext
  refine ⟨a, ha, b, hb, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hs : ‖z‖⁻¹ • z ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
      (norm_nonneg _), inv_mul_cancel₀ hn.ne']
  have heq : F (‖z‖⁻¹ • z) * ‖z‖ ^ 2 = F z := by
    simp only [F, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  exact ⟨(mul_le_mul_of_nonneg_right (he _ hs).1 (sq_nonneg _)).trans_eq heq,
    heq.ge.trans (mul_le_mul_of_nonneg_right (he _ hs).2 (sq_nonneg _))⟩

private theorem norm_sq_le_sum_sq (z : ι → ℝ) : ‖z‖ ^ 2 ≤ ∑ i, (z i) ^ 2 := by
  have hn : 0 ≤ ∑ i, (z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖z‖ ≤ Real.sqrt (∑ i, (z i) ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hn)

variable {n : ℕ} {A Ad P Q : Matrix (Fin n) (Fin n) ℝ}
  {x : ℝ → Fin n → ℝ} {d : ActuationDelaySpec}

/-- The delay-independent LMI matrix, with the present state first. -/
def delayBlock (A Ad P Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (Aᵀ * P + P * A + Q) (P * Ad) (Adᵀ * P) (-Q)

/-- The block form evaluated at the present and delayed states. -/
def delayBlockForm (A Ad P Q : Matrix (Fin n) (Fin n) ℝ) (z y : Fin n → ℝ) : ℝ :=
  (z ⊕ᵥ y) ⬝ᵥ (delayBlock A Ad P Q *ᵥ (z ⊕ᵥ y))

/-- Strict matrix negativity gives a uniform Euclidean dissipation margin,
including in dimension zero. No eigenvalue bound is an input. -/
theorem delayBlock_dissipation (hL : (-delayBlock A Ad P Q).PosDef) :
    ∃ ε > 0, ∀ z y : Fin n → ℝ, delayBlockForm A Ad P Q z y ≤
      -ε * ((∑ i, (z i) ^ 2) + ∑ i, (y i) ^ 2) := by
  obtain ⟨a, ha, _, _, hl⟩ := quad_bounds hL
  obtain ⟨_, _, b, hb, hu⟩ := quad_bounds
    (PosDef.one : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).PosDef)
  refine ⟨a / b, div_pos ha hb, fun z y => ?_⟩
  have h := (mul_le_mul_of_nonneg_left (hu (z ⊕ᵥ y)).2 (div_pos ha hb).le)
  rw [one_mulVec, sumElim_dotProduct_sumElim, ← mul_assoc, div_mul_cancel₀ _ hb.ne'] at h
  have hb' := h.trans (hl (z ⊕ᵥ y)).1
  rw [neg_mulVec, dotProduct_neg] at hb'
  rw [neg_mul]
  simpa only [dotProduct, pow_two, delayBlockForm, neg_neg] using neg_le_neg hb'

/-- Forward solution with arbitrary continuous history and a right
derivative at zero. The value of the trajectory before `-d.delay` is irrelevant. -/
structure IsLinearDelaySolution (A Ad : Matrix (Fin n) (Fin n) ℝ)
    (d : ActuationDelaySpec) (x : ℝ → Fin n → ℝ) : Prop where
  continuous : ContinuousOn x (Ici (-d.delay))
  dynamics : ∀ t ≥ 0, HasDerivWithinAt x
    (A *ᵥ x t + Ad *ᵥ delayedSignal d x t) (Ici 0) t

/-- The Lyapunov–Krasovskii functional in local history coordinates. -/
def delayFunctional (P Q : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (φ : ℝ → Fin n → ℝ) : ℝ :=
  φ 0 ⬝ᵥ (P *ᵥ φ 0) + ∫ θ in (-h)..0, φ θ ⬝ᵥ (Q *ᵥ φ θ)

/-- The exact moving-window representation along a trajectory. -/
theorem delayFunctional_historySeg :
    delayFunctional P Q h (historySeg h x t) =
      x t ⬝ᵥ (P *ᵥ x t) + ∫ r in (t - h)..t, x r ⬝ᵥ (Q *ᵥ x r) := by
  simp only [delayFunctional, historySeg, add_zero]
  rw [intervalIntegral.integral_comp_add_left (fun r => x r ⬝ᵥ (Q *ᵥ x r)) t, add_zero, sub_eq_add_neg]

private theorem block_identity (z y : Fin n → ℝ) :
    delayBlockForm A Ad P Q z y =
      (A *ᵥ z + Ad *ᵥ y) ⬝ᵥ (P *ᵥ z) + z ⬝ᵥ (P *ᵥ (A *ᵥ z + Ad *ᵥ y)) +
        (z ⬝ᵥ (Q *ᵥ z) - y ⬝ᵥ (Q *ᵥ y)) := by
  rw [delayBlockForm, delayBlock, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, dotProduct_add,
    neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    mulVec_add, add_dotProduct]
  rw [dotProduct_comm (P *ᵥ z) (A *ᵥ z), dotProduct_comm (P *ᵥ z) (Ad *ᵥ y)]
  ring

private theorem moving_integral_deriv {f : ℝ → ℝ} (hh : 0 ≤ h) (hf : ContinuousOn f (Ici (-h)))
    (ht : 0 ≤ t) : HasDerivWithinAt (fun r => ∫ u in (r - h)..r, f u)
      (f t - f (t - h)) (Ici 0) t := by
  let g (r : ℝ) := f (max (-h) r)
  have hg : Continuous g := hf.comp_continuous (continuous_const.max continuous_id)
    fun r => le_max_left (-h) r
  have hder (r : ℝ) : HasDerivAt (fun b => ∫ u in (0 : ℝ)..b, g u) (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hdiff := (hder t).fun_sub ((hder (t - h)).comp_sub_const t h)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (∫ u in (r - h)..r, f u) = (∫ u in (0 : ℝ)..r, g u) - ∫ u in (0 : ℝ)..(r - h), g u := by
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (sub_le_self _ hh)]
    intro u hu
    exact congrArg f (max_eq_right (show -h ≤ u by linarith [hu.1])).symm
  have hgt : g t = f t := congrArg f (max_eq_right ((neg_nonpos.mpr hh).trans ht))
  have hgh : g (t - h) = f (t - h) := congrArg f (max_eq_right (by linarith))
  rw [← hgt, ← hgh]
  exact hdiff.hasDerivWithinAt.congr he (he t ht)


-- Weight each sample by the time at which it leaves the window. Thus the
-- lower boundary term has the same exponential factor as the current state.
private def weightedEnergy (P Q : Matrix (Fin n) (Fin n) ℝ) (h α : ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.exp (α * t) * (x t ⬝ᵥ (P *ᵥ x t)) +
    ∫ r in (t - h)..t, Real.exp (α * (r + h)) * (x r ⬝ᵥ (Q *ᵥ x r))

private theorem weighted_zero :
    weightedEnergy P Q h 0 x t = delayFunctional P Q h (historySeg h x t) := by
  simp [weightedEnergy, delayFunctional_historySeg]

private theorem weighted_continuous (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hx : ContinuousOn x (Ici (-h))) :
    ContinuousOn (fun r => Real.exp (α * (r + h)) * (x r ⬝ᵥ (Q *ᵥ x r))) (Ici (-h)) :=
  (continuous_const.mul (continuous_id.add continuous_const)).rexp.continuousOn.mul
    ((continuous_quad Q).comp_continuousOn hx)

private theorem quad_deriv (P : Matrix (Fin n) (Fin n) ℝ) {z : Fin n → ℝ}
    (hx : HasDerivWithinAt x z (Ici 0) t) :
    HasDerivWithinAt (fun r => x r ⬝ᵥ (P *ᵥ x r))
      (z ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ z)) (Ici 0) t := by
  have hi := hasDerivWithinAt_pi.mp hx
  have hp (i : Fin n) : HasDerivWithinAt (fun r => (P *ᵥ x r) i) ((P *ᵥ z) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hp i)

private theorem weighted_deriv (P Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hx : IsLinearDelaySolution A Ad d x) (ht : 0 ≤ t) :
    HasDerivWithinAt (weightedEnergy P Q d.delay α x)
      (Real.exp (α * t) * (delayBlockForm A Ad P Q (x t) (delayedSignal d x t) +
        α * (x t ⬝ᵥ (P *ᵥ x t)) + (Real.exp (α * d.delay) - 1) * (x t ⬝ᵥ (Q *ᵥ x t))))
      (Ici 0) t := by
  have he : HasDerivAt (fun r => Real.exp (α * r)) (Real.exp (α * t) * α) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).exp
  have hi := moving_integral_deriv d.delay_nonneg (weighted_continuous Q α hx.continuous) ht
  unfold weightedEnergy
  convert (he.hasDerivWithinAt.fun_mul (quad_deriv P (hx.dynamics t ht))).fun_add hi using 1
  rw [block_identity, delayedSignal, sub_add_cancel, mul_add α t d.delay, Real.exp_add]
  ring

/-- The derivative of the unweighted functional is exactly the given block form. -/
theorem delayFunctional_hasDerivWithinAt (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsLinearDelaySolution A Ad d x) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => delayFunctional P Q d.delay (historySeg d.delay x r))
      (delayBlockForm A Ad P Q (x t) (delayedSignal d x t)) (Ici 0) t := by
  have he : weightedEnergy P Q d.delay 0 x =
      fun r => delayFunctional P Q d.delay (historySeg d.delay x r) :=
    funext fun _ => weighted_zero
  simpa [he] using weighted_deriv P Q 0 hx ht

private theorem weighted_bounds {a b c α : ℝ}
    (hP : ∀ z : Fin n → ℝ, a * ‖z‖ ^ 2 ≤ z ⬝ᵥ (P *ᵥ z) ∧ z ⬝ᵥ (P *ᵥ z) ≤ b * ‖z‖ ^ 2)
    (hb : 0 < b) (hc : 0 < c) (hQ : Q.PosDef)
    (hu : ∀ z : Fin n → ℝ, z ⬝ᵥ (Q *ᵥ z) ≤ c * ‖z‖ ^ 2)
    (hh : 0 ≤ h) (hα : 0 ≤ α) (hx : ContinuousOn x (Ici (-h))) (ht : 0 ≤ t) :
    Real.exp (α * t) * (a * ‖x t‖ ^ 2) ≤ weightedEnergy P Q h α x t ∧
      weightedEnergy P Q h α x t ≤ Real.exp (α * t) *
        ((b + h * Real.exp (α * h) * c) * historyNorm h x t ^ 2) := by
  let f (r : ℝ) := Real.exp (α * (r + h)) * (x r ⬝ᵥ (Q *ᵥ x r))
  let C := Real.exp (α * (t + h)) * (c * historyNorm h x t ^ 2)
  have ht' := sub_le_self t hh
  have hnn (r : ℝ) : 0 ≤ f r :=
    mul_nonneg (Real.exp_pos _).le (quad_nonnegative hQ _)
  have hsub : Icc (t - h) t ⊆ Ici (-h) := fun r hr => show -h ≤ r by linarith [hr.1]
  have hi : IntervalIntegrable f MeasureTheory.volume (t - h) t :=
    ((weighted_continuous Q α hx).mono hsub).intervalIntegrable_of_Icc ht'
  have hf (r : ℝ) (hr : r ∈ Icc (t - h) t) : f r ≤ C := by
    have hx' : ‖x r‖ ≤ historyNorm h x t := by
      simpa only [add_sub_cancel, historyNorm] using
        le_windowMax hx.norm ht (θ := r - t) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_left hr.2 _) hα)) ((hu _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hc.le))
        (quad_nonnegative hQ _) (Real.exp_pos _).le
  have hub := intervalIntegral.integral_mono_on ht' hi
    (intervalIntegrable_const (c := C)) hf
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hub
  have hpt := (hP (x t)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_historyNorm hh hx ht) 2) hb.le)
  constructor
  · exact (mul_le_mul_of_nonneg_left (hP (x t)).1 (Real.exp_pos _).le).trans
      (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht' fun r _ => hnn r))
  · apply (add_le_add (mul_le_mul_of_nonneg_left hpt (Real.exp_pos (α * t)).le) hub).trans
    dsimp only [C]
    rw [mul_add α t h, Real.exp_add]
    exact le_of_eq (by ring)


private theorem quadratic_classKInf {a : ℝ} (ha : 0 < a) :
    IsClassKInf (fun r => a * r ^ 2) := by
  have hsq : IsClassKInf (fun r => r ^ 2) :=
    ⟨⟨by simp, (continuous_id.pow 2).continuousOn,
      fun _ hr _ _ hlt => pow_lt_pow_left₀ hlt hr (by decide)⟩, tendsto_pow_atTop (by decide)⟩
  exact (isClassKInf_linear ha).comp hsq

private theorem block_upper {ε : ℝ} (he : 0 < ε)
    (hl : ∀ z y : Fin n → ℝ, delayBlockForm A Ad P Q z y ≤
      -ε * ((∑ i, (z i) ^ 2) + ∑ i, (y i) ^ 2)) (z y : Fin n → ℝ) :
    delayBlockForm A Ad P Q z y ≤ -(ε * ‖z‖ ^ 2) := by
  rw [← neg_mul]
  exact (hl z y).trans (mul_le_mul_of_nonpos_left
    ((norm_sq_le_sum_sq z).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (neg_nonpos.mpr he.le))

/-- The same two positive definite matrices yield a Krasovskii certificate
for every nonnegative delay. Only the upper comparison depends on the delay. -/
theorem delay_lmi_krasovskii (hP : P.PosDef) (hQ : Q.PosDef)
    (hL : (-delayBlock A Ad P Q).PosDef) :
    ∃ a > 0, ∃ b > 0, ∃ c > 0, ∃ ε > 0, ∀ (d : ActuationDelaySpec) (x : ℝ → Fin n → ℝ),
      IsLinearDelaySolution A Ad d x →
      KrasovskiiAlong d.delay (delayFunctional P Q d.delay)
        (fun r => a * r ^ 2) (fun r => (b + d.delay * c) * r ^ 2) (fun r => ε * r ^ 2) x := by
  obtain ⟨a, ha, b, hb, hp⟩ := quad_bounds hP
  obtain ⟨_, _, c, hc, hq⟩ := quad_bounds hQ
  obtain ⟨ε, he, hl⟩ := delayBlock_dissipation hL
  refine ⟨a, ha, b, hb, c, hc, ε, he, fun d x hx => ⟨hx.continuous, ?_, ?_⟩⟩
  · intro t ht
    simpa [weighted_zero] using weighted_bounds hp hb hc hQ (fun z => (hq z).2)
      d.delay_nonneg (le_refl (0 : ℝ)) hx.continuous ht
  · exact ⟨fun t => delayBlockForm A Ad P Q (x t) (delayedSignal d x t), fun _ ht =>
      ⟨delayFunctional_hasDerivWithinAt P Q hx ht, block_upper he hl _ _⟩⟩

private theorem linear_velocity_bound {B : ℝ} (hx : IsLinearDelaySolution A Ad d x)
    (hb : ∀ t ≥ 0, ‖x t‖ < B) : ∃ K, VelocityBound x K := by
  let L := A.mulVecLin.toContinuousLinearMap
  let D := Ad.mulVecLin.toContinuousLinearMap
  refine ⟨‖L‖ * B + ‖D‖ * max B (historyNorm d.delay x 0),
    fun t => A *ᵥ x t + Ad *ᵥ delayedSignal d x t, fun t ht => ⟨hx.dynamics t ht, ?_⟩⟩
  have hd : ‖delayedSignal d x t‖ ≤ max B (historyNorm d.delay x 0) := by
    unfold delayedSignal
    rcases le_total 0 (t - d.delay) with h | h
    · exact le_max_of_le_left (hb _ h).le
    · apply le_max_of_le_right
      simpa only [zero_add, historyNorm] using le_windowMax hx.continuous.norm
        (le_refl (0 : ℝ)) (θ := t - d.delay) ⟨by linarith, h⟩
  exact (norm_add_le _ _).trans (add_le_add
    ((L.le_opNorm (x t)).trans (mul_le_mul_of_nonneg_left (hb t ht).le (norm_nonneg _)))
    ((D.le_opNorm (delayedSignal d x t)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))

/-- Delay-independent stability. The LMI is independent of the delay, while
the stability radius may depend on it. Boundedness supplies the velocity
bound used in the Krasovskii–Barbalat argument. -/
theorem delay_independent_stability (hP : P.PosDef) (hQ : Q.PosDef)
    (hL : (-delayBlock A Ad P Q).PosDef) (d : ActuationDelaySpec) :
    (∀ ε > 0, ∃ δ > 0, ∀ (x : ℝ → Fin n → ℝ) (s : ℝ), 0 ≤ s →
      IsLinearDelaySolution A Ad d x → historyNorm d.delay x s < δ → ∀ t ≥ s, ‖x t‖ < ε) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLinearDelaySolution A Ad d x → Tendsto x atTop (𝓝 0) := by
  obtain ⟨a, ha, b, hb, c, hc, e, he, hcert⟩ := delay_lmi_krasovskii hP hQ hL
  have hu := quadratic_classKInf ha
  have hv := (quadratic_classKInf
    (add_pos_of_pos_of_nonneg hb (mul_nonneg d.delay_nonneg hc.le))).toIsClassK
  have hw := (quadratic_classKInf he).toIsClassK
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hstab⟩ := krasovskii_uniform_stability (V := delayFunctional P Q d.delay)
      d.delay_nonneg hu.toIsClassK hv hw hε
    exact ⟨δ, hδ, fun x s hs hx => hstab x s hs (hcert d x hx)⟩
  · intro x hx
    have h := hcert d x hx
    obtain ⟨B, _, hB⟩ := krasovskii_uniform_boundedness (V := delayFunctional P Q d.delay)
      d.delay_nonneg hu hv hw (historyNorm d.delay x 0)
    obtain ⟨K, hk⟩ := linear_velocity_bound hx (hB x 0 le_rfl h le_rfl)
    exact krasovskii_tendsto d.delay_nonneg hu hv hw h hk


/-- The derivative bound uses the sum of the squared Euclidean norms of
the current and delayed states. Its margin works for all delays. -/
theorem delayFunctional_dissipation (hL : (-delayBlock A Ad P Q).PosDef) :
    ∃ ε > 0, ∀ (d : ActuationDelaySpec) (x : ℝ → Fin n → ℝ),
      IsLinearDelaySolution A Ad d x → ∀ t ≥ 0,
      derivWithin (fun r => delayFunctional P Q d.delay (historySeg d.delay x r)) (Ici 0) t ≤
        -ε * ((∑ i, (x t i) ^ 2) + ∑ i, (x (t - d.delay) i) ^ 2) := by
  obtain ⟨ε, he, hl⟩ := delayBlock_dissipation hL
  refine ⟨ε, he, fun d x hx t ht => ?_⟩
  rw [(delayFunctional_hasDerivWithinAt P Q hx ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hl _ _

private theorem admissible_weight (b c h : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ α > 0, α * b + (Real.exp (α * h) - 1) * c < ε := by
  let f (α : ℝ) := α * b + (Real.exp (α * h) - 1) * c
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < ε := by simpa [f] using he
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), f α < ε :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const h0
  have hpos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α := self_mem_nhdsWithin
  exact (hpos.and hev).exists

private theorem weighted_nonpos {α ε b c : ℝ} (hα : 0 < α)
    (he : 0 < ε) (hh : 0 ≤ h) (hg : α * b + (Real.exp (α * h) - 1) * c < ε)
    (hp : ∀ z : Fin n → ℝ, z ⬝ᵥ (P *ᵥ z) ≤ b * ‖z‖ ^ 2)
    (hq : ∀ z : Fin n → ℝ, z ⬝ᵥ (Q *ᵥ z) ≤ c * ‖z‖ ^ 2)
    (hl : ∀ z y : Fin n → ℝ, delayBlockForm A Ad P Q z y ≤
      -ε * ((∑ i, (z i) ^ 2) + ∑ i, (y i) ^ 2)) (z y : Fin n → ℝ) :
    delayBlockForm A Ad P Q z y + α * (z ⬝ᵥ (P *ᵥ z)) +
      (Real.exp (α * h) - 1) * (z ⬝ᵥ (Q *ᵥ z)) ≤ 0 := by
  have hnn := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hα.le hh))
  linarith only [block_upper he hl z y, mul_le_mul_of_nonneg_left (hp z) hα.le,
    mul_le_mul_of_nonneg_left (hq z) hnn, mul_le_mul_of_nonneg_right hg.le (sq_nonneg ‖z‖)]

/-- Exponential decay for each fixed delay. Both constants are uniform over
all histories and all starting times. The exponent is for the squared Pi norm. -/
theorem delay_independent_exponential_decay (hP : P.PosDef) (hQ : Q.PosDef)
    (hL : (-delayBlock A Ad P Q).PosDef) (d : ActuationDelaySpec) :
    ∃ C > 0, ∃ α > 0, ∀ x : ℝ → Fin n → ℝ, IsLinearDelaySolution A Ad d x →
      ∀ s ≥ 0, ∀ t ≥ s, ‖x t‖ ^ 2 ≤
        C * Real.exp (-α * (t - s)) * historyNorm d.delay x s ^ 2 := by
  obtain ⟨a, ha, b, hb, hp⟩ := quad_bounds hP
  obtain ⟨_, _, c, hc, hq⟩ := quad_bounds hQ
  obtain ⟨ε, he, hl⟩ := delayBlock_dissipation hL
  obtain ⟨α, hα, hg⟩ := admissible_weight b c d.delay he
  let B := b + d.delay * Real.exp (α * d.delay) * c
  have hB : 0 < B := add_pos_of_pos_of_nonneg hb
    (mul_nonneg (mul_nonneg d.delay_nonneg (Real.exp_pos _).le) hc.le)
  refine ⟨B / a, div_pos hB ha, α, hα, fun x hx s hs t ht => ?_⟩
  have hdrop := descent_on (c := 0) hs ht (fun r hr => weighted_deriv P Q α hx hr)
    (fun r _ => by
      rw [neg_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (weighted_nonpos hα he d.delay_nonneg hg (fun z => (hp z).2) (fun z => (hq z).2) hl _ _))
  rw [zero_mul, add_zero] at hdrop
  have hbound := fun (r : ℝ) (hr : 0 ≤ r) => weighted_bounds hp hb hc hQ
    (fun z => (hq z).2) d.delay_nonneg hα.le hx.continuous hr
  have hle : Real.exp (α * t) * (a * ‖x t‖ ^ 2) ≤
      Real.exp (α * s) * (B * historyNorm d.delay x s ^ 2) :=
    (hbound t (hs.trans ht)).1.trans (hdrop.trans (hbound s hs).2)
  rw [show -α * (t - s) = α * s - α * t by ring, Real.exp_sub]
  calc
    _ ≤ (Real.exp (α * s) * (B * historyNorm d.delay x s ^ 2)) / (Real.exp (α * t) * a) :=
      (le_div_iff₀ (mul_pos (Real.exp_pos _) ha)).mpr
        (by rw [mul_comm, mul_assoc]; exact hle)
    _ = _ := by ring

end LinearDelay

end

end ControlPaperLib.DigitalImplementation

