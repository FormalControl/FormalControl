import Mathlib
import ControlPaperLib.Foundations.ContinuousDependence
import ControlPaperLib.Composition.NetworkSmallGain

/-! # Input-to-state stability for measurable inputs

Input bounds are essential bounds. Quantifying over all such bounds avoids real-valued
suprema of unbounded signals. Transient estimates use only the input up to the time
of observation. Solutions satisfy the differential equation almost everywhere.

The main results are `cascade_gas` (Sontag, 1989),
`isISS_iff_zero_gas_and_gain` (Sontag and Wang, 1996), and
`isISS_iff_smoothLyapunov` (Sontag and Wang, 1995). The smooth converse uses
finite-horizon value functions, positive convolution on each annulus, and
a series with summable derivative bounds at the origin.
-/

set_option autoImplicit false

namespace ControlPaperLib.Stability.ISS

open ControlPaperLib.Foundations ControlPaperLib.Composition
open Filter Set MeasureTheory Metric
open scoped Topology NNReal ContDiff

noncomputable section

variable {E U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [MeasurableSpace U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : E → U → E} {u : ℝ → U} {x : ℝ → E} {B t : ℝ}

def InputBound (u : ℝ → U) (B T : ℝ) : Prop :=
  ∀ᵐ s : ℝ, s ∈ Icc 0 T → ‖u s‖ ≤ B

def Admissible (u : ℝ → U) : Prop :=
  Measurable u ∧ ∀ T ≥ 0, ∃ B ≥ 0, InputBound u B T

/-- For locally bounded velocities the Carathéodory solution is Lipschitz on each
compact time interval. No pointwise derivative at a switching time is required. -/
def Solution (f : E → U → E) (u : ℝ → U) (x : ℝ → E) : Prop :=
  (∀ T ≥ 0, ∃ L, LipschitzOnWith L x (Icc 0 T)) ∧
  ∀ᵐ s : ℝ, 0 ≤ s → HasDerivAt x (f (x s) (u s)) s

def ForwardComplete (f : E → U → E) : Prop :=
  ∀ u, Admissible u → ∀ p, ∃ x, Solution f u x ∧ x 0 = p

def Estimate (f : E → U → E) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) : Prop :=
  ∀ u, Admissible u → ∀ x, Solution f u x → ∀ t ≥ 0, ∀ B ≥ 0, InputBound u B t →
    ‖x t‖ ≤ β ‖x 0‖ t + γ B

def IsISS (f : E → U → E) : Prop :=
  ForwardComplete f ∧ ∃ β γ, IsClassKL β ∧ IsClassK γ ∧ Estimate f β γ

/-- The boundedness clause prevents the real `limsup` of an unbounded function
from being interpreted as a finite gain. -/
def AsymptoticGain (f : E → U → E) : Prop :=
  ∃ γ, IsClassK γ ∧ ∀ u, Admissible u → ∀ x, Solution f u x → ∀ B ≥ 0,
    (∀ᵐ s : ℝ, 0 ≤ s → ‖u s‖ ≤ B) →
    IsBoundedUnder (· ≤ ·) atTop (fun t => ‖x t‖) ∧
    limsup (fun t => ‖x t‖) atTop ≤ γ B

def Autonomous (g : E → E) (x : ℝ → E) : Prop :=
  Solution (fun p (_ : ℝ) => g p) 0 x

/-- Existence, Lyapunov stability and global attraction for the autonomous system. -/
def GAS (g : E → E) : Prop :=
  (∀ p, ∃ x, Autonomous g x ∧ x 0 = p) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x, Autonomous g x → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
  ∀ x, Autonomous g x → Tendsto x atTop (𝓝 0)

/-- The differential is paired with the velocity by evaluation, so the state
space needs no choice of inner product. Here `∞` is smooth and `ω` is analytic. -/
def SmoothLyapunov (f : E → U → E) (V : E → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ ∃ α₁ α₂ α₃ χ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧
    IsClassKInf α₃ ∧ IsClassKInf χ ∧
    (∀ p, α₁ ‖p‖ ≤ V p ∧ V p ≤ α₂ ‖p‖) ∧
    ∀ p v, χ ‖v‖ ≤ ‖p‖ → fderiv ℝ V p (f p v) ≤ -α₃ ‖p‖

omit [NormedAddCommGroup U] [MeasurableSpace U] in
private theorem sol_cont (hx : Solution f u x) : ContinuousOn x (Ici 0) := by
  intro t ht
  obtain ⟨_, h⟩ := hx.1 (t + 1) (by linarith [show 0 ≤ t from ht])
  exact (h.continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))))

omit [NormedAddCommGroup U] [MeasurableSpace U] in
private theorem shift {a : ℝ} (ha : 0 ≤ a) (hx : Solution f u x) :
    Solution f (fun s => u (a + s)) (fun s => x (a + s)) := by
  constructor
  · intro T hT
    obtain ⟨L, hL⟩ := hx.1 _ (add_nonneg ha hT)
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun s hs r hr => ?_⟩
    simpa only [dist_add_left] using hL.dist_le_mul (a + s)
      ⟨add_nonneg ha hs.1, add_le_add_right hs.2 _⟩ (a + r)
      ⟨add_nonneg ha hr.1, add_le_add_right hr.2 _⟩
  · filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae hx.2]
      with s hs h
    exact (hs (add_nonneg ha h)).comp_const_add a s

private theorem zero_admissible : Admissible (0 : ℝ → U) :=
  ⟨measurable_const, fun _ _ => ⟨0, le_rfl, Eventually.of_forall fun _ _ => by simp⟩⟩

private theorem kl_zero {β : ℝ → ℝ → ℝ} (hb : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (β r) atTop (𝓝 0) := by
  rcases hr.eq_or_lt with e | h
  · subst r
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono
      fun t ht => (hb.zero_eq t ht).symm)
  · exact hb.tendsto_zero _ h

private theorem small {γ : ℝ → ℝ} (hg : IsClassK γ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r ≥ 0, r < δ → γ r < ε := by
  obtain ⟨δ, hd, h⟩ := Metric.continuousWithinAt_iff.mp (hg.continuousOn 0 (by simp)) ε he
  refine ⟨δ, hd, fun r hr hr' => ?_⟩
  simpa [hg.zero_eq, Real.dist_eq, abs_of_nonneg (hg.nonneg hr)] using
    h hr (by simpa [Real.dist_eq, abs_of_nonneg hr] using hr')

private theorem kl_bound {β : ℝ → ℝ → ℝ} (hb : IsClassKL β) {r : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) : β r t ≤ β r 0 := by
  rcases hr.eq_or_lt with e | h
  · rw [← e, hb.zero_eq t ht, hb.zero_eq 0 le_rfl]
  · exact hb.antitoneOn r h (le_refl (0 : ℝ)) ht ht

theorem IsISS.zero_gas_and_gain (h : IsISS f) :
    GAS (fun p => f p 0) ∧ AsymptoticGain f := by
  obtain ⟨hc, β, γ, hb, hg, he⟩ := h
  have hz (y) (hy : Autonomous (fun p => f p 0) y) (s) (hs : 0 ≤ s) :
      ‖y s‖ ≤ β ‖y 0‖ s := by
    simpa only [hg.zero_eq, add_zero] using he 0 zero_admissible y hy s hs 0 le_rfl
      (Eventually.of_forall fun _ _ => by simp)
  refine ⟨⟨hc 0 zero_admissible, ?_, ?_⟩, γ, hg, ?_⟩
  · intro ε hε
    obtain ⟨δ, hd, hd'⟩ := small (hb.classK 0 le_rfl) hε
    exact ⟨δ, hd, fun y hy h0 s hs => (hz y hy s hs).trans_lt
      ((kl_bound hb (norm_nonneg _) hs).trans_lt (hd' _ (norm_nonneg _) h0))⟩
  · intro y hy
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (kl_zero hb (norm_nonneg (y 0))).eventually_lt_const hε] with s hs hs'
    rw [dist_zero_right]
    exact (hz y hy s hs).trans_lt hs'
  · intro v hv y hy b hb' hv'
    have hlt (c) (hc' : γ b < c) : ∀ᶠ s in atTop, ‖y s‖ < c := by
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        (kl_zero hb (norm_nonneg (y 0))).eventually_lt_const (sub_pos.mpr hc')] with s hs hs'
      exact (he v hv y hy s hs b hb' (hv'.mono fun _ hu hmem => hu hmem.1)).trans_lt
        (lt_sub_iff_add_lt.mp hs')
    have hbd : IsBoundedUnder (· ≤ ·) atTop (fun s => ‖y s‖) :=
      ⟨_, (hlt _ (lt_add_one (γ b))).mono fun _ hs => hs.le⟩
    exact ⟨hbd, (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _
      (Eventually.of_forall fun _ => norm_nonneg _)) hbd).mpr hlt⟩

/-- The zero-input equilibrium condition follows from the estimate at zero. -/
theorem IsISS.equilibrium (h : IsISS f) : f 0 0 = 0 := by
  obtain ⟨hc, β, γ, hb, hg, he⟩ := h
  obtain ⟨y, hy, hy0⟩ := hc 0 zero_admissible 0
  have hz (s) (hs : 0 ≤ s) : y s = 0 := by
    have h := he _ zero_admissible _ hy s hs 0 le_rfl (Eventually.of_forall fun _ _ => by simp)
    rw [hy0, norm_zero, hb.zero_eq s hs, hg.zero_eq, add_zero] at h
    exact norm_le_zero_iff.mp h
  obtain ⟨s, hs, hder⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (0:ℝ) 1) ≠ 0 by simp) (ae_restrict_of_ae hy.2)
  have h0 : HasDerivAt y 0 s := (hasDerivAt_const s (0 : E)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hs.1) fun t ht => hz t (le_of_lt ht))
  have hv := (hder hs.1.le).unique h0
  rwa [hz s hs.1.le] at hv

section Cascade

variable [MeasurableSpace E] [BorelSpace E] {g : Z → E → Z} {h : E → E}

private theorem driven_input (hx : Autonomous h x) :
    Admissible (fun s => x (max 0 s)) := by
  have hc : Continuous (fun s => x (max 0 s)) :=
    (sol_cont hx).comp_continuous (continuous_const.max continuous_id)
      (fun s => le_max_left 0 s)
  refine ⟨hc.measurable, fun T _ => ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 0 M, le_max_left _ _, Eventually.of_forall fun s hs =>
    (hM s hs).trans (le_max_right _ _)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem split_cascade {y : ℝ → E × Z}
    (hy : Autonomous (fun p : E × Z => (h p.1, g p.2 p.1)) y) :
    Autonomous h (fun s => (y s).1) ∧
    Solution g (fun s => (y (max 0 s)).1) (fun s => (y s).2) := by
  refine ⟨⟨fun T hT => ?_, ?_⟩, fun T hT => ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hy.1 T hT
    exact ⟨_, LipschitzWith.prod_fst.comp_lipschitzOnWith hL⟩
  · filter_upwards [hy.2] with s hs hs'
    exact (ContinuousLinearMap.fst ℝ E Z).hasFDerivAt.comp_hasDerivAt s (hs hs')
  · obtain ⟨L, hL⟩ := hy.1 T hT
    exact ⟨_, LipschitzWith.prod_snd.comp_lipschitzOnWith hL⟩
  · filter_upwards [hy.2] with s hs hs'
    rw [max_eq_right hs']
    exact (ContinuousLinearMap.snd ℝ E Z).hasFDerivAt.comp_hasDerivAt s (hs hs')

/-- Sontag's cascade theorem. The input to the second subsystem is estimated on
a tail starting at a time when the first component is small. -/
theorem cascade_gas (hh : GAS h) (hg : IsISS g) :
    GAS (fun p : E × Z => (h p.1, g p.2 p.1)) := by
  obtain ⟨hc, β, γ, hb, hk, he⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨w, hw, hw0⟩ := hh.1 p.1
    obtain ⟨z, hz, hz0⟩ := hc _ (driven_input hw) p.2
    refine ⟨fun s => (w s, z s), ⟨fun T hT => ?_, ?_⟩, Prod.ext hw0 hz0⟩
    · obtain ⟨_, hL⟩ := hw.1 T hT
      obtain ⟨_, hK⟩ := hz.1 T hT
      exact ⟨_, hL.prodMk hK⟩
    · filter_upwards [hw.2, hz.2] with s hs hs' h0
      have hd := hs' h0
      rw [max_eq_right h0] at hd
      exact (hs h0).prodMk hd
  · intro ε hε
    obtain ⟨b, hb', hb''⟩ := small hk (half_pos hε)
    obtain ⟨d, hd, hd'⟩ := hh.2.1 (min ε (b / 2)) (lt_min hε (half_pos hb'))
    obtain ⟨e, he', he''⟩ := small (hb.classK 0 le_rfl) (half_pos hε)
    refine ⟨min d e, lt_min hd he', fun y hy hy0 s hs => ?_⟩
    obtain ⟨hw, hz⟩ := split_cascade hy
    rw [Prod.norm_def, lt_min_iff, max_lt_iff, max_lt_iff] at hy0
    have hw' := hd' _ hw hy0.1.1
    have hB : InputBound (fun v => (y (max 0 v)).1) (b / 2) s :=
      Eventually.of_forall fun _ _ => ((lt_min_iff.mp (hw' _ (le_max_left _ _))).2).le
    have h := he _ (driven_input hw) _ hz s hs _ (half_pos hb').le hB
    rw [Prod.norm_def, max_lt_iff]
    refine ⟨(lt_min_iff.mp (hw' _ hs)).1, h.trans_lt ?_⟩
    exact (add_lt_add ((kl_bound hb (norm_nonneg _) hs).trans_lt
      (he'' _ (norm_nonneg _) hy0.2.2)) (hb'' _ (half_pos hb').le (half_lt_self hb'))).trans_eq
      (add_halves ε)
  · intro y hy
    obtain ⟨hw, hz⟩ := split_cascade hy
    have hw' := hh.2.2 _ hw
    suffices Tendsto (fun s => (y s).2) atTop (𝓝 0) from hw'.prodMk_nhds this
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b, hb', hb''⟩ := small hk (half_pos hε)
    obtain ⟨a, ha'⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
      (Metric.tendsto_nhds.mp hw' _ (half_pos hb')))
    have ha := (ha' a le_rfl).1
    have hwA : Autonomous h (fun s => (y (a + s)).1) := shift ha hw
    have hzA : Solution g (fun s => (y (a + max 0 s)).1) (fun s => (y (a + s)).2) := by
      refine ⟨(shift ha hz).1, ?_⟩
      filter_upwards [(shift ha hz).2] with s hs hs'
      simpa only [max_eq_right hs', max_eq_right (add_nonneg ha hs')] using hs hs'
    have hl := (kl_zero hb (norm_nonneg (y (a + 0)).2)).comp
      (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
    filter_upwards [eventually_ge_atTop a, hl.eventually_lt_const (half_pos hε)] with s hs hs'
    have hB : InputBound (fun v => (y (a + max 0 v)).1) (b / 2) (s + -a) := by
      apply Eventually.of_forall
      intro v _
      simpa only [dist_zero_right] using (ha' _ (le_add_of_nonneg_right (le_max_left 0 v))).2.le
    have H := he _ (driven_input hwA) _ hzA _ (sub_nonneg.mpr hs) _ (half_pos hb').le hB
    rw [add_sub_cancel] at H
    rw [dist_zero_right]
    exact H.trans_lt ((add_lt_add hs' (hb'' _ (half_pos hb').le (half_lt_self hb'))).trans_eq
      (add_halves ε))

end Cascade

section Comparison

private theorem increment {v : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hd : ∀ᵐ s : ℝ, s ∈ Icc a b → deriv v s ≤ c) :
    v b - v a ≤ (b - a) * c := by
  have h := intervalIntegral.integral_mono_ae_restrict (g := fun _ => c) hab
    hv.intervalIntegrable_deriv intervalIntegrable_const
    ((ae_restrict_iff' measurableSet_Icc).mpr hd)
  rwa [hv.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at h

/-- A trajectory ending strictly above the threshold cannot have dipped below
its terminal value. Integrate only after the last level crossing. -/
private theorem no_dip {v : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hd : ∀ᵐ s : ℝ, s ∈ Icc a b → C ≤ v s → deriv v s ≤ 0)
    (he : C < v b) : ∀ s ∈ Icc a b, v b ≤ v s := by
  have hc := hv.continuousOn
  rw [uIcc_of_le hab] at hc
  intro s hs
  by_contra! hl
  let m := max C (v s)
  have hm : m < v b := max_lt he hl
  have hclosed := isClosed_Icc.isClosed_eq hc (continuousOn_const (c := m))
  have hk := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hs.2
    (hc.mono (Icc_subset_Icc hs.1 le_rfl)) (show m ∈ Icc (v s) (v b) from
      ⟨le_max_right _ _, hm.le⟩)
  obtain ⟨q, ⟨hq, hq'⟩, hmax⟩ := hk.exists_isMaxOn
    ⟨r, ⟨hs.1.trans hr.1, hr.2⟩, hr'⟩ continuousOn_id
  have hlow : ∀ w ∈ Icc q b, C ≤ v w := by
    intro w hw
    apply (le_max_left C (v s)).trans
    by_contra! hw'
    obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc hw.2
      (hc.mono (Icc_subset_Icc (hq.1.trans hw.1) le_rfl))
      (show m ∈ Icc (v w) (v b) from ⟨hw'.le, hm.le⟩)
    have hlq : l ≤ q := isMaxOn_iff.mp hmax l
      ⟨⟨hq.1.trans (hw.1.trans hl.1), hl.2⟩, hl'⟩
    exact hw'.ne ((congrArg v (hl.1.trans hlq |>.antisymm hw.1)).trans hq')
  have hsub := Icc_subset_Icc hq.1 (le_refl b)
  have h := increment hq.2 (hv.mono (by rwa [uIcc_of_le hq.2, uIcc_of_le hab]))
    (hd.mono fun w hw hw' => hw (hsub hw') (hlow w hw'))
  rw [mul_zero, hq'] at h
  exact hm.not_ge (sub_nonpos.mp h)

private theorem rational_kl {A D : ℝ → ℝ} (ha : IsClassK A) (hd : IsClassK D) :
    IsClassKL (fun r t => A (D r / (1 + t))) := by
  have hk (s : ℝ) (hs : 0 ≤ s) : IsClassK (fun r => D r / (1 + s)) :=
    ⟨by simp [hd.zero_eq], hd.continuousOn.div_const _,
      fun _ hr _ hr' h => div_lt_div_of_pos_right (hd.strictMonoOn hr hr' h) (by positivity)⟩
  refine ⟨fun s hs => ha.comp (hk s hs), ?_, ?_, fun s hs => (ha.comp (hk s hs)).zero_eq⟩
  · intro r hr a ha' b hb' hab
    exact ha.strictMonoOn.monotoneOn ((hk b hb').nonneg hr.le) ((hk a ha').nonneg hr.le)
      (div_le_div_of_nonneg_left (hd.nonneg hr.le) (add_pos_of_pos_of_nonneg one_pos ha')
        (add_le_add_right hab _))
  · intro r hr
    have ht : Tendsto (fun s => D r / (1 + s)) atTop (𝓝[≥] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 tendsto_id),
        (eventually_ge_atTop (0 : ℝ)).mono fun s hs => (hk s hs).nonneg hr.le⟩
    simpa only [ha.zero_eq, Function.comp_def] using
      (ha.continuousOn 0 (by simp)).tendsto.comp ht

private theorem inv_bound {A : ℝ → ℝ} (ha : IsClassKInf A) {r y : ℝ} (hr : 0 ≤ r)
    (h : A r ≤ y) : r ≤ gainInverse A y :=
  (gainInverse_apply ha hr).ge.trans ((gainInverse_classKInf ha).strictMonoOn.monotoneOn
    (ha.nonneg hr) ((ha.nonneg hr).trans h) h)

/-- Comparison using only the dissipation implication. The transient is obtained
by bounding `(1+t) α₃(α₂⁻¹(V(t)))` outside the input-dependent sublevel. -/
theorem SmoothLyapunov.estimate {V : E → ℝ} (h : SmoothLyapunov f V) :
    ∃ β γ, IsClassKL β ∧ IsClassKInf γ ∧ Estimate f β γ := by
  obtain ⟨hv, A, D, P, χ, ha, hd, hp, hk, hb, hf⟩ := h
  let Q := P ∘ gainInverse D
  have hq : IsClassKInf Q := hp.comp (gainInverse_classKInf hd)
  have hsum : IsClassK (fun r => D r + P r) :=
    ⟨by simp [hd.zero_eq, hp.zero_eq], hd.continuousOn.add hp.continuousOn,
      fun _ hr _ hs h => add_lt_add (hd.strictMonoOn hr hs h) (hp.strictMonoOn hr hs h)⟩
  have hi := gainInverse_classKInf ha
  have hβ := rational_kl (hi.comp (gainInverse_classKInf hq)).toIsClassK hsum
  have hγ := hi.comp (hd.comp hk)
  refine ⟨_, _, hβ, hγ, ?_⟩
  intro u _ x hx t ht b hb' hu
  let v := V ∘ x
  let C := D (χ b)
  have hvn (s : ℝ) : 0 ≤ v s := (ha.nonneg (norm_nonneg _)).trans (hb _).1
  have hvac : AbsolutelyContinuousOnInterval v 0 t := by
    obtain ⟨L, hL⟩ := hx.1 t ht
    rw [← uIcc_of_le ht] at hL
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_uIcc.image_of_continuousOn hL.continuousOn)
      (hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
    exact (hK.comp hL (mapsTo_image _ _)).absolutelyContinuousOnInterval
  have hdec : ∀ᵐ s : ℝ, s ∈ Icc 0 t → C ≤ v s → deriv v s ≤ -Q (v s) := by
    filter_upwards [hx.2, hu] with s hs hs' hst hC
    have hder : HasDerivAt v (fderiv ℝ V (x s) (f (x s) (u s))) s :=
      (hv.differentiable (by simp) (x s)).hasFDerivAt.comp_hasDerivAt s (hs hst.1)
    rw [hder.deriv]
    refine (hf _ _ ((hk.strictMonoOn.monotoneOn (norm_nonneg _) hb' (hs' hst)).trans
      ((hd.strictMonoOn.le_iff_le (hk.nonneg hb') (norm_nonneg _)).mp
        (hC.trans (hb _).2)))).trans (neg_le_neg ?_)
    apply hp.strictMonoOn.monotoneOn ((gainInverse_classKInf hd).nonneg (hvn s)) (norm_nonneg _)
    rw [← gainInverse_apply hd (norm_nonneg (x s))]
    exact (gainInverse_classKInf hd).strictMonoOn.monotoneOn (hvn s)
      (hd.nonneg (norm_nonneg _)) (hb _).2
  rcases le_or_gt (v t) C with h | h
  · exact (inv_bound ha (norm_nonneg _) ((hb _).1.trans h)).trans
      (le_add_of_nonneg_left ((hβ.classK t ht).nonneg (norm_nonneg _)))
  have hmin := no_dip ht hvac (hdec.mono fun s hs hst hc =>
    (hs hst hc).trans (neg_nonpos.mpr (hq.nonneg (hvn s)))) h
  have hl := increment ht hvac (c := -Q (v t)) (hdec.mono fun s hs hst =>
    (hs hst (h.le.trans (hmin s hst))).trans (neg_le_neg
      (hq.strictMonoOn.monotoneOn (hvn t) (hvn s) (hmin s hst))))
  have h0 : v 0 ≤ D ‖x 0‖ := (hb _).2
  have hm := hq.strictMonoOn.monotoneOn (hvn t) (hd.nonneg (norm_nonneg _))
    ((hmin 0 ⟨le_rfl, ht⟩).trans h0)
  change Q (v t) ≤ P (gainInverse D (D ‖x 0‖)) at hm
  rw [gainInverse_apply hd (norm_nonneg _)] at hm
  have hr : Q (v t) ≤ (D ‖x 0‖ + P ‖x 0‖) / (1 + t) := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + t)).mpr
    linarith only [hl, h0, hm, hvn t]
  exact (inv_bound ha (norm_nonneg _) ((hb _).1.trans (inv_bound hq (hvn t) hr))).trans
    (le_add_of_nonneg_right (hγ.nonneg hb'))

theorem SmoothLyapunov.isISS {V : E → ℝ} (h : SmoothLyapunov f V)
    (hc : ForwardComplete f) : IsISS f := by
  obtain ⟨β, γ, hb, hg, he⟩ := h.estimate
  exact ⟨hc, β, γ, hb, hg.toIsClassK, he⟩

end Comparison


section Dependence

private theorem vector_increment {a b c : ℝ} {v : ℝ → E} (hab : a ≤ b) (hc : 0 ≤ c)
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ s : ℝ, s ∈ Icc a b → HasDerivAt x (v s) s ∧ ‖v s‖ ≤ c) :
    ‖x b - x a‖ ≤ (b - a) * c := by
  by_cases hz : ‖x b - x a‖ = 0
  · rw [hz]
    exact mul_nonneg (sub_nonneg.mpr hab) hc
  obtain ⟨l, hl, hl'⟩ := exists_dual_vector ℝ _ hz
  have h := increment hab (l.lipschitzWith.comp_absolutelyContinuousOnInterval hx) (c := c)
    (hd.mono fun s hs hst => by
      obtain ⟨h, h'⟩ := hs hst
      rw [(l.hasFDerivAt.comp_hasDerivAt s h).deriv]
      exact (le_abs_self _).trans ((l.le_opNorm _).trans (by simpa [hl] using h')))
  simpa only [Function.comp_apply, ← map_sub, hl', RCLike.ofReal_real_eq_id, id_eq] using h

omit [NormedAddCommGroup U] [MeasurableSpace U] in
private theorem sol_ac (hx : Solution f u x) (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval x 0 t := by
  obtain ⟨_, h⟩ := hx.1 t ht
  rw [← uIcc_of_le ht] at h
  exact h.absolutelyContinuousOnInterval

variable [ProperSpace E] [ProperSpace U]

omit [ProperSpace E] in
/-- Equivalence with the locally absolutely continuous formulation of Carathéodory
solutions. The velocity is bounded almost everywhere on each compact interval. -/
theorem solution_iff_ac (hf : Continuous (Function.uncurry f)) (hu : Admissible u) :
    Solution f u x ↔ (∀ T ≥ 0, AbsolutelyContinuousOnInterval x 0 T) ∧
      ∀ᵐ s : ℝ, 0 ≤ s → HasDerivAt x (f (x s) (u s)) s := by
  refine ⟨fun hx => ⟨fun _ ht => sol_ac hx ht, hx.2⟩, ?_⟩
  rintro ⟨hx, hd⟩
  refine ⟨fun T hT => ?_, hd⟩
  obtain ⟨b, _, hb⟩ := hu.2 T hT
  have hc := (hx T hT).continuousOn
  rw [uIcc_of_le hT] at hc
  obtain ⟨M, hM⟩ := ((isCompact_Icc.image_of_continuousOn hc).prod
    (isCompact_closedBall (0 : U) b)).exists_bound_of_continuousOn hf.continuousOn
  have hle {s r} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T) (h : s ≤ r) :
      dist (x r) (x s) ≤ (M.toNNReal : ℝ) * dist r s := by
    have hsub := Icc_subset_Icc hs.1 hr.2
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h), mul_comm]
    refine vector_increment (v := fun t => f (x t) (u t)) h (by positivity)
      ((hx T hT).mono (by rwa [uIcc_of_le h, uIcc_of_le hT])) ?_
    filter_upwards [hd, hb] with w hw hw' hwr
    exact ⟨hw (hsub hwr).1, (hM (x w, u w) ⟨mem_image_of_mem _ (hsub hwr),
      mem_closedBall.mpr (by rw [dist_zero_right]; exact hw' (hsub hwr))⟩).trans
      (Real.le_coe_toNNReal _)⟩
  refine ⟨M.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs r hr => ?_⟩
  rcases le_total r s with h | h
  · exact hle hr hs h
  · rw [dist_comm, dist_comm s]
    exact hle hs hr h

omit [MeasurableSpace U] [NormedSpace ℝ E] in
private theorem field_bounds (hf : LocallyLipschitz (Function.uncurry f)) (R B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ p v, ‖p‖ ≤ R → ‖v‖ ≤ B → ‖f p v‖ ≤ K) ∧
      ∀ p q v w, ‖p‖ ≤ R → ‖q‖ ≤ R → ‖v‖ ≤ B → ‖w‖ ≤ B →
        ‖f p v - f q w‖ ≤ K * (‖p - q‖ + ‖v - w‖) := by
  have hc := (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : U) B)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hf.locallyLipschitzOn
  have hm (p : E) (v : U) (hp : ‖p‖ ≤ R) (hv : ‖v‖ ≤ B) :
      (p, v) ∈ closedBall (0 : E) R ×ˢ closedBall (0 : U) B := by
    simpa only [mem_prod, mem_closedBall, dist_zero_right] using And.intro hp hv
  refine ⟨max 1 (max M L), le_max_left _ _, fun p v hp hv =>
    (hM _ (hm p v hp hv)).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro p q v w hp hq hv hw
  apply (hL.norm_sub_le (hm p v hp hv) (hm q w hq hw)).trans
  rw [Prod.norm_def]
  exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    (by positivity) (by positivity)

private def ShortStep (f : E → U → E) (R B H : ℝ) : Prop :=
  (∀ u x t, Solution f u x → ‖x 0‖ ≤ R → t ∈ Icc 0 H → InputBound u B t →
    ‖x t‖ ≤ R + 1) ∧
  ∀ u v x y, Solution f u x → Solution f v y → ‖x 0‖ ≤ R → ‖y 0‖ ≤ R →
    InputBound u B H → (∀ᵐ s : ℝ, s ∈ Icc 0 H → u s = v s) →
    ‖x H - y H - (x 0 - y 0)‖ ≤ (1 / 2 : ℝ) * ‖x 0 - y 0‖

omit [MeasurableSpace U] in
private theorem short_step (hf : LocallyLipschitz (Function.uncurry f)) (R B : ℝ) :
    ∃ H > 0, ShortStep f R B H := by
  obtain ⟨K, hK, hspeed, hdiff⟩ := field_bounds hf (R + 1) B
  have hk : 0 < K := by linarith
  let H := (1 / 4 : ℝ) / K
  have hh : 0 < H := by unfold H; positivity
  have he : H * K = 1 / 4 := div_mul_cancel₀ _ hk.ne'
  have hbound : ∀ u x t, Solution f u x → ‖x 0‖ ≤ R → t ∈ Icc 0 H → InputBound u B t →
      ‖x t‖ ≤ R + 1 := by
    intro u x t hx hx0 ht hu
    by_contra! hbig
    have hc := (sol_cont hx).norm.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
    have hc' := isClosed_Icc.isClosed_eq hc (continuousOn_const (c := R + 1))
    have hm := isCompact_Icc.of_isClosed_subset hc' (fun _ h => h.1)
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc ht.1 hc
      (show R + 1 ∈ Icc ‖x 0‖ ‖x t‖ from ⟨by linarith, hbig.le⟩)
    obtain ⟨a, ⟨ha, ha'⟩, hmin⟩ := hm.exists_isMinOn ⟨w, hw, hw'⟩ continuousOn_id
    have hle (r) (hr : r ∈ Icc 0 a) : ‖x r‖ ≤ R + 1 := by
      by_contra! hb
      obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc hr.1
        (hc.mono (Icc_subset_Icc le_rfl (hr.2.trans ha.2)))
        (show R + 1 ∈ Icc ‖x 0‖ ‖x r‖ from ⟨by linarith, hb.le⟩)
      have hal : a ≤ l := isMinOn_iff.mp hmin l
        ⟨⟨hl.1, hl.2.trans (hr.2.trans ha.2)⟩, hl'⟩
      exact hb.ne' ((congrArg (fun z => ‖x z‖) (hr.2.trans hal |>.antisymm hl.2)).trans hl')
    have h := vector_increment (v := fun s => f (x s) (u s)) ha.1 hk.le (sol_ac hx ha.1)
      ((hx.2.and hu).mono fun s hs hsa => ⟨hs.1 hsa.1, hspeed _ _ (hle s hsa)
        (hs.2 ⟨hsa.1, hsa.2.trans ha.2⟩)⟩)
    linarith only [norm_sub_norm_le (x a) (x 0), h, hx0, ha', he,
      mul_le_mul_of_nonneg_right (ha.2.trans ht.2) hk.le]
  refine ⟨H, hh, hbound, ?_⟩
  intro u v x y hx hy hx0 hy0 hu huv
  let z := fun s => x s - y s
  have hz := (sol_ac hx hh.le).sub (sol_ac hy hh.le)
  have hc := hz.continuousOn.norm
  rw [uIcc_of_le hh.le] at hc
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh.le) hc
  have hl (t) (ht : t ∈ Icc 0 H) : ‖z t - z 0‖ ≤ 1 / 4 * ‖z a‖ := by
    have he' := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    have hd : ∀ᵐ s : ℝ, s ∈ Icc 0 t →
        HasDerivAt z (f (x s) (u s) - f (y s) (v s)) s ∧
          ‖f (x s) (u s) - f (y s) (v s)‖ ≤ K * ‖z a‖ := by
      filter_upwards [hx.2, hy.2, hu, huv] with s hxs hys hs hs' hst
      refine ⟨(hxs hst.1).sub (hys hst.1), ?_⟩
      have hsH := he' hst
      have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) hsH.2
      have hb := hu.mono fun r hr hr' => hr (hsub hr')
      have hb' : InputBound v B s := (hu.and huv).mono fun r hr hr' => by
        rw [← hr.2 (hsub hr')]
        exact hr.1 (hsub hr')
      rw [← hs' hsH]
      apply (hdiff _ _ _ _ (hbound u x s hx hx0 hsH hb)
        (hbound v y s hy hy0 hsH hb') (hs hsH) (hs hsH)).trans
      rw [sub_self, norm_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hm s hsH) hk.le
    have h := vector_increment ht.1 (by positivity : 0 ≤ K * ‖z a‖)
      (hz.mono (by rwa [uIcc_of_le ht.1, uIcc_of_le hh.le])) hd
    rw [sub_zero, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ht.2 hk.le).trans_eq he) (norm_nonneg _))
  change ‖z H - z 0‖ ≤ 1 / 2 * ‖z 0‖
  linarith only [hl H ⟨hh.le, le_rfl⟩, hl a ha, norm_sub_norm_le (z a) (z 0), norm_nonneg (z a)]

end Dependence

section Excursions

private theorem shift_admissible (hu : Admissible u) {a : ℝ} (ha : 0 ≤ a) :
    Admissible (fun s => u (a + s)) := by
  refine ⟨hu.1.comp (measurable_const.add measurable_id), fun T hT => ?_⟩
  obtain ⟨b, hb, hv⟩ := hu.2 (a + T) (add_nonneg ha hT)
  refine ⟨b, hb, ?_⟩
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae hv]
    with s hs ht
  exact hs ⟨add_nonneg ha ht.1, add_le_add_right ht.2 _⟩

private def Excursion (f : E → U → E) (B R M : ℝ) (p : E) : Prop :=
  ∃ u x t, Admissible u ∧ Solution f u x ∧ x 0 = p ∧ 0 ≤ t ∧ InputBound u B t ∧
    (∀ s ∈ Icc 0 t, R ≤ ‖x s‖) ∧ M < t + ‖x t‖

private def Bad (f : E → U → E) (B R : ℝ) (p : E) : Prop :=
  ∀ r > 0, ∀ M, ∃ q ∈ ball p r, Excursion f B R M q

private theorem localize {S : Set E} (hS : IsCompact S) {R : ℝ} {P : E → Prop}
    (h : ∀ M, ∃ q ∈ S, P q ∧ Excursion f B R M q) :
    ∃ p ∈ S, Bad f B R p ∧ ∀ r > 0, ∃ q ∈ ball p r, P q := by
  choose z hz hP he using fun n : ℕ => h (n : ℝ)
  obtain ⟨p, hp, φ, hφ, hl⟩ := hS.tendsto_subseq hz
  refine ⟨p, hp, ?_, ?_⟩
  · intro r hr M
    obtain ⟨n, hn, hn'⟩ := ((hl.eventually (ball_mem_nhds _ hr)).and
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop M)).exists
    obtain ⟨w, y, s, hw, hy, h0, hs, hb, hstay, hlarge⟩ := he (φ n)
    exact ⟨_, hn, w, y, s, hw, hy, h0, hs, hb, hstay, hn'.trans_lt hlarge⟩
  · intro r hr
    obtain ⟨n, hn⟩ := (hl.eventually (ball_mem_nhds _ hr)).exists
    exact ⟨_, hn, hP (φ n)⟩

private theorem bad_norm {p : E} {R : ℝ} (h : Bad f B R p) : R ≤ ‖p‖ := by
  by_contra! he
  obtain ⟨q, hq, _, y, t, _, _, h0, ht, _, hs, _⟩ := h _ (sub_pos.mpr he) 0
  have hq' := hs 0 ⟨le_rfl, ht⟩
  rw [h0] at hq'
  rw [mem_ball, dist_eq_norm] at hq
  linarith only [norm_sub_norm_le q p, hq, hq']

private def Flow (f : E → U → E) (φ : (ℝ → U) → E → ℝ → E) : Prop :=
  ∀ u, Admissible u → ∀ p, Solution f u (φ u p) ∧ φ u p 0 = p

private theorem flow_exists (hc : ForwardComplete f) :
    ∃ φ, Flow f φ := by
  classical
  choose φ hφ using hc
  exact ⟨fun u p => if h : Admissible u then φ u h p else 0,
    fun u hu p => by simpa only [dite_eq_left hu] using hφ u hu p⟩

omit [MeasurableSpace U] in
private theorem same_end {N H : ℝ} (hs : ShortStep f N B H) {v : ℝ → U} {y : ℝ → E}
    (hx : Solution f u x) (hy : Solution f v y) (hp : ‖x 0‖ ≤ N) (he : x 0 = y 0)
    (hu : InputBound u B H) (huv : ∀ᵐ s : ℝ, s ∈ Icc 0 H → u s = v s) :
    x H = y H := by
  have h := hs.2 _ _ _ _ hx hy hp (he ▸ hp) hu huv
  rw [he, sub_self, sub_zero, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

private def Tube (f : E → U → E) (B R d : ℝ) :=
  {z : E × ℝ // Bad f B R z.1 ∧ 0 < z.2 ∧ z.2 ≤ d}

private def region {R d : ℝ} (z : Tube f B R d) := closedBall z.val.1 z.val.2

variable {φ : (ℝ → U) → E → ℝ → E} {R d : ℝ}

private theorem region_bound (hd : d ≤ 1) (z : Tube f B R d) {q : E}
    (hq : q ∈ region z) : ‖q‖ ≤ (⌈‖z.val.1‖⌉₊ : ℝ) + 1 := by
  have hl := (mem_closedBall.mp hq).trans (z.property.2.2.trans hd)
  rw [dist_eq_norm] at hl
  linarith only [hl, Nat.le_ceil ‖z.val.1‖, norm_sub_norm_le q z.val.1]

variable [ProperSpace E]

/-- One short segment can be chosen so that its endpoint map covers a whole
neighborhood of another point with arbitrarily large excursions. -/
private theorem next_region (hφ : Flow f φ) (hd : d ≤ 1) (z : Tube f B R d)
    {H : ℝ} (hH : 0 < H) (hs : ShortStep f (⌈‖z.val.1‖⌉₊ + 1) B H) :
    ∃ (z' : Tube f B R d) (u : ℝ → U), Admissible u ∧ InputBound u B H ∧
      ContinuousOn (fun q => φ u q H) (region z) ∧
      SurjOn (fun q => φ u q H) (region z) (region z') := by
  let N : ℝ := ⌈‖z.val.1‖⌉₊ + 1
  let r := z.val.2
  let p := z.val.1
  have hr : 0 < r := z.property.2.1
  let P := fun y => ∃ u q, Admissible u ∧ InputBound u B H ∧ q ∈ ball p (r / 2) ∧
    φ u q H = y
  have h : ∀ M, ∃ q ∈ closedBall (0 : E) (N + 1), P q ∧ Excursion f B R M q := by
    intro M
    obtain ⟨q, hq, w, y, T, hw, hy, he, ht, hu, hstay, hbig⟩ :=
      z.property.1 _ (half_pos hr) (max (M + H) (H + (N + 1)))
    have hq' : ‖y 0‖ ≤ N := he.symm ▸ region_bound hd z
      (mem_closedBall.mpr ((mem_ball.mp hq).le.trans (half_le_self hr.le)))
    have hT : H ≤ T := by
      by_contra! hlt
      have hb := hs.1 w y T hy hq' ⟨ht, hlt.le⟩ hu
      exact (lt_of_le_of_lt (le_max_right _ _) hbig).not_ge (add_le_add hlt.le hb)
    have hb : InputBound w B H := hu.mono fun _ hu' h' => hu' ⟨h'.1, h'.2.trans hT⟩
    refine ⟨y H, mem_closedBall.mpr (by rw [dist_zero_right]; exact hs.1 w y H hy hq' ⟨hH.le, le_rfl⟩ hb),
      ⟨w, q, hw, hb, hq, ?_⟩, _, _, T - H, shift_admissible hw hH.le, shift hH.le hy,
      by simp, sub_nonneg.mpr hT, ?_, ?_, ?_⟩
    · exact (same_end hs hy (hφ w hw q).1 hq' (he.trans (hφ w hw q).2.symm)
        hb (Eventually.of_forall fun _ _ => rfl)).symm
    · filter_upwards [(measurePreserving_add_left volume H).quasiMeasurePreserving.ae hu]
        with s hsu hst
      exact hsu ⟨add_nonneg hH.le hst.1, by linarith [hst.2]⟩
    · exact fun s hst => hstay _ ⟨add_nonneg hH.le hst.1, by linarith [hst.2]⟩
    · rw [add_sub_cancel]
      linarith only [lt_of_le_of_lt (le_max_left _ _) hbig]
  obtain ⟨p', _, hp', hnear⟩ := localize (isCompact_closedBall _ _) h
  obtain ⟨y, hy, w, q, hw, hb, hq, he⟩ := hnear (r / 8) (by positivity)
  let F := fun a => φ w a H
  have happ : ApproximatesLinearOn F (ContinuousLinearMap.id ℝ E) (region z) (1 / 2) := by
    intro a ha b hb'
    have ha' := hφ w hw a
    have hb'' := hφ w hw b
    have e := hs.2 w w _ _ ha'.1 hb''.1
      (by rw [ha'.2]; exact region_bound hd z ha)
      (by rw [hb''.2]; exact region_bound hd z hb') hb (Eventually.of_forall fun _ _ => rfl)
    rw [ha'.2, hb''.2] at e
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousLinearMap.id_apply]
      using e
  refine ⟨⟨(p', r / 8), hp', by change 0 < r / 8; positivity,
    (show r / 8 ≤ r by linarith).trans z.property.2.2⟩, w, hw, hb, happ.continuousOn, ?_⟩
  have hsub : closedBall q (r / 2) ⊆ region z := by
    intro a ha
    change dist a p ≤ r
    exact (dist_triangle a q p).trans (by linarith [mem_closedBall.mp ha, mem_ball.mp hq])
  let inv : (ContinuousLinearMap.id ℝ E).NonlinearRightInverse :=
    ⟨id, 1, fun _ => by simp, fun _ => rfl⟩
  apply (happ.surjOn_closedBall_of_nonlinearRightInverse inv (half_pos hr).le hsub).mono hsub
  intro a ha
  have ha' : dist a p' ≤ r / 8 := ha
  change dist a (φ w q H) ≤ (((1 : ℝ≥0) : ℝ)⁻¹ - ((1 / 2 : ℝ≥0) : ℝ)) * (r / 2)
  rw [he]
  push_cast
  rw [inv_one]
  exact (dist_triangle a p' y).trans (by linarith [mem_ball.mp hy, dist_comm p' y])

private theorem region_chain (z : ℕ → Tube f B R d) (F : ℕ → E → E)
    (hc : ∀ n, ContinuousOn (F n) (region (z n)))
    (hs : ∀ n, SurjOn (F n) (region (z n)) (region (z (n + 1)))) :
    ∃ q : ℕ → E, (∀ n, q n ∈ region (z n)) ∧ ∀ n, q (n+1) = F n (q n) := by
  let G : ℕ → E → E := Nat.rec id (fun n g => F n ∘ g)
  let S : ℕ → Set E := Nat.rec (region (z 0))
    (fun n s => {p | p ∈ s ∧ G (n+1) p ∈ region (z (n+1))})
  have h (n : ℕ) : IsCompact (S n) ∧ ContinuousOn (G n) (S n) ∧
      MapsTo (G n) (S n) (region (z n)) ∧ SurjOn (G n) (S n) (region (z n)) := by
    induction n with
    | zero =>
      exact ⟨isCompact_closedBall _ _, continuousOn_id, fun _ h => h, fun x hx => ⟨x, hx, rfl⟩⟩
    | succ n ih =>
      have hcont : ContinuousOn (G (n+1)) (S n) := (hc n).comp ih.2.1 ih.2.2.1
      have hsub : S (n+1) ⊆ S n := fun _ h => h.1
      refine ⟨ih.1.of_isClosed_subset (ih.1.isClosed.isClosed_le
        (fun q hq => (hcont q hq).dist (continuousWithinAt_const (b := (z (n+1)).val.1)))
        (continuousOn_const (c := (z (n+1)).val.2))) hsub,
        hcont.mono hsub, fun _ h => h.2, ?_⟩
      intro p hp
      obtain ⟨q, hq, he⟩ := (hs n).comp ih.2.2.2 hp
      exact ⟨q, ⟨hq, by change (F n ∘ G n) q ∈ _; rwa [he]⟩, he⟩
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨q, hq, _⟩ := (h n).2.2.2 (mem_closedBall_self (z n).property.2.1.le)
    exact ⟨q, hq⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun _ _ h => h.1) hn (h 0).1 (fun n => (h n).1.isClosed)
  exact ⟨fun n => G n p, fun n => (h n).2.2.1 (mem_iInter.mp hp n), fun _ => rfl⟩

/-- Countable concatenation also works when the switching times have a finite
accumulation point. The input is set to zero outside their union. -/
private theorem concatenate (hB : 0 ≤ B) (T H : ℕ → ℝ) (hT : StrictMono T)
    (hadd : ∀ n, T (n+1) = T n + H n)
    (w : ℕ → ℝ → U) (hw : ∀ n, Admissible (w n)) (hb : ∀ n, InputBound (w n) B (H n)) :
    ∃ u, Admissible u ∧ (∀ᵐ s : ℝ, 0 ≤ s → ‖u s‖ ≤ B) ∧
      ∀ n, ∀ᵐ s : ℝ, s ∈ Icc 0 (H n) → w n s = u (T n + s) := by
  classical
  let I := fun n => Ico (T n) (T (n+1))
  let v := fun n s => w n (s - T n)
  let u := fun s => if h : ∃ n, s ∈ I n then v h.choose s else 0
  have he (n) (s) (hs : s ∈ I n) : u s = v n s := by
    have h : ∃ i, s ∈ I i := ⟨n, hs⟩
    have h' := h.choose_spec
    have heq : h.choose = n := by
      rcases lt_trichotomy h.choose n with hl | hl | hl
      · exact (h'.2.not_ge ((hT.monotone hl).trans hs.1)).elim
      · exact hl
      · exact (hs.2.not_ge ((hT.monotone hl).trans h'.1)).elim
    exact (dite_eq_left h).trans (congrArg (fun i => v i s) heq)
  have hm : Measurable u := by
    intro A hA
    have eq : u ⁻¹' A = (⋃ n, I n ∩ v n ⁻¹' A) ∪
        ((⋃ n, I n)ᶜ ∩ (fun _ : ℝ => (0 : U)) ⁻¹' A) := by
      ext s
      by_cases h : ∃ n, s ∈ I n
      · obtain ⟨n, hn⟩ := h
        constructor
        · exact fun ha => Or.inl (mem_iUnion.mpr ⟨n, hn, by change v n s ∈ A; rw [← he n s hn]; exact ha⟩)
        · rintro (h | h)
          · obtain ⟨i, hi, hi'⟩ := mem_iUnion.mp h
            change u s ∈ A
            rw [he i s hi]
            exact hi'
          · exact (h.1 (mem_iUnion.mpr ⟨n, hn⟩)).elim
      · have hn : ∀ n, s ∉ I n := not_exists.mp h
        simp [u, hn]
    rw [eq]
    exact (MeasurableSet.iUnion fun n => measurableSet_Ico.inter
      (((hw n).1.comp (measurable_id.sub measurable_const)) hA)).union
      ((MeasurableSet.iUnion fun _ => measurableSet_Ico).compl.inter (measurable_const hA))
  have hu : ∀ᵐ s : ℝ, 0 ≤ s → ‖u s‖ ≤ B := by
    have hall : ∀ᵐ s : ℝ, ∀ n, s - T n ∈ Icc 0 (H n) → ‖v n s‖ ≤ B :=
      ae_all_iff.mpr fun n =>
        (measurePreserving_sub_right volume (T n)).quasiMeasurePreserving.ae (hb n)
    filter_upwards [hall] with s hs _
    by_cases h : ∃ n, s ∈ I n
    · obtain ⟨n, hn⟩ := h
      rw [he _ _ hn]
      exact hs n ⟨sub_nonneg.mpr hn.1, by linarith [hn.2, hadd n]⟩
    · simpa only [u, dite_eq_right h, norm_zero] using hB
  refine ⟨u, ⟨hm, fun _ _ => ⟨B, hB, hu.mono fun _ h hs => h hs.1⟩⟩, hu, fun n => ?_⟩
  have hne : ∀ᵐ s : ℝ, s ≠ H n := by simp [ae_iff]
  filter_upwards [hne] with s hs hs'
  rw [he n _ ⟨le_add_of_nonneg_right hs'.1,
    by rw [hadd]; exact add_lt_add_right (lt_of_le_of_ne hs'.2 hs) _⟩]
  simp [v]

variable [ProperSpace U]

private theorem no_bad (hf : LocallyLipschitz (Function.uncurry f)) (hc : ForwardComplete f)
    (hB : 0 ≤ B) {A : ℝ} (hA : A < R)
    (hg : ∀ u, Admissible u → ∀ x, Solution f u x →
      (∀ᵐ s : ℝ, 0 ≤ s → ‖u s‖ ≤ B) → ∀ᶠ t in atTop, ‖x t‖ < A)
    {p : E} (hp : Bad f B R p) : False := by
  let D := min 1 (R - A)
  have hD : 0 < D := lt_min one_pos (sub_pos.mpr hA)
  have hd : D ≤ 1 := min_le_left _ _
  obtain ⟨ψ, hψ⟩ := flow_exists hc
  choose τ hτ hs using fun n : ℕ => short_step hf (n + 1) B
  let idx := fun z : Tube f B R D => ⌈‖z.val.1‖⌉₊
  choose next w hw hb hcont hsurj using fun z : Tube f B R D =>
    next_region hψ hd z (hτ (idx z)) (hs (idx z))
  let z : ℕ → Tube f B R D := Nat.rec ⟨(p, D), hp, hD, le_rfl⟩ (fun _ a => next a)
  let H := fun n => τ (idx (z n))
  let T : ℕ → ℝ := Nat.rec 0 (fun n t => t + H n)
  have hT : StrictMono T := strictMono_nat_of_lt_succ fun n => lt_add_of_pos_right _ (hτ _)
  have ht (n) : 0 ≤ T n := hT.monotone (Nat.zero_le n)
  obtain ⟨u, hu, hub, he⟩ := concatenate hB T H hT (fun _ => rfl)
    (w ∘ z) (fun n => hw (z n)) (fun n => hb (z n))
  obtain ⟨q, hq, hq'⟩ := region_chain z (fun n a => ψ (w (z n)) a (H n))
    (fun n => hcont (z n)) (fun n => hsurj (z n))
  obtain ⟨x, hx, hx0⟩ := hc u hu (q 0)
  have hxt (n) : x (T n) = q n := by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hq']
      obtain ⟨hy, hy0⟩ := hψ _ (hw (z n)) (q n)
      have hn : ‖ψ (w (z n)) (q n) 0‖ ≤ (idx (z n) : ℝ) + 1 :=
        hy0.symm ▸ region_bound hd _ (hq n)
      exact (same_end (hs (idx (z n))) hy (shift (ht n) hx) hn
        (by simpa using hy0.trans ih.symm) (hb (z n)) (he n)).symm
  have hdist (n) : ‖(z n).val.1‖ - ‖x (T n)‖ ≤ D := by
    rw [hxt]
    have hl := (mem_closedBall.mp (hq n)).trans (z n).property.2.2
    rw [dist_comm, dist_eq_norm] at hl
    exact (norm_sub_norm_le _ _).trans hl
  obtain ⟨t, ht'⟩ := eventually_atTop.mp (hg u hu x hx hub)
  have hlt (n) : T n < t := by
    by_contra! hn
    linarith only [ht' _ hn, hdist n, bad_norm (z n).property.1,
      show D ≤ R - A from min_le_right _ _]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    ((sol_cont hx).mono Icc_subset_Ici_self)
  obtain ⟨i, _, hi⟩ := (Finset.range (⌈C + D⌉₊ + 1)).exists_min_image τ
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hlo (n : ℕ) : (n : ℝ) * τ i ≤ T n := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      have hle : idx (z n) ≤ ⌈C + D⌉₊ := Nat.ceil_mono
        (by linarith only [hdist n, hC _ ⟨ht n, (hlt n).le⟩])
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hi _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ i)
  exact ((div_lt_iff₀ (hτ i)).mp hn).not_ge ((hlo n).trans (hlt n).le)

private theorem uniform_excursion (hf : LocallyLipschitz (Function.uncurry f))
    (hc : ForwardComplete f) (hB : 0 ≤ B) {A : ℝ} (hA : A < R)
    (hg : ∀ u, Admissible u → ∀ x, Solution f u x →
      (∀ᵐ s : ℝ, 0 ≤ s → ‖u s‖ ≤ B) → ∀ᶠ t in atTop, ‖x t‖ < A) (L : ℝ) :
    ∃ M, ∀ u, Admissible u → ∀ x, Solution f u x → ‖x 0‖ ≤ L →
      ∀ t ≥ 0, InputBound u B t → (∀ s ∈ Icc 0 t, R ≤ ‖x s‖) → t + ‖x t‖ ≤ M := by
  by_contra! h
  have he : ∀ M, ∃ q ∈ closedBall (0 : E) L, True ∧ Excursion f B R M q := by
    intro M
    obtain ⟨u, hu, x, hx, hx0, t, ht, hb, hs, hl⟩ := h M
    exact ⟨x 0, mem_closedBall.mpr (by rwa [dist_zero_right]), trivial, u, x, t, hu, hx,
      rfl, ht, hb, hs, hl⟩
  obtain ⟨p, _, hp, _⟩ := localize (isCompact_closedBall _ _) he
  exact no_bad hf hc hB hA hg hp

end Excursions

section Uniformity

omit [MeasurableSpace U] in
private theorem shrink_bound {b s : ℝ} (h : InputBound u B t) (hb : B ≤ b) (hs : s ≤ t) :
    InputBound u b s :=
  h.mono fun _ h' hr => (h' ⟨hr.1, hr.2.trans hs⟩).trans hb

omit [MeasurableSpace U] in
private theorem shift_bound (h : InputBound u B t) {a : ℝ} (ha : 0 ≤ a) :
    InputBound (fun s => u (a + s)) B (t - a) := by
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae h] with s hs hst
  exact hs ⟨add_nonneg ha hst.1, by linarith [hst.2]⟩

/-- Apply an excursion bound after the last visit to a closed ball. -/
private theorem final_leg {R L M : ℝ} (hr : R ≤ L) (hm : R ≤ M)
    (h : ∀ w, Admissible w → ∀ y, Solution f w y → ‖y 0‖ ≤ L →
      ∀ b ≥ 0, InputBound w B b → (∀ s ∈ Icc 0 b, R ≤ ‖y s‖) → ‖y b‖ ≤ M)
    (hu : Admissible u) (hx : Solution f u x) (h0 : ‖x 0‖ ≤ L)
    (ht : 0 ≤ t) (hb : InputBound u B t) : ‖x t‖ ≤ M := by
  by_cases hs : ∀ s ∈ Icc 0 t, R ≤ ‖x s‖
  · exact h _ hu _ hx h0 _ ht hb hs
  push Not at hs
  obtain ⟨s, hs, hl⟩ := hs
  rcases le_or_gt ‖x t‖ R with he | he
  · exact he.trans hm
  have hc := (sol_cont hx).norm.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  have hk := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc (continuousOn_const (c := R))) (fun _ h => h.1)
  obtain ⟨r, hr', he'⟩ := intermediate_value_Icc hs.2 (hc.mono (Icc_subset_Icc hs.1 le_rfl))
    (show R ∈ Icc ‖x s‖ ‖x t‖ from ⟨hl.le, he.le⟩)
  obtain ⟨a, ⟨ha, hxa⟩, hmax⟩ := hk.exists_isMaxOn
    ⟨r, ⟨hs.1.trans hr'.1, hr'.2⟩, he'⟩ continuousOn_id
  have hstay (v : ℝ) (hv : v ∈ Icc 0 (t - a)) : R ≤ ‖x (a + v)‖ := by
    by_contra! hlt
    have ha' := add_nonneg ha.1 hv.1
    have ht' : a + v ≤ t := by linarith [hv.2]
    obtain ⟨b, hbt, hb'⟩ := intermediate_value_Icc ht'
      (hc.mono (Icc_subset_Icc ha' le_rfl))
      (show R ∈ Icc ‖x (a + v)‖ ‖x t‖ from ⟨hlt.le, he.le⟩)
    have hba : b ≤ a := isMaxOn_iff.mp hmax b ⟨⟨ha'.trans hbt.1, hbt.2⟩, hb'⟩
    have heq : a + v = a := by linarith [hv.1, hbt.1]
    exact hlt.ne ((congrArg (fun w => ‖x w‖) heq).trans hxa)
  simpa only [add_sub_cancel] using h _ (shift_admissible hu ha.1) _ (shift ha.1 hx)
    (by rw [add_zero, hxa]; exact hr) _ (sub_nonneg.mpr ha.2) (shift_bound hb ha.1) hstay

omit [MeasurableSpace U] [NormedAddCommGroup U] in
/-- A weighted maximum and a supporting linear functional give the Gronwall
estimate without differentiating the norm of a vector-valued solution. -/
private theorem deviation {y : ℝ → E} {v : ℝ → U} {K : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hx : Solution f u x) (hy : Solution f v y)
    (ht : 0 ≤ t)
    (hd : ∀ᵐ s : ℝ, s ∈ Icc 0 t → ‖f (x s) (u s) - f (y s) (v s)‖ ≤ K * (‖x s - y s‖ + B)) :
    ‖x t - y t‖ ≤ Real.exp (K * t) * (‖x 0 - y 0‖ + B) := by
  let z := x - y
  let w := fun s => (‖z s‖ + B) / Real.exp (K * s)
  have hz : AbsolutelyContinuousOnInterval z 0 t := (sol_ac hx ht).sub (sol_ac hy ht)
  have hc := hz.continuousOn
  rw [uIcc_of_le ht] at hc
  have hw : ContinuousOn w (Icc 0 t) :=
    (hc.norm.add continuousOn_const).div (by fun_prop) (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hw
  have hle s (hs : s ∈ Icc 0 t) : ‖z s‖ + B ≤ w a * Real.exp (K * s) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (isMaxOn_iff.mp hm s hs)
  suffices w a ≤ ‖x 0 - y 0‖ + B by
    rw [mul_comm]
    exact (le_add_of_nonneg_right hB).trans ((hle _ ⟨ht, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le))
  by_cases h : ‖z a‖ = 0
  · exact (div_le_iff₀ (Real.exp_pos _)).mpr (by
      rw [h, zero_add]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hK ha.1))))
  obtain ⟨l, hl, hl'⟩ := exists_dual_vector ℝ _ h
  let g := fun s => w a * Real.exp (K * s)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hac : AbsolutelyContinuousOnInterval (l ∘ z - g) 0 a :=
    (l.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hz.mono (by rw [uIcc_of_le ha.1, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl ha.2))).sub
        hg.contDiffOn.absolutelyContinuousOnInterval
  have hi := increment ha.1 hac (c := 0) (by
    filter_upwards [hx.2, hy.2, hd] with s hs hs' hs'' hsa
    have hst : s ∈ Icc 0 t := ⟨hsa.1, hsa.2.trans ha.2⟩
    have hder : HasDerivAt z (f (x s) (u s) - f (y s) (v s)) s :=
      (hs hsa.1).sub (hs' hsa.1)
    have hg' : HasDerivAt g (K * (w a * Real.exp (K * s))) s := by
      convert (((hasDerivAt_id' s).const_mul K).exp.const_mul (w a)) using 1
      ring
    rw [((l.hasFDerivAt.comp_hasDerivAt s hder).sub hg').deriv, sub_nonpos]
    apply (le_abs_self _).trans
    apply (l.le_opNorm _).trans
    rw [hl, one_mul]
    exact (hs'' hst).trans (mul_le_mul_of_nonneg_left (hle s hst) hK))
  have hz0 : l (z 0) ≤ ‖z 0‖ := (le_abs_self _).trans ((l.le_opNorm _).trans (by simp [hl]))
  have hga : g a = ‖z a‖ + B := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hg0 : g 0 = w a := by simp [g]
  simp only [Pi.sub_apply, Function.comp_apply, hl', hga, hg0,
    RCLike.ofReal_real_eq_id, id_eq, mul_zero] at hi
  change w a ≤ ‖z 0‖ + B
  linarith

private def GainBound (f : E → U → E) (γ : ℝ → ℝ) : Prop :=
  ∀ u, Admissible u → ∀ x, Solution f u x → ∀ B ≥ 0, (∀ᵐ s : ℝ, 0 ≤ s → ‖u s‖ ≤ B) →
    ∀ A > γ B, ∀ᶠ t in atTop, ‖x t‖ < A

variable [ProperSpace E] [ProperSpace U] {γ : ℝ → ℝ}

private theorem excursion_of_gain (hf : LocallyLipschitz (Function.uncurry f))
    (hc : ForwardComplete f) (hg : GainBound f γ) (hB : 0 ≤ B) {R : ℝ} (hr : γ B < R)
    (L : ℝ) : ∃ M, ∀ u, Admissible u → ∀ x, Solution f u x → ‖x 0‖ ≤ L →
      ∀ t ≥ 0, InputBound u B t → (∀ s ∈ Icc 0 t, R ≤ ‖x s‖) → t + ‖x t‖ ≤ M := by
  obtain ⟨A, ha, ha'⟩ := exists_between hr
  exact uniform_excursion hf hc hB ha'
    (fun u hu x hx hb => hg u hu x hx B hB hb A ha) L

private theorem global_bound (hf : LocallyLipschitz (Function.uncurry f))
    (hc : ForwardComplete f) (hg : GainBound f γ) (hB : 0 ≤ B) :
    ∃ M, ∀ u, Admissible u → ∀ x, Solution f u x → ‖x 0‖ ≤ B →
      ∀ t ≥ 0, InputBound u B t → ‖x t‖ ≤ M := by
  let R := max B (γ B + 1)
  obtain ⟨M, hM⟩ := excursion_of_gain hf hc hg hB
    (show γ B < R from (lt_add_one _).trans_le (le_max_right _ _)) R
  refine ⟨max R M, fun u hu x hx hx0 t ht hb => final_leg (le_refl R) (le_max_left _ _)
    ?_ hu hx (hx0.trans (le_max_left _ _)) ht hb⟩
  exact fun w hw y hy hy0 s hs hws hstay => (le_add_of_nonneg_left hs).trans
    ((hM w hw y hy hy0 s hs hws hstay).trans (le_max_right _ _))

private theorem small_bound (hf : LocallyLipschitz (Function.uncurry f))
    (hc : ForwardComplete f) (hgas : GAS (fun p => f p 0))
    (hk : IsClassK γ) (hg : GainBound f γ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ u, Admissible u → ∀ x, Solution f u x → ‖x 0‖ ≤ δ →
      ∀ t ≥ 0, InputBound u δ t → ‖x t‖ ≤ ε := by
  obtain ⟨d, hd, hd'⟩ := hgas.2.1 _ (half_pos he)
  let R := min ε (d / 2)
  have hr : 0 < R := lt_min he (half_pos hd)
  obtain ⟨b, hb, hb'⟩ := small hk hr
  have hB := half_pos hb
  obtain ⟨M, hM⟩ := excursion_of_gain hf hc hg hB.le (hb' _ hB.le (half_lt_self hb)) R
  obtain ⟨K, hk', _, hK⟩ := field_bounds hf (max M ε) (b / 2)
  have hk0 : 0 ≤ K := zero_le_one.trans hk'
  let δ := min R (min (b / 2) (ε / 2 / Real.exp (K * M)))
  have hδ : 0 < δ := lt_min hr (lt_min hB (by positivity))
  have hδb : δ ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ, hδ, fun u hu x hx hx0 t ht hu' => final_leg (le_refl R) (min_le_left _ _)
    ?_ hu hx (hx0.trans (min_le_left _ _)) ht hu'⟩
  intro w hw y hy hy0 T hT hw' hstay
  have hle (s) (hs : s ∈ Icc 0 T) := hM w hw y hy hy0 s hs.1
    (shrink_bound hw' hδb hs.2) (fun r hr' => hstay r ⟨hr'.1, hr'.2.trans hs.2⟩)
  obtain ⟨z, hz, hz0⟩ := hgas.1 (y 0)
  have hzs := hd' z hz (by
    rw [hz0]
    exact (hy0.trans (min_le_right _ _)).trans_lt (half_lt_self hd))
  have hdiff := deviation (v := fun _ => 0) hk0 hδ.le hy hz hT (by
    filter_upwards [hw'] with s hs hst
    have hys : ‖y s‖ ≤ M := (le_add_of_nonneg_left hst.1).trans (hle s hst)
    apply (hK _ _ _ _ (hys.trans (le_max_left _ _))
      (((hzs s hst.1).le.trans (half_le_self he.le)).trans (le_max_right _ _))
      ((hs hst).trans hδb) (by rw [norm_zero]; exact hB.le)).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hs hst) _) hk0)
  rw [hz0, sub_self, norm_zero, zero_add] at hdiff
  have htm : T ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hle T ⟨hT, le_rfl⟩)
  have hm : Real.exp (K * T) * δ ≤ ε / 2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left htm hk0)) hδ.le).trans ((le_div_iff₀ (Real.exp_pos _)).mp
      (show δ ≤ ε / 2 / Real.exp (K * M) from (min_le_right _ _).trans (min_le_right _ _)))
  linarith only [norm_sub_norm_le (y T) (z T), hzs T hT, hdiff, hm]

end Uniformity

section Majorants

/-- Averaging over dilations preserves the order in both radius and time. -/
private def avg (m : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (1 : ℝ)..2, m (r * s)

private theorem avg_compare {m n : ℝ → ℝ} (hm : Monotone m) (hn : Monotone n)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (h : ∀ t ≥ 0, m t ≤ n t) : avg m r ≤ avg n s := by
  have ha : Monotone (fun x => m (r * x)) :=
    fun _ _ h => hm (mul_le_mul_of_nonneg_left h hr)
  have hb : Monotone (fun x => n (s * x)) :=
    fun _ _ h => hn (mul_le_mul_of_nonneg_left h (hr.trans hrs))
  apply intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
    ha.intervalIntegrable hb.intervalIntegrable
  intro t ht
  have ht' := zero_le_one.trans ht.1
  exact (h _ (mul_nonneg hr ht')).trans (hn (mul_le_mul_of_nonneg_right hrs ht'))

private theorem avg_bounds {m : ℝ → ℝ} (hm : Monotone m) {r : ℝ} (hr : 0 ≤ r) :
    m r ≤ avg m r ∧ avg m r ≤ m (2 * r) := by
  have ha : Monotone (fun x => m (r * x)) :=
    fun _ _ h => hm (mul_le_mul_of_nonneg_left h hr)
  constructor
  · have h := intervalIntegral.integral_mono_on (f := fun _ => m r)
      (by norm_num : (1 : ℝ) ≤ 2) (μ := volume) intervalIntegrable_const ha.intervalIntegrable
      (fun _ h => hm (le_mul_of_one_le_right hr h.1))
    simpa [intervalIntegral.integral_const, avg, show (2 : ℝ) - 1 = 1 by norm_num] using h
  · have h := intervalIntegral.integral_mono_on (g := fun _ => m (2 * r))
      (by norm_num : (1 : ℝ) ≤ 2) (μ := volume) ha.intervalIntegrable intervalIntegrable_const
      (fun _ h => hm ((mul_le_mul_of_nonneg_left h.2 hr).trans_eq (mul_comm _ _)))
    simpa [intervalIntegral.integral_const, avg, show (2 : ℝ) - 1 = 1 by norm_num] using h

private theorem avg_class {m : ℝ → ℝ} (hm : Monotone m) (hn : ∀ r ≥ 0, 0 ≤ m r)
    (hs : ∀ ε > 0, ∃ δ > 0, m δ ≤ ε) {c : ℝ} (hc : 0 < c) :
    IsClassKInf (fun r => avg m r + r / c) := by
  have h0 : avg m 0 = 0 := by
    have h := avg_bounds hm (le_refl 0)
    rw [mul_zero] at h
    apply le_antisymm _ ((hn 0 le_rfl).trans h.1)
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨δ, hd, hδ⟩ := hs _ he
    exact h.2.trans ((hm hd.le).trans (by rwa [zero_add]))
  have hcont : ContinuousOn (avg m) (Ici 0) := by
    intro r hr
    rcases (show 0 ≤ r from hr).eq_or_lt with h | h
    · subst r
      apply Metric.continuousWithinAt_iff.mpr
      intro ε he
      obtain ⟨δ, hd, hδ⟩ := hs _ (half_pos he)
      refine ⟨δ / 2, half_pos hd, fun s hs' hs'' => ?_⟩
      have h := avg_bounds hm (show 0 ≤ s from hs')
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'] at hs''
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg ((hn s hs').trans h.1)]
      exact h.2.trans_lt ((hm (by linarith : 2 * s ≤ δ)).trans_lt
        (hδ.trans_lt (half_lt_self he)))
    · let G := fun y => ∫ s in (0 : ℝ)..y, m s
      have hg : Continuous G := intervalIntegral.continuous_primitive
        (fun _ _ => hm.intervalIntegrable) 0
      have hfun : ContinuousAt (fun x => x⁻¹ * (G (x * 2) - G x)) r :=
        (continuousAt_id.inv₀ h.ne').mul
          ((hg.continuousAt.comp (continuousAt_id.mul continuousAt_const)).sub hg.continuousAt)
      apply (hfun.congr_of_eventuallyEq _).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h] with s hs'
      unfold avg G
      rw [intervalIntegral.integral_comp_mul_left m (ne_of_gt hs'), smul_eq_mul,
        mul_one, intervalIntegral.integral_interval_sub_left hm.intervalIntegrable
          hm.intervalIntegrable]
  refine ⟨⟨by simp [h0], hcont.add (continuousOn_id.div_const _),
    fun r hr s _ hrs => add_lt_add_of_le_of_lt
      (avg_compare hm hm hr hrs.le (fun _ _ => le_rfl)) (div_lt_div_of_pos_right hrs hc)⟩, ?_⟩
  apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_div_const hc)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact le_add_of_nonneg_left ((hn r hr).trans (avg_bounds hm hr).1)

private theorem kl_majorant {m : ℝ → ℝ → ℝ}
    (hm : ∀ t, Monotone (m t)) (hn : ∀ t r, 0 ≤ m t r)
    (ha : ∀ r, Antitone (fun t => m t r))
    (hs : ∀ ε > 0, ∃ δ > 0, ∀ t ≥ 0, m t δ ≤ ε)
    (hl : ∀ r ≥ 0, Tendsto (fun t => m t r) atTop (𝓝 0)) :
    ∃ β, IsClassKL β ∧ ∀ t ≥ 0, ∀ r ≥ 0, m t r ≤ β r t := by
  let β := fun r t => avg (m t) r + r / (1 + t)
  have hk (t) (ht : 0 ≤ t) : IsClassK (fun r => β r t) := by
    refine (avg_class (hm t) (fun _ _ => hn t _) ?_
      (add_pos_of_pos_of_nonneg one_pos ht)).toIsClassK
    intro ε hε
    obtain ⟨δ, hd, hδ⟩ := hs _ hε
    exact ⟨δ, hd, hδ t ht⟩
  refine ⟨β, ⟨hk, ?_, ?_, fun _ ht => (hk _ ht).zero_eq⟩, ?_⟩
  · intro r hr a ha' b _ hab
    exact add_le_add (avg_compare (hm b) (hm a) hr.le le_rfl (fun s _ => ha s hab))
      (div_le_div_of_nonneg_left hr.le (add_pos_of_pos_of_nonneg one_pos ha')
        (add_le_add_right hab _))
  · intro r hr
    have h : Tendsto (fun t => avg (m t) r) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl (2*r) (by positivity))
        (fun t => (hn t r).trans (avg_bounds (hm t) hr.le).1)
        (fun t => (avg_bounds (hm t) hr.le).2)
    simpa only [add_zero, β, id_eq] using h.add ((tendsto_const_nhds (x := r)).div_atTop
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
  · intro t ht r hr
    exact (avg_bounds (hm t) hr).1.trans (le_add_of_nonneg_right (by positivity))

end Majorants

def UniformGlobalStability (f : E → U → E) (σ : ℝ → ℝ) : Prop :=
  ∀ u, Admissible u → ∀ x, Solution f u x → ∀ t ≥ 0, ∀ b ≥ 0, InputBound u b t →
    ‖x t‖ ≤ σ (max ‖x 0‖ b)

def UniformAsymptoticGain (f : E → U → E) (γ : ℝ → ℝ) : Prop :=
  ∀ r ≥ 0, ∀ ε > 0, ∃ T, ∀ u, Admissible u → ∀ x, Solution f u x → ‖x 0‖ ≤ r →
    ∀ t ≥ 0, T ≤ t → ∀ b ≥ 0, InputBound u b t → ‖x t‖ ≤ γ b + ε

section UniformGain

variable {γ σ : ℝ → ℝ} [ProperSpace E] [ProperSpace U]

private theorem ugs (hf : LocallyLipschitz (Function.uncurry f)) (hc : ForwardComplete f)
    (hgas : GAS (fun p => f p 0)) (hk : IsClassK γ) (hg : GainBound f γ) :
    ∃ σ, IsClassKInf σ ∧ UniformGlobalStability f σ := by
  let S := fun r => insert (0 : ℝ) {v | ∃ u x t, Admissible u ∧ Solution f u x ∧
    ‖x 0‖ ≤ r ∧ 0 ≤ t ∧ InputBound u r t ∧ v = ‖x t‖}
  have hn (r) : (S r).Nonempty := ⟨0, Or.inl rfl⟩
  have hb (r) : BddAbove (S r) := by
    obtain ⟨M, hM⟩ := global_bound hf hc hg (le_max_left 0 r)
    refine ⟨max 0 M, ?_⟩
    rintro v (rfl | ⟨w, y, t, hw, hy, h0, ht, hwt, rfl⟩)
    · exact le_max_left _ _
    · exact (hM w hw y hy (h0.trans (le_max_right _ _)) t ht
        (shrink_bound hwt (le_max_right _ _) le_rfl)).trans (le_max_right _ _)
  let m := fun r => sSup (S r)
  have hm : Monotone m := by
    intro r s hrs
    apply csSup_le (hn r)
    rintro v (rfl | ⟨w, y, t, hw, hy, h0, ht, hwt, rfl⟩)
    · exact le_csSup (hb s) (Or.inl rfl)
    · exact le_csSup (hb s) (Or.inr ⟨w, y, t, hw, hy, h0.trans hrs, ht,
        shrink_bound hwt hrs le_rfl, rfl⟩)
  have hm0 (r) : 0 ≤ m r := le_csSup (hb r) (Or.inl rfl)
  have hs : ∀ ε > 0, ∃ δ > 0, m δ ≤ ε := by
    intro ε he
    obtain ⟨δ, hd, hδ⟩ := small_bound hf hc hgas hk hg he
    refine ⟨δ, hd, csSup_le (hn δ) ?_⟩
    rintro v (rfl | ⟨w, y, t, hw, hy, h0, ht, hwt, rfl⟩)
    · exact he.le
    · exact hδ w hw y hy h0 t ht hwt
  refine ⟨_, avg_class hm (fun r _ => hm0 r) hs one_pos, ?_⟩
  intro w hw y hy t ht b hb' hbw
  have h0 := le_max_left ‖y 0‖ b
  have hp := (norm_nonneg _).trans h0
  exact (le_csSup (hb _) (Or.inr ⟨w, y, t, hw, hy, h0, ht,
    shrink_bound hbw (le_max_right _ _) le_rfl, rfl⟩)).trans
    ((avg_bounds hm hp).1.trans (le_add_of_nonneg_right (div_nonneg hp zero_le_one)))

private theorem uag (hf : LocallyLipschitz (Function.uncurry f)) (hc : ForwardComplete f)
    (hk : IsClassK γ) (hg : GainBound f γ) (hσ : IsClassKInf σ)
    (hu : UniformGlobalStability f σ) :
    ∃ κ, IsClassKInf κ ∧ (∀ b ≥ 0, σ b ≤ κ b) ∧ UniformAsymptoticGain f κ := by
  let ρ := fun b => b + γ b
  have hρ : IsClassKInf ρ :=
    ⟨⟨by simp [ρ, hk.zero_eq], continuousOn_id.add hk.continuousOn,
      fun _ ha _ hb h => add_lt_add h (hk.strictMonoOn ha hb h)⟩,
      tendsto_atTop_mono' _ ((eventually_ge_atTop (0 : ℝ)).mono fun _ h =>
        le_add_of_nonneg_right (hk.nonneg h)) tendsto_id⟩
  let κ := σ ∘ ρ
  have hκ := hσ.comp hρ
  have hle (b : ℝ) (hb : 0 ≤ b) : σ b ≤ κ b :=
    hσ.strictMonoOn.monotoneOn hb (hρ.nonneg hb) (le_add_of_nonneg_right (hk.nonneg hb))
  refine ⟨κ, hκ, hle, ?_⟩
  intro r hr ε hε
  let P := fun S : Set ℝ => ∃ T : ℝ, ∀ b ∈ S, ∀ w, Admissible w → ∀ y, Solution f w y →
    ‖y 0‖ ≤ r → ∀ t ≥ 0, T ≤ t → InputBound w b t → ‖y t‖ ≤ κ b + ε
  have hP : P (Icc 0 r) := by
    apply isCompact_Icc.induction_on (p := P)
    · exact ⟨0, fun _ h => h.elim⟩
    · rintro S S' hsub ⟨T, ht⟩
      exact ⟨T, fun b hb => ht b (hsub hb)⟩
    · rintro S S' ⟨T, ht⟩ ⟨T', ht'⟩
      refine ⟨max T T', fun b hb w hw y hy h0 t hs hT => ?_⟩
      rcases hb with hb | hb
      · exact ht b hb w hw y hy h0 t hs ((le_max_left _ _).trans hT)
      · exact ht' b hb w hw y hy h0 t hs ((le_max_right _ _).trans hT)
    intro b hb
    have hlim := (hκ.continuousOn b hb.1).tendsto
    have hright := hlim.mono_left (nhdsWithin_mono b
      (show Ioi b ⊆ Ici 0 from fun _ h => hb.1.trans (le_of_lt h)))
    obtain ⟨c, hbc, hnear⟩ := ((eventually_mem_nhdsWithin (a := b) (s := Ioi b)).and
      (hright.eventually_lt_const (lt_add_of_pos_right (κ b) hε))).exists
    have hc0 := hb.1.trans_lt (show b < c from hbc)
    have hρc : γ c < ρ c := lt_add_of_pos_left _ hc0
    obtain ⟨M, hM⟩ := excursion_of_gain hf hc hg hc0.le hρc r
    refine ⟨{a | a < c ∧ κ c ≤ κ a + ε}, ?_, M + 1, ?_⟩
    · have he : ∀ᶠ a in 𝓝[Ici 0] b, κ c < κ a + ε :=
        (hlim.add_const ε).eventually_const_lt hnear
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show b < c from hbc)),
        he.filter_mono (nhdsWithin_mono b (show Icc 0 r ⊆ Ici 0 from Icc_subset_Ici_self))] with a ha ha'
      exact ⟨ha, ha'.le⟩
    · intro a ha w hw y hy h0 t ht hT hw'
      have hinput := shrink_bound hw' ha.1.le (le_refl t)
      have hhit : ∃ s ∈ Icc 0 t, ‖y s‖ < ρ c := by
        by_contra! h
        linarith only [hT, hM w hw y hy h0 t ht hinput h, norm_nonneg (y t)]
      obtain ⟨s, hs, hys⟩ := hhit
      have h := hu _ (shift_admissible hw hs.1) _ (shift hs.1 hy) _ (sub_nonneg.mpr hs.2)
        c hc0.le (shift_bound hinput hs.1)
      rw [add_sub_cancel, add_zero] at h
      exact h.trans ((hσ.strictMonoOn.monotoneOn
        ((norm_nonneg _).trans (le_max_left _ _)) (hρ.nonneg hc0.le)
        (max_le hys.le (le_add_of_nonneg_right (hk.nonneg hc0.le)))).trans ha.2)
  obtain ⟨T, hT⟩ := hP
  refine ⟨T, fun w hw y hy h0 t ht hT' b hb hw' => ?_⟩
  rcases le_total b r with h | h
  · exact hT b ⟨hb, h⟩ w hw y hy h0 t ht hT' hw'
  · have he := hu w hw y hy t ht b hb hw'
    rw [max_eq_right (h0.trans h)] at he
    exact he.trans ((hle b hb).trans (le_add_of_nonneg_right hε.le))

end UniformGain

/-- A uniform global bound and a uniform asymptotic gain yield a single KL
transient. The gain used here also dominates the input term in the global bound. -/
theorem isISS_of_uniform_bounds {σ κ : ℝ → ℝ} (hc : ForwardComplete f)
    (hs : IsClassKInf σ) (hu : UniformGlobalStability f σ)
    (hk : IsClassK κ) (hdom : ∀ b ≥ 0, σ b ≤ κ b) (ha : UniformAsymptoticGain f κ) :
    IsISS f := by
  let S := fun T r => insert (0 : ℝ) {v | ∃ u x t b, Admissible u ∧ Solution f u x ∧
    ‖x 0‖ ≤ r ∧ 0 ≤ t ∧ T ≤ t ∧ 0 ≤ b ∧ InputBound u b t ∧ v = ‖x t‖ - κ b}
  have hn (T r) : (S T r).Nonempty := ⟨0, Or.inl rfl⟩
  have hbound (T r) : σ (max 0 r) ∈ upperBounds (S T r) := by
    have hz := hs.nonneg (le_max_left 0 r)
    rintro v (rfl | ⟨w, y, t, b, hw, hy, h0, ht, _, hb, hwb, rfl⟩)
    · exact hz
    have h := hu w hw y hy t ht b hb hwb
    rcases le_total ‖y 0‖ b with h' | h'
    · rw [max_eq_right h'] at h
      exact (sub_nonpos.mpr (h.trans (hdom b hb))).trans hz
    · rw [max_eq_left h'] at h
      exact (sub_le_self _ (hk.nonneg hb)).trans (h.trans
        (hs.strictMonoOn.monotoneOn (norm_nonneg _) (le_max_left 0 r)
          (h0.trans (le_max_right _ _))))
  have hb (T r) : BddAbove (S T r) := ⟨_, hbound T r⟩
  let m := fun T r => sSup (S T r)
  have hm (T) : Monotone (m T) := by
    intro r s hrs
    apply csSup_le (hn T r)
    rintro v (rfl | ⟨w, y, t, b, hw, hy, h0, ht, hT, hb', hwb, rfl⟩)
    · exact le_csSup (hb T s) (Or.inl rfl)
    · exact le_csSup (hb T s) (Or.inr ⟨w, y, t, b, hw, hy, h0.trans hrs, ht, hT, hb', hwb, rfl⟩)
  have hm0 (T r) : 0 ≤ m T r := le_csSup (hb T r) (Or.inl rfl)
  have hant (r) : Antitone (fun T => m T r) := by
    intro s t hst
    apply csSup_le (hn t r)
    rintro v (rfl | ⟨w, y, a, b, hw, hy, h0, ht, hT, hb', hwb, rfl⟩)
    · exact hm0 s r
    · exact le_csSup (hb s r) (Or.inr ⟨w, y, a, b, hw, hy, h0, ht, hst.trans hT, hb', hwb, rfl⟩)
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, m T δ ≤ ε := by
    intro ε he
    obtain ⟨d, hd, hd'⟩ := small hs.toIsClassK he
    refine ⟨d/2, half_pos hd, fun T _ => (csSup_le (hn T _) (hbound T _)).trans ?_⟩
    rw [max_eq_right (half_pos hd).le]
    exact (hd' _ (half_pos hd).le (half_lt_self hd)).le
  have hlim (r) (hr : 0 ≤ r) : Tendsto (fun T => m T r) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a h => Eventually.of_forall fun T => h.trans_le (hm0 T r), ?_⟩
    intro ε he
    obtain ⟨T, hT⟩ := ha r hr _ (half_pos he)
    filter_upwards [eventually_ge_atTop T] with t ht
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply csSup_le (hn t r)
    rintro v (rfl | ⟨w, y, a, b, hw, hy, h0, ha', ht', hb', hwb, rfl⟩)
    · exact (half_pos he).le
    · linarith only [hT w hw y hy h0 a ha' (ht.trans ht') b hb' hwb]
  obtain ⟨β, hβ, hle⟩ := kl_majorant hm hm0 hant hsmall hlim
  refine ⟨hc, β, κ, hβ, hk, fun w hw y hy t ht b hb' hwb => sub_le_iff_le_add.mp ?_⟩
  exact (le_csSup (hb t ‖y 0‖) (Or.inr ⟨w, y, t, b, hw, hy, le_rfl, ht, le_rfl, hb', hwb,
    rfl⟩)).trans (hle t ht _ (norm_nonneg _))

/-- Sontag–Wang (1996). The compactness argument uses properness of the state and
input spaces, available in particular for finite-dimensional real normed spaces. -/
theorem isISS_iff_zero_gas_and_gain [ProperSpace E] [ProperSpace U]
    (hf : LocallyLipschitz (Function.uncurry f)) (hc : ForwardComplete f) :
    IsISS f ↔ GAS (fun p => f p 0) ∧ AsymptoticGain f := by
  refine ⟨IsISS.zero_gas_and_gain, ?_⟩
  rintro ⟨hgas, γ, hk, hg⟩
  have hb : GainBound f γ := by
    intro w hw y hy b hb hw' A hA
    obtain ⟨hbd, hl⟩ := hg w hw y hy b hb hw'
    exact eventually_lt_of_limsup_lt (hl.trans_lt hA) hbd
  obtain ⟨σ, hs, hu⟩ := ugs hf hc hgas hk hb
  obtain ⟨κ, hκ, hdom, ha⟩ := uag hf hc hk hb hs hu
  exact isISS_of_uniform_bounds hc hs hu hκ.toIsClassK hdom ha

section Converse

/-! We use a separate finite-horizon value function at each scale. This avoids
requiring a globally Lipschitz flow or an exponential estimate for the original
system. A flat cutoff after convolution confines each gradient to a compact annulus. -/

private def Signal (u : ℝ → U) (B : ℝ) : Prop :=
  Measurable u ∧ ∀ s ≥ 0, ‖u s‖ ≤ B

private theorem signal_adm (h : Signal u B) : Admissible u :=
  ⟨h.1, fun _ _ => ⟨B, (norm_nonneg _).trans (h.2 _ le_rfl),
    Eventually.of_forall fun _ hs => h.2 _ hs.1⟩⟩

variable {φ : (ℝ → U) → E → ℝ → E} {β : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}

private theorem flow_bound (hφ : Flow f φ) (he : Estimate f β γ) (hu : Signal u B)
    (p : E) (ht : 0 ≤ t) : ‖φ u p t‖ ≤ β ‖p‖ t + γ B := by
  obtain ⟨hx, h0⟩ := hφ _ (signal_adm hu) p
  simpa only [h0] using he _ (signal_adm hu) _ hx t ht B
    ((norm_nonneg _).trans (hu.2 0 le_rfl)) (Eventually.of_forall fun _ hs => hu.2 _ hs.1)

private theorem flow_ball (hφ : Flow f φ) (he : Estimate f β γ) (hb : IsClassKL β)
    (hu : Signal u B) {p : E} {R : ℝ} (hp : ‖p‖ ≤ R) (ht : 0 ≤ t) :
    ‖φ u p t‖ ≤ β R 0 + γ B :=
  (flow_bound hφ he hu p ht).trans (add_le_add_left
    ((kl_bound hb (norm_nonneg _) ht).trans
      ((hb.classK 0 le_rfl).strictMonoOn.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans hp) hp)) _)

variable [ProperSpace E] [ProperSpace U]

private theorem flow_comparison (hf : LocallyLipschitz (Function.uncurry f))
    (hφ : Flow f φ) (he : Estimate f β γ) (hb : IsClassKL β) (B R : ℝ) :
    ∃ K > 0, ∀ u, Signal u B → ∀ p q, ‖p‖ ≤ R → ‖q‖ ≤ R → ∀ t ≥ 0,
      ‖φ u p t - φ u q t‖ ≤ Real.exp (K * t) * ‖p - q‖ := by
  obtain ⟨K, hk, _, hdiff⟩ := field_bounds hf (β R 0 + γ B) B
  have hK := zero_lt_one.trans_le hk
  refine ⟨K, hK, ?_⟩
  intro u hu p q hp hq t ht
  obtain ⟨hx, hx0⟩ := hφ _ (signal_adm hu) p
  obtain ⟨hy, hy0⟩ := hφ _ (signal_adm hu) q
  have h := deviation hK.le (le_refl 0) hx hy ht (Eventually.of_forall fun s hs => by
    simpa only [sub_self, norm_zero] using hdiff _ _ _ _ (flow_ball hφ he hb hu hp hs.1)
      (flow_ball hφ he hb hu hq hs.1) (hu.2 _ hs.1) (hu.2 _ hs.1))
  rwa [hx0, hy0, add_zero] at h

private theorem matching {y : ℝ → E} {v : ℝ → U} (hf : LocallyLipschitz (Function.uncurry f))
    (hx : Solution f u x) (hy : Solution f v y) (h0 : x 0 = y 0)
    (ht : 0 ≤ t) (hu : Signal u B) (he : ∀ s ∈ Ico 0 t, u s = v s) : x t = y t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    ((sol_cont hx).mono Icc_subset_Ici_self)
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    ((sol_cont hy).mono Icc_subset_Ici_self)
  obtain ⟨K, hk, _, hdiff⟩ := field_bounds hf (max M N) B
  have hn : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
  have h := deviation (zero_le_one.trans hk) (le_refl 0) hx hy ht (hn.mono fun s hs hst => by
    rw [← he s ⟨hst.1, lt_of_le_of_ne hst.2 hs⟩]
    simpa only [sub_self, norm_zero] using hdiff _ _ _ _
      ((hM _ hst).trans (le_max_left _ _)) ((hN _ hst).trans (le_max_right _ _))
      (hu.2 _ hst.1) (hu.2 _ hst.1))
  rw [h0, sub_self, norm_zero, add_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

private theorem prepend (hf : LocallyLipschitz (Function.uncurry f)) (hφ : Flow f φ)
    (hu : Signal u B) {v : U} (hv : ‖v‖ ≤ B) {s : ℝ} (hs : 0 ≤ s) (p : E) :
    ∃ w, Signal w B ∧ ∀ t ≥ 0, φ w p (s + t) = φ u (φ (fun _ => v) p s) t := by
  let w := fun r => if r < s then v else u (r - s)
  have hw : Signal w B := by
    refine ⟨Measurable.ite measurableSet_Iio measurable_const
      (hu.1.comp (measurable_id.sub measurable_const)), fun r _ => ?_⟩
    unfold w
    split
    · exact hv
    · rename_i h
      exact hu.2 _ (sub_nonneg.mpr (le_of_not_gt h))
  have hv' : Signal (fun _ => v) B := ⟨measurable_const, fun _ _ => hv⟩
  obtain ⟨hx, hx0⟩ := hφ _ (signal_adm hw) p
  obtain ⟨hy, hy0⟩ := hφ _ (signal_adm hv') p
  have hxy := matching hf hx hy (hx0.trans hy0.symm) hs hw (fun r hr => ite_eq_left hr.2)
  refine ⟨w, hw, fun t ht => ?_⟩
  obtain ⟨hz, hz0⟩ := hφ _ (signal_adm hu) (φ (fun _ => v) p s)
  symm
  refine matching hf hz (shift hs hx) (by rw [hz0, add_zero, hxy]) ht hu ?_
  intro r hr
  simp only [w, ite_eq_right (not_lt.mpr (le_add_of_nonneg_right hr.1)), add_sub_cancel_left]

private def Values (φ : (ℝ → U) → E → ℝ → E) (B H c : ℝ) (p : E) :=
  {a | ∃ w s, Signal w B ∧ s ∈ Icc 0 H ∧ a = ‖φ w p s‖ + c * s}

/-- Finite-horizon value with a linear reward for elapsed time. A trajectory
remaining above the inner cutoff cannot attain its supremum near the horizon. -/
private theorem value_function (hf : LocallyLipschitz (Function.uncurry f)) (hφ : Flow f φ)
    (he : Estimate f β γ) (hb : IsClassKL β) {r : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hsmall : γ B ≤ r / 8) (R : ℝ) :
    ∃ W : E → ℝ, ∃ c > 0,
      (∀ p, ‖p‖ ≤ W p ∧ W p ≤ β ‖p‖ 0 + r / 4) ∧
      (∀ M : ℝ, ∃ L > 0, ∀ p q, ‖p‖ ≤ M → ‖q‖ ≤ M →
        W p - W q ≤ L * ‖p - q‖) ∧
      (∀ p v s, ‖p‖ ≤ R → r / 2 ≤ W p → ‖v‖ ≤ B → s ∈ Icc 0 1 →
        W (φ (fun _ => v) p s) + c * s ≤ W p) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((kl_zero hb (le_max_left 0 R)).eventually_le_const
    (show 0 < r / 8 by positivity))
  let H := max a 0 + 1
  have hH : 0 < H := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  let c := r / 8 / (H + 1)
  have hc : 0 < c := by unfold c; positivity
  have hcost {t : ℝ} (ht : t ≤ H + 1) : c * t ≤ r / 8 :=
    (mul_le_mul_of_nonneg_left ht hc.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  let W := fun p => sSup (Values φ B H c p)
  have hbase (p : E) : ‖p‖ ∈ Values φ B H c p := by
    have hz : Signal (fun _ : ℝ => (0 : U)) B := ⟨measurable_const, fun _ _ => by simpa using hB⟩
    exact ⟨_, 0, hz, ⟨le_rfl, hH.le⟩, by simp [(hφ _ (signal_adm hz) p).2]⟩
  have hu (p) : β ‖p‖ 0 + r / 4 ∈ upperBounds (Values φ B H c p) := by
    rintro _ ⟨u, t, hu, ht, rfl⟩
    linarith only [flow_ball hφ he hb hu (le_refl ‖p‖) ht.1, hsmall,
      hcost (ht.2.trans (le_add_of_nonneg_right zero_le_one))]
  have hbd (p) : BddAbove (Values φ B H c p) := ⟨_, hu p⟩
  refine ⟨W, c, hc, fun p => ⟨le_csSup (hbd p) (hbase p), csSup_le ⟨_, hbase p⟩ (hu p)⟩,
    fun M => ?_, ?_⟩
  · obtain ⟨K, hK, hd⟩ := flow_comparison hf hφ he hb B M
    refine ⟨Real.exp (K * H), Real.exp_pos _, fun p q hp hq => sub_le_iff_le_add.mpr
      (csSup_le ⟨_, hbase p⟩ ?_)⟩
    rintro _ ⟨u, t, hu, ht, rfl⟩
    have hq' : ‖φ u q t‖ + c * t ≤ W q := le_csSup (hbd q) ⟨u, t, hu, ht, rfl⟩
    have hl := (hd _ hu _ _ hp hq t ht.1).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)) (norm_nonneg _))
    linarith only [hq', hl, norm_sub_norm_le (φ u p t) (φ u q t)]
  · intro p v s hp hwp hv hs
    refine le_sub_iff_add_le.mp (csSup_le ⟨_, hbase _⟩ ?_)
    rintro _ ⟨u, t, hu, ht, rfl⟩
    obtain ⟨w, hw, hw'⟩ := prepend hf hφ hu hv hs.1 p
    rw [← hw' t ht.1]
    have hst := add_nonneg hs.1 ht.1
    rcases le_or_gt (s + t) H with hl | hl
    · have h : ‖φ w p (s+t)‖ + c*(s+t) ≤ W p :=
        le_csSup (hbd p) ⟨w, s+t, hw, ⟨hst, hl⟩, rfl⟩
      linarith only [h]
    · have hlate := ha (s+t) (((le_max_left a 0).trans (le_add_of_nonneg_right zero_le_one)).trans hl.le)
      have hm := (hb.classK (s+t) hst).strictMonoOn.monotoneOn (norm_nonneg p)
        (le_max_left 0 R) (hp.trans (le_max_right _ _))
      linarith only [flow_bound hφ he hw p hst, hlate, hm, hsmall, hwp, hr,
        hcost (show s + t ≤ H + 1 by linarith [hs.2, ht.2])]

end Converse

section Smoothing

/-- Positive convolution, including order comparison for translated differences.
The last estimate is used before taking a one-sided directional derivative. -/
private theorem mollify [FiniteDimensional ℝ E] {W : E → ℝ} (hw : Continuous W)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ S : E → ℝ, ContDiff ℝ ∞ S ∧
      (∀ p a, (∀ z, ‖z‖ ≤ δ → a ≤ W (p - z)) → a ≤ S p) ∧
      (∀ p a, (∀ z, ‖z‖ ≤ δ → W (p - z) ≤ a) → S p ≤ a) ∧
      ∀ p q a, (∀ z, ‖z‖ ≤ δ → W (p - z) - W (q - z) ≤ a) → S p - S q ≤ a := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hd, half_lt_self hd⟩
  let w := b.normed μ
  have hsum : ∫ z, w z ∂μ = 1 := b.integral_normed
  have hsup : HasCompactSupport w := b.hasCompactSupport_normed
  have hi : Integrable w μ := b.integrable_normed
  have hpos z : 0 ≤ w z := b.nonneg_normed z
  have hb z (hz : w z ≠ 0) : ‖z‖ ≤ δ := by
    have h : z ∈ Function.support (b.normed μ) := hz
    rw [b.support_normed_eq, mem_ball, dist_zero_right] at h
    exact h.le
  let S := fun p => ∫ z, w z * W (p - z) ∂μ
  have hs : ContDiff ℝ ∞ S :=
    hsup.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed (hw.locallyIntegrable (μ := μ))
  have hint (p) : Integrable (fun z => w z * W (p - z)) μ :=
    hsup.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hi.locallyIntegrable hw p
  have hmono (F G : E → ℝ) (hF : Integrable (fun z => w z * F z) μ)
      (hG : Integrable (fun z => w z * G z) μ) (h : ∀ z, ‖z‖ ≤ δ → F z ≤ G z) :
      (∫ z, w z * F z ∂μ) ≤ ∫ z, w z * G z ∂μ := by
    apply integral_mono hF hG
    intro z
    by_cases hz : w z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (h z (hb z hz)) (hpos z)
  refine ⟨S, hs, fun p a h => ?_, fun p a h => ?_, fun p q a h => ?_⟩
  · simpa only [integral_mul_const, hsum, one_mul] using
      hmono (fun _ => a) (fun z => W (p-z)) (hi.mul_const _) (hint p) h
  · simpa only [integral_mul_const, hsum, one_mul] using
      hmono (fun z => W (p-z)) (fun _ => a) (hint p) (hi.mul_const _) h
  · have hi' : Integrable (fun z => w z * (W (p-z) - W (q-z))) μ := by
      simp_rw [mul_sub]
      exact (hint p).sub (hint q)
    have h' := hmono (fun z => W (p-z) - W (q-z)) (fun _ => a) hi' (hi.mul_const _) h
    simp_rw [mul_sub] at h'
    rwa [integral_sub (hint p) (hint q), integral_mul_const, hsum, one_mul] at h'

private theorem directional {S : E → ℝ} (hs : ContDiff ℝ ∞ S) (p v : E) {a : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), S (p + t • v) - S p ≤ t * a) :
    fderiv ℝ S p v ≤ a := by
  have hd : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hd' : HasDerivAt (fun t : ℝ => S (p + t • v)) (fderiv ℝ S p v) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd)
  apply le_of_tendsto (hd'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ (show 0 < t from ht'), mul_comm]
  exact ht

private def OnBalls (W : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ L > 0, ∀ p q, ‖p‖ ≤ M → ‖q‖ ≤ M → W p - W q ≤ L * ‖p - q‖

omit [NormedSpace ℝ E] in
private theorem balls_continuous {W : E → ℝ} (hw : OnBalls W) : Continuous W := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨L, hL, h⟩ := hw (‖p‖ + 1)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL), fun q hq => ?_⟩
  rw [dist_eq_norm, lt_min_iff] at hq
  have hq' : ‖q‖ ≤ ‖p‖ + 1 := by linarith [norm_sub_norm_le q p, hq.1]
  have hp := (lt_add_one ‖p‖).le
  have hl := (lt_div_iff₀' hL).mp hq.2
  rw [Real.dist_eq, abs_lt]
  have h' := h p q hp hq'
  rw [norm_sub_rev] at h'
  exact ⟨by linarith, (h q p hq' hp).trans_lt hl⟩

variable [ProperSpace U] [FiniteDimensional ℝ E]
  {φ : (ℝ → U) → E → ℝ → E} {β : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}

private theorem smooth_value (hf : LocallyLipschitz (Function.uncurry f)) (hφ : Flow f φ)
    (he : Estimate f β γ) (hb : IsClassKL β) {r D : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hsmall : γ B ≤ r / 8) :
    ∃ S : E → ℝ, ∃ c > 0, ContDiff ℝ ∞ S ∧
      (∀ p, ‖p‖ - r/8 ≤ S p) ∧
      (∀ p, ‖p‖ ≤ D + r → S p ≤ β ‖p‖ 0 + r/2) ∧
      ∀ p v, r ≤ S p → S p ≤ D → ‖v‖ ≤ B → fderiv ℝ S p (f p v) ≤ -c := by
  let R := D + r + 1
  obtain ⟨W, c, hc, hw, hL, hdec⟩ := value_function hf hφ he hb hr hB hsmall R
  let M := max (R + 1) (β R 0 + γ B)
  have hR : R + 1 ≤ M := le_max_left _ _
  obtain ⟨K, hK, hv, hdiff⟩ := field_bounds hf M B
  obtain ⟨L, hl, hlip⟩ := hL M
  have hk : 0 < K := zero_lt_one.trans_le hK
  let δ := min (min 1 (r/8)) (min (r/8/L) (c/4/L/K))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hd' : δ ≤ r/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hlδ : L * δ ≤ r/8 :=
    (le_div_iff₀' hl).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hkδ : L * (K * δ) ≤ c/4 :=
    (le_div_iff₀' hl).mp ((le_div_iff₀' hk).mp ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨S, hs, hlow, hup, hsub⟩ := mollify (balls_continuous hL) hδ
  have hlow' p : ‖p‖ - r/8 ≤ S p := by
    apply hlow
    intro z hz
    exact (sub_le_sub_left (hz.trans hd') _).trans ((norm_sub_norm_le p z).trans (hw _).1)
  have hzbound (p : E) (hp : ‖p‖ ≤ D + r) (z : E) (hz : ‖z‖ ≤ δ) :
      ‖p-z‖ ≤ R := (norm_sub_le _ _).trans (add_le_add hp (hz.trans hd))
  have hnear p (hp : ‖p‖ ≤ D + r) : S p ≤ W p + r/8 := by
    apply hup
    intro z hz
    have he' := hlip (p-z) p ((hzbound p hp z hz).trans (by linarith))
      (by unfold R at hR; linarith)
    rw [sub_right_comm, sub_self, zero_sub, norm_neg] at he'
    linarith only [he', hlδ, mul_le_mul_of_nonneg_left hz hl.le]
  refine ⟨S, c/2, half_pos hc, hs, hlow', fun p hp => ?_, ?_⟩
  · linarith only [hnear p hp, (hw p).2, hr]
  intro p v hsp hsp' hv'
  have hp : ‖p‖ ≤ D + r := by linarith only [hlow' p, hsp', hr]
  have hpM : ‖p‖ ≤ M := by unfold R at hR; linarith
  apply directional hs
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (div_pos hδ hk))] with s hst
  obtain ⟨hs0, hs1⟩ := show 0 < s ∧ s ≤ min 1 (δ/K) from hst
  have hsk := (le_div_iff₀ hk).mp (le_min_iff.mp hs1).2
  apply hsub
  intro z hz
  let q := p - z
  have hq : ‖q‖ ≤ R := hzbound p hp z hz
  have hqM : ‖q‖ ≤ M := by linarith
  have hwq : r/2 ≤ W q := by
    have h := hlip p (p-z) hpM hqM
    rw [sub_sub_cancel] at h
    change r / 2 ≤ W (p - z)
    linarith only [h, hlδ, hnear p hp, hsp, hr, mul_le_mul_of_nonneg_left hz hl.le]
  let y := φ (fun _ => v) q
  have hvb : Signal (fun _ => v) B := ⟨measurable_const, fun _ _ => hv'⟩
  obtain ⟨hy, hy0⟩ := hφ _ (signal_adm hvb) q
  have hym a (ha : 0 ≤ a) : ‖y a‖ ≤ M :=
    (flow_ball hφ he hb hvb hq ha).trans (le_max_right _ _)
  have hclose a (ha : a ∈ Icc 0 s) : ‖y a - q‖ ≤ δ := by
    have h := vector_increment ha.1 hk.le (sol_ac hy ha.1) (v := fun t => f (y t) v)
      (hy.2.mono fun t ht ht' => ⟨ht ht'.1, hv _ _ (hym t ht'.1) hv'⟩)
    rw [hy0, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_right ha.2 hk.le).trans hsk)
  let g := fun a : ℝ => q + a • f p v
  have hgc : ContDiff ℝ 1 g := by unfold g; fun_prop
  have herror : ‖y s - g s‖ ≤ s * (K * (2*δ)) := by
    have h := vector_increment hs0.le (by positivity : 0 ≤ K * (2*δ))
      ((sol_ac hy hs0.le).sub hgc.contDiffOn.absolutelyContinuousOnInterval)
      (v := fun t => f (y t) v - f p v) (by
        filter_upwards [hy.2] with a ha hat
        have hgd : HasDerivAt g (f p v) a := by
          simpa [g] using ((hasDerivAt_id' a).smul_const (f p v)).const_add q
        refine ⟨(ha hat.1).sub hgd, (hdiff _ _ _ _ (hym a hat.1) hpM hv' hv').trans ?_⟩
        rw [sub_self, norm_zero, add_zero]
        apply mul_le_mul_of_nonneg_left _ hk.le
        have hqp : ‖q-p‖ ≤ δ := by simpa [q, sub_right_comm p z p] using hz
        linarith only [norm_sub_le_norm_sub_add_norm_sub (y a) q p, hclose a hat, hqp])
    simpa [g, hy0, y] using h
  have hgm : ‖g s‖ ≤ M := by
    apply (norm_add_le q _).trans
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    linarith only [hq, hR, hd, hsk, mul_le_mul_of_nonneg_left (hv _ _ hpM hv') hs0.le]
  have hdiff' := hlip (g s) (y s) hgm (hym _ hs0.le)
  rw [norm_sub_rev] at hdiff'
  have hfall : W (y s) + c * s ≤ W q :=
    hdec q v s hq hwq hv' ⟨hs0.le, (le_min_iff.mp hs1).1⟩
  rw [add_sub_right_comm]
  change W (g s) - W q ≤ _
  linarith only [hdiff', hfall, mul_le_mul_of_nonneg_left herror hl.le,
    mul_le_mul_of_nonneg_left hkδ hs0.le]

end Smoothing

section Annuli

private theorem cutoff {r D : ℝ} (hr : 0 < r) (hD : 4 * r ≤ D) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ s, 0 ≤ G s) ∧ (∀ s ≤ r, G s = 0) ∧
      (∀ s ≥ D, G s = G D) ∧ (∀ s ≥ 7*r/4, r/4 ≤ G s) ∧ (∀ s, 0 ≤ deriv G s) ∧
      (∀ s, deriv G s ≠ 0 → r ≤ s ∧ s ≤ D) ∧
      ∀ s, 3*r/2 ≤ s → s ≤ D-r → deriv G s = 1 := by
  let b := fun t => Real.smoothTransition ((t-r)/(r/2)) * Real.smoothTransition ((D-t)/r)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hb0 t (ht : t ≤ r) : b t = 0 := by
    unfold b
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (half_pos hr).le), zero_mul]
  have hbD t (ht : D ≤ t) : b t = 0 := by
    unfold b
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr.le), mul_zero]
  have hb1 t (ht : 3*r/2 ≤ t) (ht' : t ≤ D-r) : b t = 1 := by
    unfold b
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos hr)).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith)), mul_one]
  let G := fun s => ∫ t in r..s, b t
  have hd (s) : HasDerivAt G (b s) s :=
    intervalIntegral.integral_hasDerivAt_right (hb.continuous.intervalIntegrable _ _)
      (hb.continuous.stronglyMeasurableAtFilter _ _) hb.continuous.continuousAt
  have hder : deriv G = b := funext fun s => (hd s).deriv
  have hg : Differentiable ℝ G := fun s => (hd s).differentiableAt
  have hn s : 0 ≤ deriv G s := by
    rw [hder]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hm := monotone_of_deriv_nonneg hg hn
  have hz (s) (hs : s ≤ r) : G s = 0 := by
    have h := intervalIntegral.integral_congr (μ := volume) (a := r) (b := s)
      (f := b) (g := fun _ => 0) (by rw [uIcc_of_ge hs]; exact fun t ht => hb0 t ht.2)
    simpa [G] using h
  have hpos s : 0 ≤ G s := by
    rcases le_total s r with h | h
    · exact (hz s h).ge
    · exact (hz r le_rfl).ge.trans (hm h)
  refine ⟨G, contDiff_infty_iff_deriv.mpr ⟨hg, by rwa [hder]⟩, hpos, hz, ?_, ?_, hn, ?_, ?_⟩
  · intro s hs
    have h := intervalIntegral.integral_congr (μ := volume) (a := D) (b := s)
      (f := b) (g := fun _ => 0) (by rw [uIcc_of_le hs]; exact fun t ht => hbD t ht.1)
    apply sub_eq_zero.mp
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hb.continuous.intervalIntegrable _ _)
      (hb.continuous.intervalIntegrable _ _), h]
    simp
  · intro s hs
    apply le_trans _ (hm hs)
    have he : G (7*r/4) - G (3*r/2) = r/4 := by
      unfold G
      rw [intervalIntegral.integral_interval_sub_left (hb.continuous.intervalIntegrable _ _)
        (hb.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_congr (g := fun _ => 1) (by
          rw [uIcc_of_le (by linarith : 3*r/2 ≤ 7*r/4)]
          exact fun t ht => hb1 t ht.1 (by linarith [ht.2])),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith only [he, hpos (3*r/2)]
  · rw [hder]
    exact fun s h => ⟨le_of_not_gt fun h' => h (hb0 s h'.le),
      le_of_not_gt fun h' => h (hbD s h'.le)⟩
  · rwa [hder]

private structure Layer (f : E → U → E) (A χ : ℝ → ℝ) (r : ℝ) (V : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  flat : ∃ C D, ∀ p, D < ‖p‖ → V p = C
  nonneg : ∀ p, 0 ≤ V p
  vanishes : ∀ p, A ‖p‖ ≤ r → V p = 0
  lower : ∀ p, 2 * r ≤ ‖p‖ → r ≤ V p
  descent : ∀ p v, χ ‖v‖ ≤ ‖p‖ → fderiv ℝ V p (f p v) ≤ 0
  strict : ∀ p v, χ ‖v‖ ≤ ‖p‖ → 2 * r ≤ ‖p‖ → ‖p‖ ≤ 4 * r →
    fderiv ℝ V p (f p v) ≤ -r

private theorem add_linear {g : ℝ → ℝ} (hg : IsClassK g) {k : ℝ} (hk : 0 < k) :
    IsClassKInf (fun r => g r + k*r) := by
  have h := isClassKInf_linear hk
  exact ⟨⟨by simp [hg.zero_eq], hg.continuousOn.add h.continuousOn,
    fun _ ha _ hb hab => add_lt_add (hg.strictMonoOn ha hb hab) (h.strictMonoOn ha hb hab)⟩,
    tendsto_atTop_mono' _ ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr =>
      le_add_of_nonneg_left (hg.nonneg hr)) h.tendsto_atTop⟩

private theorem layers [FiniteDimensional ℝ E] [ProperSpace U]
    (hf : LocallyLipschitz (Function.uncurry f)) (h : IsISS f) :
    ∃ A χ, IsClassKInf A ∧ IsClassKInf χ ∧
      ∀ r > 0, ∃ V, Layer f A χ r V := by
  obtain ⟨hc, β, γ, hb, hg, he⟩ := h
  obtain ⟨φ, hφ⟩ := flow_exists hc
  let A := fun s => 2 * (β s 0 + 1*s)
  have ha : IsClassKInf A := (isClassKInf_linear (by norm_num : (0:ℝ)<2)).comp
    (add_linear (hb.classK 0 le_rfl) one_pos)
  let g := fun s => 8 * (γ s + 1*s)
  have hgi : IsClassKInf g := (isClassKInf_linear (by norm_num : (0:ℝ)<8)).comp
    (add_linear hg one_pos)
  let F := fun s => β (4*s) 0 + 10*s
  have hF : IsClassKInf F := add_linear
    ((hb.classK 0 le_rfl).comp (isClassKInf_linear (by norm_num : (0:ℝ)<4)).toIsClassK)
    (by norm_num : (0:ℝ)<10)
  refine ⟨A, F ∘ g, ha, hF.comp hgi, fun r hr => ?_⟩
  let B := gainInverse g r
  have hB : 0 ≤ B := (gainInverse_classKInf hgi).nonneg hr.le
  have heq : 8 * (γ B + 1*B) = r := apply_gainInverse hgi hr.le
  let D := β (4*r) 0 + 8*r
  have hD : 4*r ≤ D := by
    unfold D
    linarith only [(hb.classK 0 le_rfl).nonneg (show 0 ≤ 4*r by positivity), hr]
  obtain ⟨S, c, hc', hS, hlow, hup, hd⟩ :=
    smooth_value (D := D) hf hφ he hb hr hB (by linarith only [heq, hB])
  obtain ⟨G, hG, hn, hz, hflat, hpos, hder, hactive, hone⟩ := cutoff hr hD
  let a := 4 + r/c
  have hap : 0 < a := by unfold a; positivity
  let V := fun p => a * G (S p)
  have hderV (p : E) (y : E) :
      fderiv ℝ V p y = a * (deriv G (S p) * fderiv ℝ S p y) := by
    have h := (((hG.differentiable (by simp) (S p)).hasDerivAt.comp_hasFDerivAt p
      (hS.differentiable (by simp) p).hasFDerivAt).const_mul a).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L y) h
  have hdec p v (hv : (F ∘ g) ‖v‖ ≤ ‖p‖) (hl : r ≤ S p) (hu : S p ≤ D) :
      fderiv ℝ S p (f p v) ≤ -c := by
    have hfr : ‖p‖ ≤ F r := by
      change ‖p‖ ≤ β (4*r) 0 + 10*r
      unfold D at hu
      linarith only [hlow p, hu, hr]
    have hgr := (hF.strictMonoOn.le_iff_le (hgi.nonneg (norm_nonneg v)) hr.le).mp (hv.trans hfr)
    exact hd p v hl hu (inv_bound hgi (norm_nonneg v) hgr)
  refine ⟨V, (hG.comp hS).const_smul a, ⟨a * G D, D + r, fun p hp => ?_⟩,
    fun p => mul_nonneg hap.le (hn _), ?_, ?_, ?_, ?_⟩
  · unfold V
    rw [hflat (S p) (by linarith only [hp, hlow p, hr])]
  · intro p hp
    unfold A at hp
    have hβ := (hb.classK 0 le_rfl).nonneg (norm_nonneg p)
    change 0 ≤ β ‖p‖ 0 at hβ
    unfold V
    rw [hz (S p) (by linarith only [hup p (by linarith), hp, norm_nonneg p]), mul_zero]
  · intro p hp
    have h1 : 7*r/4 ≤ S p := by linarith only [hlow p, hp, hr]
    have h2 : 4 ≤ a := le_add_of_nonneg_right (div_nonneg hr.le hc'.le)
    exact (show r ≤ 4 * (r / 4) by linarith).trans (mul_le_mul h2 (hpos _ h1)
      (by positivity) hap.le)
  · intro p v hv
    rw [hderV]
    by_cases hzero : deriv G (S p) = 0
    · rw [hzero, zero_mul, mul_zero]
    have hmem := hactive _ hzero
    exact mul_nonpos_of_nonneg_of_nonpos hap.le (mul_nonpos_of_nonneg_of_nonpos
      (hder _) ((hdec p v hv hmem.1 hmem.2).trans (neg_nonpos.mpr hc'.le)))
  · intro p v hv h1 h2
    have h3 : 3*r/2 ≤ S p := by linarith only [hlow p, h1, hr]
    have h4 : S p ≤ D-r := by
      have hm : β ‖p‖ 0 ≤ β (4*r) 0 := (hb.classK 0 le_rfl).strictMonoOn.monotoneOn
        (norm_nonneg _) (by positivity : 0 ≤ 4*r) h2
      have hu := hup p (by linarith)
      unfold D
      linarith only [hu, hm, hr]
    rw [hderV, hone _ h3 h4, one_mul]
    apply (mul_le_mul_of_nonneg_left (hdec p v hv (by linarith) (by linarith)) hap.le).trans
    unfold a
    rw [mul_neg, add_mul, div_mul_cancel₀ _ hc'.ne']
    linarith

end Annuli

section Series

omit [MeasurableSpace U]

variable {A χ : ℝ → ℝ} {r : ℕ → ℝ} {V : ℕ → E → ℝ}

private theorem scale_layer [ProperSpace E] {W : E → ℝ} {a : ℝ}
    (h : Layer f A χ a W) (n : ℕ) : ∃ c : ℝ, 0 < c ∧
      ∀ k ≤ n + 1, ∀ p, ‖iteratedFDeriv ℝ k (c • W) p‖ ≤ (1/2 : ℝ)^n := by
  obtain ⟨C, D, hflat⟩ := h.flat
  have hb (k : ℕ) : ∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ k W p‖ ≤ M := by
    have hc := h.smooth.continuous_iteratedFDeriv (m := k) (by simp)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) D).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M ‖C‖, fun p => ?_⟩
    rcases le_or_gt ‖p‖ D with hp | hp
    · exact (hM _ (mem_closedBall.mpr (by rwa [dist_zero_right]))).trans (le_max_left _ _)
    have he : W =ᶠ[𝓝 p] (fun _ => C) :=
      (continuous_norm.continuousAt.eventually_const_lt hp).mono fun q hq => hflat q hq
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    by_cases hk : k = 0
    · rw [hk, norm_iteratedFDeriv_zero]
      exact le_max_right _ _
    · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans (le_max_right _ _)
  choose M hM using hb
  obtain ⟨j, _, hj⟩ := (Finset.range (n+2)).exists_max_image M (by simp)
  let L := max 1 (M j)
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let c := (1/2 : ℝ)^n / L
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, fun k hk p => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.smooth.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg hc.le]
  exact (mul_le_mul_of_nonneg_left ((hM k p).trans
    ((hj k (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))) hc.le).trans_eq
    (div_mul_cancel₀ _ hl.ne')

/-- Diagonal weights give summable bounds on derivatives of every fixed order.
In particular this proves smoothness at zero without a punctured-space extension. -/
private theorem weighted_series [ProperSpace E] (h : ∀ n, Layer f A χ (r n) (V n)) :
    ∃ (c : ℕ → ℝ) (W : E → ℝ), (∀ n, 0 < c n) ∧ ContDiff ℝ ∞ W ∧
      (∀ p, HasSum (fun n => c n * V n p) (W p)) ∧
      ∀ p y, HasSum (fun n => c n * fderiv ℝ (V n) p y) (fderiv ℝ W p y) := by
  choose c hc hbd using fun n => scale_layer (h n) n
  let F := fun n => c n • V n
  let w := fun n : ℕ => (1/2 : ℝ)^n
  have hw : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hF n : ContDiff ℝ ∞ (F n) := (h n).smooth.const_smul (c n)
  have hS p : Summable (fun n => F n p) := hw.of_norm_bounded fun n => by
    simpa only [norm_iteratedFDeriv_zero] using hbd n 0 (Nat.zero_le _) p
  have hD n p : ‖fderiv ℝ (F n) p‖ ≤ w n := by
    simpa only [norm_iteratedFDeriv_one] using hbd n 1 (by omega) p
  have hd n p := ((hF n).differentiable (by simp) p).hasFDerivAt
  let W := fun p => ∑' n, F n p
  refine ⟨c, W, hc, contDiff_tsum_of_eventually (v := fun _ => w) hF (fun _ _ => hw) ?_,
    fun p => (hS p).hasSum, ?_⟩
  · intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop k).mono fun n hn => hbd n k (by omega)
  · intro p y
    have hder : fderiv ℝ W p = ∑' n, fderiv ℝ (F n) p :=
      (hasFDerivAt_tsum hw hd hD (hS 0) p).fderiv
    rw [hder]
    have hsum : Summable (fun n => fderiv ℝ (F n) p) :=
      hw.of_norm_bounded fun n => hD n p
    have he n : fderiv ℝ (F n) p = c n • fderiv ℝ (V n) p :=
      (((h n).smooth.differentiable (by simp) p).hasFDerivAt.const_smul (c n)).fderiv
    have hsum' := hsum.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ y)
    simp_rw [he] at hsum' ⊢
    exact hsum'

private theorem outer_series (ha : IsClassKInf A)
    (h : ∀ n : ℕ, Layer f A χ (n+1) (V n)) :
    ∃ W : E → ℝ, ContDiff ℝ ∞ W ∧ (∀ p, HasSum (fun n => V n p) (W p)) ∧
      ∀ p y, HasSum (fun n => fderiv ℝ (V n) p y) (fderiv ℝ W p y) := by
  let W := fun p => ∑' n, V n p
  have hloc (p : E) : ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ n ≥ N, V n q = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (A (‖p‖ + 1))
    refine ⟨N, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually_le_const (lt_add_one ‖p‖)] with q hq n hn
    exact (h n).vanishes q ((ha.strictMonoOn.monotoneOn (norm_nonneg _)
      (by positivity : 0 ≤ ‖p‖+1) hq).trans
      (hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))))
  have hpart (p : E) : ∃ N : ℕ,
      W =ᶠ[𝓝 p] (fun q => ∑ n ∈ Finset.range N, V n q) ∧
      ∀ n ≥ N, V n =ᶠ[𝓝 p] (fun _ => 0) := by
    obtain ⟨N, hN⟩ := hloc p
    exact ⟨N, hN.mono fun _ hq => tsum_eq_sum fun n hn => hq n
      (le_of_not_gt (mt Finset.mem_range.mpr hn)),
      fun n hn => hN.mono fun _ hq => hq n hn⟩
  refine ⟨W, contDiff_iff_contDiffAt.mpr (fun p => ?_), fun p => ?_, fun p y => ?_⟩
  · obtain ⟨N, he, _⟩ := hpart p
    exact (ContDiff.sum (s := Finset.range N) (f := V)
      (fun n _ => (h n).smooth)).contDiffAt.congr_of_eventuallyEq he
  · obtain ⟨N, he, hz⟩ := hpart p
    rw [he.eq_of_nhds]
    exact hasSum_sum_of_ne_finset_zero fun n hn =>
      (hz n (le_of_not_gt (mt Finset.mem_range.mpr hn))).eq_of_nhds
  · obtain ⟨N, he, hz⟩ := hpart p
    rw [he.fderiv_eq, fderiv_fun_sum (fun i _ => (h i).smooth.differentiable (by simp) _),
      sum_apply]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [(hz n (le_of_not_gt (mt Finset.mem_range.mpr hn))).fderiv_eq, fderiv_const_apply]
    rfl

private theorem hasSum_single {a : ℕ → ℝ} {b : ℝ} (hs : HasSum a b)
    (ha : ∀ n, 0 ≤ a n) (i) : a i ≤ b :=
  (hs.summable.le_tsum i fun n _ => ha n).trans_eq hs.tsum_eq

private theorem hasSum_single_neg {a : ℕ → ℝ} {b : ℝ} (hs : HasSum a b)
    (ha : ∀ n, a n ≤ 0) (i) : b ≤ a i :=
  neg_le_neg_iff.mp (hasSum_single hs.neg (fun n => neg_nonneg.mpr (ha n)) i)

end Series

section Assembly

private theorem outer_index {s : ℝ} (hs : 2 ≤ s) :
    ∃ n : ℕ, 2 * ((n:ℝ)+1) ≤ s ∧ s ≤ 4 * ((n:ℝ)+1) := by
  have hpos : 0 < ⌊s/2⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hl := Nat.floor_le (show 0 ≤ s/2 by linarith)
  have hu := Nat.lt_floor_add_one (s/2)
  rw [hn, Nat.cast_succ] at hl hu
  exact ⟨n, by linarith, by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩

private theorem inner_index {s ε : ℝ} (he : 0 < ε) (hs : ε ≤ s) (hs' : s ≤ 2) :
    ∃ n : ℕ, n ≤ ⌈2/ε⌉₊ ∧ 2 * (1 / ((n:ℝ)+1)) ≤ s ∧ s ≤ 4 * (1 / ((n:ℝ)+1)) := by
  have hp := he.trans_le hs
  have hpos : 0 < ⌈2/s⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hl := Nat.le_ceil (2/s)
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 2/s by positivity)
  have hle : ⌈2/s⌉₊ ≤ ⌈2/ε⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num) he hs)
  rw [hn, Nat.cast_succ] at hl hu
  rw [hn] at hle
  refine ⟨n, by omega, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    linarith only [(div_le_iff₀ hp).mp hl]
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    have hu' : (n:ℝ) < 2/s := by linarith
    linarith only [(lt_div_iff₀ hp).mp hu', hs']

omit [MeasurableSpace U] in
private theorem assemble [ProperSpace E] {A χ : ℝ → ℝ} (ha : IsClassKInf A)
    (h : ∀ r > 0, ∃ V, Layer f A χ r V) :
    ∃ W : E → ℝ, ContDiff ℝ ∞ W ∧ W 0 = 0 ∧
      (∀ p v, χ ‖v‖ ≤ ‖p‖ → 0 ≤ min (W p) (-fderiv ℝ W p (f p v))) ∧
      (∀ p v, χ ‖v‖ ≤ ‖p‖ → 2 ≤ ‖p‖ →
        ‖p‖/4 ≤ min (W p) (-fderiv ℝ W p (f p v))) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ p v, χ ‖v‖ ≤ ‖p‖ → ε ≤ ‖p‖ →
        δ ≤ min (W p) (-fderiv ℝ W p (f p v)) := by
  let r := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  choose V hV using fun n => h (r n) (hr n)
  choose U' hU using fun n : ℕ => h (n + 1) (by positivity)
  obtain ⟨c, W, hc, hW, hw, hwd⟩ := weighted_series hV
  obtain ⟨Y, hY, hy, hyd⟩ := outer_series ha hU
  let G := W + Y
  have hG : ContDiff ℝ ∞ G := hW.add hY
  have hder p v : fderiv ℝ G p v = fderiv ℝ W p v + fderiv ℝ Y p v := by
    rw [show G = W + Y from rfl, fderiv_add
      (hW.differentiable (by simp) p) (hY.differentiable (by simp) p)]
    rfl
  have hz : G 0 = 0 := by
    have hv0 n : V n 0 = 0 := (hV n).vanishes _ (by rw [norm_zero, ha.zero_eq]; exact (hr n).le)
    have hu0 n : U' n 0 = 0 := (hU n).vanishes _ (by rw [norm_zero, ha.zero_eq]; positivity)
    simp only [G, Pi.add_apply, ← (hw 0).tsum_eq, ← (hy 0).tsum_eq, hv0, hu0,
      mul_zero, tsum_zero, add_zero]
  have hvn p n : 0 ≤ c n * V n p := mul_nonneg (hc n).le ((hV n).nonneg _)
  have hyn p n : 0 ≤ U' n p := (hU n).nonneg _
  have hw0 p : 0 ≤ W p := (hw p).nonneg (hvn p)
  have hy0 p : 0 ≤ Y p := (hy p).nonneg (hyn p)
  have hvd p v (hv : χ ‖v‖ ≤ ‖p‖) n :
      c n * fderiv ℝ (V n) p (f p v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc n).le ((hV n).descent _ _ hv)
  have hyd' p v (hv : χ ‖v‖ ≤ ‖p‖) n : fderiv ℝ (U' n) p (f p v) ≤ 0 :=
    (hU n).descent _ _ hv
  have hw1 p v (hv : χ ‖v‖ ≤ ‖p‖) : fderiv ℝ W p (f p v) ≤ 0 :=
    (hasSum_single_neg (hwd p _) (hvd p v hv) 0).trans (hvd p v hv 0)
  have hy1 p v (hv : χ ‖v‖ ≤ ‖p‖) : fderiv ℝ Y p (f p v) ≤ 0 :=
    (hasSum_single_neg (hyd p _) (hyd' p v hv) 0).trans (hyd' p v hv 0)
  have hlarge p v (hv : χ ‖v‖ ≤ ‖p‖) (hp : 2 ≤ ‖p‖) :
      ‖p‖/4 ≤ min (G p) (-fderiv ℝ G p (f p v)) := by
    obtain ⟨n, hn, hn'⟩ := outer_index hp
    rw [hder]
    change ‖p‖/4 ≤ min (W p + Y p) _
    apply le_min
    · linarith only [hn', hw0 p, hasSum_single (hy p) (hyn p) n, (hU n).lower p hn]
    · linarith only [hn', hw1 p v hv, hasSum_single_neg (hyd p _) (hyd' p v hv) n,
        (hU n).strict _ _ hv hn hn']
  refine ⟨G, hG, hz, fun p v hv => ?_, hlarge, ?_⟩
  · rw [hder]
    exact le_min (add_nonneg (hw0 p) (hy0 p))
      (neg_nonneg.mpr (add_nonpos (hw1 p v hv) (hy1 p v hv)))
  intro ε hε
  obtain ⟨i, _, hi⟩ := (Finset.range (⌈2/ε⌉₊ + 1)).exists_min_image (fun n => c n * r n)
    (by simp)
  refine ⟨min (1/2) (c i * r i), lt_min (by norm_num) (mul_pos (hc i) (hr i)), fun p v hv hp => ?_⟩
  rcases le_total 2 ‖p‖ with hl | hl
  · exact (min_le_left _ _).trans ((show 1/2 ≤ ‖p‖/4 by linarith).trans (hlarge p v hv hl))
  obtain ⟨n, hn, hn1, hn2⟩ := inner_index hε hp hl
  apply (min_le_right _ _).trans
  apply (hi n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
  rw [hder]
  change c n * r n ≤ min (W p + Y p) _
  apply le_min
  · linarith only [hy0 p, hasSum_single (hw p) (hvn p) n,
      mul_le_mul_of_nonneg_left ((hV n).lower p hn1) (hc n).le]
  · linarith only [hy1 p v hv, hasSum_single_neg (hwd p _) (hvd p v hv) n,
      mul_le_mul_of_nonneg_left ((hV n).strict _ _ hv hn1 hn2) (hc n).le]

/-- A relation bounded on bounded sets and small near zero has a K-infinity
majorant. Applied with the variables interchanged it also gives minorants. -/
private theorem relation_bound (P : ℝ → ℝ → Prop)
    (hb : ∀ b ≥ 0, ∃ M, ∀ x y, P x y → x ≤ b → y ≤ M)
    (hs : ∀ ε > 0, ∃ δ > 0, ∀ x y, P x y → x ≤ δ → y ≤ ε) :
    ∃ α, IsClassKInf α ∧ ∀ x y, 0 ≤ x → P x y → y ≤ α x := by
  let S := fun r => insert (0 : ℝ) {y | ∃ x, P x y ∧ x ≤ r}
  let m := fun r => sSup (S r)
  have hn r : (S r).Nonempty := ⟨0, Or.inl rfl⟩
  have hbd r : BddAbove (S r) := by
    obtain ⟨M, hM⟩ := hb _ (le_max_left 0 r)
    refine ⟨max 0 M, ?_⟩
    rintro y (rfl | ⟨x, h, hx⟩)
    · exact le_max_left _ _
    · exact (hM x y h (hx.trans (le_max_right _ _))).trans (le_max_right _ _)
  have hm : Monotone m := by
    intro a b hab
    apply csSup_le (hn a)
    rintro y (rfl | ⟨x, h, hx⟩)
    · exact le_csSup (hbd b) (Or.inl rfl)
    · exact le_csSup (hbd b) (Or.inr ⟨x, h, hx.trans hab⟩)
  have hm0 r (_ : 0 ≤ r) : 0 ≤ m r := le_csSup (hbd r) (Or.inl rfl)
  have hsmall : ∀ ε > 0, ∃ δ > 0, m δ ≤ ε := by
    intro ε he
    obtain ⟨δ, hd, hδ⟩ := hs ε he
    refine ⟨δ, hd, csSup_le (hn δ) ?_⟩
    rintro y (rfl | ⟨x, h, hx⟩)
    · exact he.le
    · exact hδ x y h hx
  refine ⟨_, avg_class hm hm0 hsmall one_pos, fun x y hx h => ?_⟩
  exact (le_csSup (hbd x) (Or.inr ⟨x, h, le_rfl⟩)).trans
    ((avg_bounds hm hx).1.trans (le_add_of_nonneg_right (by positivity)))

/-- Smooth converse Lyapunov theorem. Near zero a diagonal series controls
all derivative orders. At infinity a locally finite sum ensures properness.
A common K-infinity function bounds both energy and dissipation from below. -/
theorem IsISS.exists_smoothLyapunov [FiniteDimensional ℝ E] [ProperSpace U]
    (h : IsISS f) (hf : LocallyLipschitz (Function.uncurry f)) :
    ∃ V, SmoothLyapunov f V := by
  obtain ⟨A, χ, ha, hk, hl⟩ := layers hf h
  obtain ⟨W, hw, h0, hn, hlarge, hsmall⟩ := assemble ha hl
  let P := fun x y => ∃ p : E, x = ‖p‖ ∧ y = W p
  have hpb (b : ℝ) (_ : 0 ≤ b) : ∃ M, ∀ x y, P x y → x ≤ b → y ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) b).exists_bound_of_continuousOn
      hw.continuous.continuousOn
    refine ⟨M, ?_⟩
    rintro _ _ ⟨p, rfl, rfl⟩ hp
    exact (le_abs_self _).trans (hM p (mem_closedBall.mpr (by rwa [dist_zero_right])))
  have hps (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x y, P x y → x ≤ δ → y ≤ ε := by
    obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hw.continuous.continuousAt (x := 0)) ε he
    refine ⟨δ/2, half_pos hd, ?_⟩
    rintro _ _ ⟨p, rfl, rfl⟩ hp
    have h := hδ (x := p) (by rw [dist_zero_right]; exact hp.trans_lt (half_lt_self hd))
    rw [h0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  obtain ⟨D, hd, hup⟩ := relation_bound P hpb hps
  let Q := fun x y => ∃ p v, χ ‖v‖ ≤ ‖p‖ ∧ x = min (W p) (-fderiv ℝ W p (f p v)) ∧ y = ‖p‖
  have hqb (b : ℝ) (_ : 0 ≤ b) : ∃ M, ∀ x y, Q x y → x ≤ b → y ≤ M := by
    refine ⟨max 2 (4*b), ?_⟩
    rintro _ _ ⟨p, v, hv, rfl, rfl⟩ hp
    rcases le_total ‖p‖ 2 with h' | h'
    · exact h'.trans (le_max_left _ _)
    · exact (show ‖p‖ ≤ 4*b by linarith only [hp, hlarge p v hv h']).trans (le_max_right _ _)
  have hqs (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x y, Q x y → x ≤ δ → y ≤ ε := by
    obtain ⟨δ, hd', hδ⟩ := hsmall ε he
    refine ⟨δ/2, half_pos hd', ?_⟩
    rintro _ _ ⟨p, v, hv, rfl, rfl⟩ hp
    exact le_of_not_gt fun h' => (half_lt_self hd').not_ge ((hδ p v hv h'.le).trans hp)
  obtain ⟨L, hl', hlow⟩ := relation_bound Q hqb hqs
  have hmin p v (hv : χ ‖v‖ ≤ ‖p‖) :
      gainInverse L ‖p‖ ≤ min (W p) (-fderiv ℝ W p (f p v)) := by
    have h' := hlow _ _ (hn p v hv) ⟨p, v, hv, rfl, rfl⟩
    exact ((gainInverse_classKInf hl').strictMonoOn.monotoneOn (norm_nonneg _)
      (hl'.nonneg (hn p v hv)) h').trans_eq (gainInverse_apply hl' (hn p v hv))
  refine ⟨W, hw, _, D, _, χ, gainInverse_classKInf hl', hd, gainInverse_classKInf hl',
    hk, fun p => ?_, fun p v hv => ?_⟩
  · exact ⟨(hmin p 0 (by rw [norm_zero, hk.zero_eq]; exact norm_nonneg _)).trans
      (min_le_left _ _), hup _ _ (norm_nonneg _) ⟨p, rfl, rfl⟩⟩
  · linarith only [(hmin p v hv).trans (min_le_right _ _)]

/-- Sontag–Wang (1995) for forward-complete Carathéodory systems. -/
theorem isISS_iff_smoothLyapunov_of_forwardComplete [FiniteDimensional ℝ E] [ProperSpace U]
    (hf : LocallyLipschitz (Function.uncurry f)) (hc : ForwardComplete f) :
    IsISS f ↔ ∃ V, SmoothLyapunov f V :=
  ⟨fun h => h.exists_smoothLyapunov hf, fun ⟨_, h⟩ => h.isISS hc⟩

end Assembly

section Completeness

private def Segment (f : E → U → E) (u : ℝ → U) (a b : ℝ) (x : ℝ → E) : Prop :=
  (∃ L, LipschitzOnWith L x (Icc a b)) ∧
    ∀ᵐ s : ℝ, s ∈ Icc a b → HasDerivAt x (f (x s) (u s)) s

variable [ProperSpace E] [ProperSpace U] [BorelSpace U]

/-- Picard's operator on a closed ball of continuous paths. The time variable
only enters measurably, so differentiation of its primitive is almost everywhere. -/
private theorem local_segments (hf : LocallyLipschitz (Function.uncurry f))
    (hu : Measurable u) {T : ℝ} (hb : InputBound u B T) (R : ℝ) :
    ∃ δ > 0, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ δ →
      ∀ p : E, ‖p‖ ≤ R → ∃ x, Segment f u a b x ∧ x a = p := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨K, hk, hvel, hl⟩ := field_bounds hf (R+1) B
  have hK := zero_lt_one.trans_le hk
  refine ⟨(1/2)/K, by positivity, ?_⟩
  intro a b ha hab hbT hstep p hp
  let X := C(Icc a b, E)
  let z : X := ContinuousMap.const _ p
  let S : Set X := closedBall z 1
  let F := fun (x : X) (t : ℝ) => f (x (projIcc a b hab t)) (u t)
  have hxR (x : X) (hx : x ∈ S) (s) : ‖x s‖ ≤ R+1 := by
    have h : dist (x s) p ≤ 1 :=
      (ContinuousMap.dist_apply_le_dist (f := x) (g := z) s).trans (mem_closedBall.mp hx)
    rw [dist_eq_norm] at h
    linarith only [norm_sub_norm_le (x s) p, h, hp]
  have hbound (x : X) (hx : x ∈ S) : ∀ᵐ t : ℝ, t ∈ Icc a b → ‖F x t‖ ≤ K :=
    hb.mono fun _ h ht => hvel _ _ (hxR x hx _) (h ⟨ha.trans ht.1, ht.2.trans hbT⟩)
  have hi (x : X) (hx : x ∈ S) : IntervalIntegrable (F x) volume a b := by
    have hm : Measurable (F x) := hf.continuous.measurable.comp
      ((x.continuous.comp continuous_projIcc).measurable.prodMk hu)
    refine (intervalIntegrable_const (c := K)).mono_fun' hm.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_uIoc).mpr ((hbound x hx).mono fun _ h ht =>
      h (by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc ht))
  have hi' (x : S) (s : Icc a b) : IntervalIntegrable (F x) volume a s.val :=
    (hi _ x.property).mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) s.property)
  let P := fun (x : S) (t : ℝ) => p + ∫ s in a..t, F x s
  have hP (x : S) : ContinuousOn (P x) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hi _ x.property)
      (show a ∈ uIcc a b from left_mem_uIcc)
    rw [uIcc_of_le hab] at h
    exact continuousOn_const.add h
  let J := fun x : S => (⟨fun t => P x t, continuousOn_iff_continuous_domRestrict.mp
    (hP x)⟩ : C(Icc a b,E))
  have htime (s : Icc a b) : K * |s.val - a| ≤ 1/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr s.property.1)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub s.property.2 (le_refl a)) hK.le).trans
      ((le_div_iff₀' hK).mp hstep)
  have hJ x : J x ∈ S := by
    apply mem_closedBall.mpr
    apply (ContinuousMap.dist_le zero_le_one).mpr
    intro s
    change dist (p + ∫ t in a..s.val, F x t) p ≤ 1
    rw [dist_eq_norm, add_sub_cancel_left]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := K) ?_).trans
    · exact (htime s).trans (by norm_num)
    · exact (hbound _ x.property).mono fun _ h ht =>
        h (uIcc_subset_Icc (left_mem_Icc.mpr hab) s.property (uIoc_subset_uIcc ht))
  let G := fun x => (⟨J x, hJ x⟩ : S)
  have hcontract : ContractingWith (1/2 : ℝ≥0) G := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (J x) (J y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x.val y.val
    push_cast
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro s
    change dist (p + ∫ t in a..s.val, F x t) (p + ∫ t in a..s.val, F y t) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hi' x s) (hi' y s)]
    have hdiff : ∀ᵐ t : ℝ, t ∈ uIoc a s.val → ‖F x t - F y t‖ ≤ K * dist x.val y.val := by
      filter_upwards [hb] with t ht hts
      have ht' := uIcc_subset_Icc (left_mem_Icc.mpr hab) s.property (uIoc_subset_uIcc hts)
      have hv := ht ⟨ha.trans ht'.1, ht'.2.trans hbT⟩
      apply (hl _ _ _ _ (hxR _ x.property _) (hxR _ y.property _) hv hv).trans
      rw [sub_self, norm_zero, add_zero, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) hK.le
    apply (intervalIntegral.norm_integral_le_of_norm_le_const_ae hdiff).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (htime s) dist_nonneg
  let x₀ : S := ⟨z, mem_closedBall_self zero_le_one⟩
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  obtain ⟨x, he, _⟩ := hcontract.exists_fixedPoint x₀ (edist_ne_top _ _)
  have he' (s : Icc a b) : P x s.val = x.val s :=
    congrArg (fun v : S => v.val s) he
  refine ⟨P x, ⟨⟨⟨K, hK.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩, ?_⟩, by simp [P]⟩
  · intro s hs t ht
    unfold P
    rw [dist_add_left, dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left
      (hi' x ⟨s, hs⟩) (hi' x ⟨t, ht⟩)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
      ((hbound _ x.property).mono fun _ h ht' => h (uIcc_subset_Icc ht hs (uIoc_subset_uIcc ht')))
  · filter_upwards [(hi _ x.property).ae_hasDerivAt_integral] with t ht ht'
    have h := (ht (by rwa [uIcc_of_le hab]) _ left_mem_uIcc).const_add p
    have heq : F x t = f (P x t) (u t) := by
      unfold F
      rw [projIcc_of_mem hab ht', ← he' ⟨t, ht'⟩]
    rwa [heq] at h

omit [ProperSpace E] [ProperSpace U] [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup U] in
private theorem join_segments {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : Segment f u 0 a x) {y : ℝ → E} (hy : Segment f u a b y) (he : y a = x a) :
    ∃ z, Segment f u 0 b z ∧ EqOn z x (Icc 0 a) := by
  let z := fun s => if s ≤ a then x s else y s
  have hzx : EqOn z x (Icc 0 a) := fun _ ht => ite_eq_left ht.2
  have hzy : EqOn z y (Icc a b) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simpa [z] using he.symm
    · exact ite_eq_right h.not_ge
  obtain ⟨L, hL⟩ := hx.1
  obtain ⟨K, hK⟩ := hy.1
  let M := max L K
  have hleft s (hs : s ∈ Icc 0 a) t (ht : t ∈ Icc 0 a) :
      dist (z s) (z t) ≤ M * dist s t := by
    rw [hzx hs, hzx ht]
    exact (hL.weaken (le_max_left L K)).dist_le_mul _ hs _ ht
  have hright s (hs : s ∈ Icc a b) t (ht : t ∈ Icc a b) :
      dist (z s) (z t) ≤ M * dist s t := by
    rw [hzy hs, hzy ht]
    exact (hK.weaken (le_max_right L K)).dist_le_mul _ hs _ ht
  have hcross s (hs : s ∈ Icc 0 a) t (ht : t ∈ Icc a b) :
      dist (z s) (z t) ≤ M * dist s t := by
    apply (dist_triangle _ (z a) _).trans
    apply (add_le_add (hleft _ hs _ ⟨ha, le_rfl⟩) (hright _ ⟨le_rfl, hab⟩ _ ht)).trans
    rw [← mul_add, dist_comm s a, dist_comm a t, dist_comm s t, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr ht.1),
      abs_of_nonneg (sub_nonneg.mpr (hs.2.trans ht.1))]
    exact le_of_eq (by ring)
  refine ⟨z, ⟨⟨M, LipschitzOnWith.of_dist_le_mul ?_⟩, ?_⟩, hzx⟩
  · intro s hs t ht
    rcases le_total s a with hs' | hs' <;> rcases le_total t a with ht' | ht'
    · exact hleft s ⟨hs.1, hs'⟩ t ⟨ht.1, ht'⟩
    · exact hcross s ⟨hs.1, hs'⟩ t ⟨ht', ht.2⟩
    · rw [dist_comm, dist_comm s]
      exact hcross t ⟨ht.1, ht'⟩ s ⟨hs', hs.2⟩
    · exact hright s ⟨hs', hs.2⟩ t ⟨ht', ht.2⟩
  · have hne : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff]
    filter_upwards [hx.2, hy.2, hne] with s hs hs' hsa hst
    rcases hsa.lt_or_gt with h | h
    · rw [hzx ⟨hst.1, h.le⟩]
      exact (hs ⟨hst.1, h.le⟩).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h) fun _ ht => ite_eq_left (le_of_lt ht))
    · rw [hzy ⟨h.le, hst.2⟩]
      exact (hs' ⟨h.le, hst.2⟩).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h) fun _ ht => ite_eq_right (not_le.mpr ht))

omit [ProperSpace E] [ProperSpace U] [MeasurableSpace U] [BorelSpace U] in
private theorem segment_bound {V : E → ℝ} (h : SmoothLyapunov f V) (p : E) (hB : 0 ≤ B) :
    ∃ R, ∀ a ≥ 0, ∀ y, Segment f u 0 a y → y 0 = p → InputBound u B a → ‖y a‖ ≤ R := by
  obtain ⟨hv, A, D, P, χ, ha, hd, hp, hk, hb, hf⟩ := h
  let C := D (χ B)
  refine ⟨gainInverse A (max (V p) C), fun a ha' y hy hy0 hu => ?_⟩
  apply inv_bound ha (norm_nonneg _)
  apply (hb _).1.trans
  rcases le_or_gt (V (y a)) C with h | h
  · exact h.trans (le_max_right _ _)
  obtain ⟨L, hL⟩ := hy.1
  rw [← uIcc_of_le ha'] at hL
  obtain ⟨_, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hL.continuousOn)
    (hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  have hac : AbsolutelyContinuousOnInterval (V ∘ y) 0 a :=
    (hK.comp hL (mapsTo_image _ _)).absolutelyContinuousOnInterval
  have hle := no_dip ha' hac (C := C) (by
    filter_upwards [hy.2, hu] with s hs hs' hst hc
    rw [((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hs hst)).deriv]
    have hctl := (hk.strictMonoOn.monotoneOn (norm_nonneg (u s)) hB (hs' hst)).trans
      ((hd.strictMonoOn.le_iff_le (hk.nonneg hB) (norm_nonneg (y s))).mp
        (hc.trans (hb _).2))
    exact (hf _ _ hctl).trans (neg_nonpos.mpr (hp.nonneg (norm_nonneg _)))) h 0 ⟨le_rfl, ha'⟩
  simp only [Function.comp_apply, hy0] at hle
  exact hle.trans (le_max_left _ _)

private theorem extend_segment (hf : LocallyLipschitz (Function.uncurry f)) (hu : Admissible u)
    {V : E → ℝ} (h : SmoothLyapunov f V) {a T : ℝ} (ha : 0 ≤ a) (ht : a ≤ T)
    (hx : Segment f u 0 a x) : ∃ y, Segment f u 0 T y ∧ EqOn y x (Icc 0 a) := by
  obtain ⟨b, hb, hbound⟩ := hu.2 T (ha.trans ht)
  obtain ⟨R, hR⟩ := segment_bound (u := u) h (x 0) hb
  obtain ⟨δ, hd, hδ⟩ := local_segments hf hu.1 hbound R
  let t := fun n : ℕ => min T (a + n * δ)
  have hta (n) : a ≤ t n := le_min ht (le_add_of_nonneg_right (by positivity))
  have hstep (n : ℕ) : t n ≤ t (n+1) ∧ t (n+1) - t n ≤ δ := by
    unfold t
    rw [Nat.cast_succ, add_mul, one_mul]
    constructor
    · exact min_le_min le_rfl (by linarith)
    · rw [sub_le_iff_le_add, add_min]
      exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left hd.le))
        ((min_le_right _ _).trans_eq (by ring))
  have hseq (n : ℕ) : ∃ y, Segment f u 0 (t n) y ∧ EqOn y x (Icc 0 a) := by
    induction n with
    | zero =>
      have h0 : t 0 = a := by simp [t, min_eq_right ht]
      rw [h0]
      exact ⟨x, hx, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      have htn := ha.trans (hta n)
      have htn' : t n ≤ T := min_le_left _ _
      obtain ⟨z, hz, hz0⟩ := hδ _ _ htn (hstep n).1 (min_le_left _ _) (hstep n).2
        (y (t n)) (hR _ htn _ hy (he ⟨le_rfl, ha⟩) (shrink_bound hbound le_rfl htn'))
      obtain ⟨w, hw, hw'⟩ := join_segments htn (hstep n).1 hy hz hz0
      exact ⟨w, hw, fun _ hs => (hw' ⟨hs.1, hs.2.trans (hta n)⟩).trans (he hs)⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((T-a)/δ)
  have he : t n = T := min_eq_left (by linarith only [(div_le_iff₀ hd).mp hn])
  simpa only [he] using hseq n

/-- A Lyapunov sublevel supplies a common local existence time for all restarts
on each bounded input interval. Compatible extensions exhaust the half-line. -/
theorem SmoothLyapunov.forwardComplete {V : E → ℝ} (h : SmoothLyapunov f V)
    (hf : LocallyLipschitz (Function.uncurry f)) : ForwardComplete f := by
  intro u hu p
  let Y := fun n : ℕ => {x : ℝ → E // Segment f u 0 n x}
  have hz : Segment f u 0 0 (fun _ => p) := by
    refine ⟨⟨0, (LipschitzWith.const p).lipschitzOnWith⟩, ?_⟩
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    exact hne.mono fun s hs hs' => (hs (le_antisymm hs'.2 hs'.1)).elim
  have he (n : ℕ) (x : Y n) : ∃ y : Y (n+1), EqOn y.val x.val (Icc 0 n) := by
    obtain ⟨y, hy, hy'⟩ := extend_segment hf hu h (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ ((n+1:ℕ):ℝ) by simp) x.property
    exact ⟨⟨y, hy⟩, hy'⟩
  choose next hnext using he
  let z : ∀ n, Y n := Nat.rec (motive := Y) ⟨_, hz⟩ next
  have hcomp {n m : ℕ} (hnm : n ≤ m) : EqOn (z m).val (z n).val (Icc 0 n) := by
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih =>
      exact fun s hs => (hnext m (z m) ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hm)⟩).trans (ih hs)
  let y := fun t => (z ⌈t⌉₊).val t
  have hy (n : ℕ) : EqOn y (z n).val (Icc 0 n) :=
    fun t ht => (hcomp (Nat.ceil_le.mpr ht.2) ⟨ht.1, Nat.le_ceil _⟩).symm
  refine ⟨y, ⟨fun T hT => ?_, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    obtain ⟨L, hL⟩ := (z n).property.1
    have hsub := Icc_subset_Icc (le_refl (0:ℝ)) hn
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun s hs r hr => ?_⟩
    rw [hy n (hsub hs), hy n (hsub hr)]
    exact hL.dist_le_mul _ (hsub hs) _ (hsub hr)
  · have hall := ae_all_iff.mpr (fun n : ℕ => (z n).property.2)
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    filter_upwards [hall, hne] with s hs hn hs0
    obtain ⟨n, hsn⟩ := exists_nat_gt s
    have hm : s ∈ Icc (0:ℝ) n := ⟨hs0, hsn.le⟩
    rw [hy n hm]
    exact (hs n hm).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds (lt_of_le_of_ne hs0 hn.symm) hsn) (fun _ h => hy n h))
  · exact hy 0 (by simp)

end Completeness

/-- Sontag–Wang (1995), including existence for every locally essentially bounded
measurable input in the Lyapunov-to-ISS direction. -/
theorem isISS_iff_smoothLyapunov [FiniteDimensional ℝ E] [ProperSpace U] [BorelSpace U]
    (hf : LocallyLipschitz (Function.uncurry f)) :
    IsISS f ↔ ∃ V, SmoothLyapunov f V :=
  ⟨fun h => h.exists_smoothLyapunov hf,
    fun ⟨_, h⟩ => h.isISS (h.forwardComplete hf)⟩

end

end ControlPaperLib.Stability.ISS
