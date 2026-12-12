import Mathlib
import ControlPaperLib.Applications.Benchmarks
import ControlPaperLib.Foundations.ContinuousDependence
import ControlPaperLib.Stability.BarbalatLemma

/-! # Periodic stabilization in three-dimensional chained coordinates

For the chain `a' = u, b' = v, z' = b u`, use the error `e = a - z sin t`.
The feedforward term `z cos t` cancels the explicit time derivative of the error.
Two applications of Barbalat's lemma and sampling at phase zero give attraction.
The Brockett and unicycle coordinates below use exactly the benchmark sign conventions.
The heading is real. The existence result covers systems admitting this coordinate
and input transformation, a special case of the driftless stabilization problem
of Coron (1992) and Pomet (1992).
-/

set_option autoImplicit false

noncomputable section
namespace ControlPaperLib.Applications.TimeVarying

open Set Filter Metric ControlPaperLib.Foundations ControlPaperLib.Stability
open scoped Topology ContDiff Real

local notation "X₃" => (Fin 3 → ℝ)
local notation "U₂" => (Fin 2 → ℝ)
local notation "Osc" => (ℝ × ℝ)
local notation "Lift" => (Osc × X₃)

/-- Time is measured from the initial instant `τ`, which is arbitrary. -/
def ClosedLoop (f : X₃ → U₂ → X₃) (k : ℝ → X₃ → U₂) (τ : ℝ) (p : X₃)
    (x : ℝ → X₃) : Prop :=
  IsControlledSolutionIci f (fun t => k (t + τ) (x t)) p x

/-- Smooth periodic feedback, forward existence and uniqueness, stability uniform
in the initial phase, and attraction from every initial state and phase. -/
def PeriodicStabilizer (f : X₃ → U₂ → X₃) (k : ℝ → X₃ → U₂) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry k) ∧ Function.Periodic k (2 * π) ∧
  (∀ t, k t 0 = 0) ∧ (∀ t, f 0 (k t 0) = 0) ∧
  (∀ τ p, ∃ x, ClosedLoop f k τ p x ∧ ∀ y, ClosedLoop f k τ p y → EqOn x y (Ici 0)) ∧
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ τ p x, ‖p‖ < δ → ClosedLoop f k τ p x →
    ∀ t ≥ 0, ‖x t‖ < ε) ∧
  ∀ τ p x, ClosedLoop f k τ p x → Tendsto x atTop (𝓝 0)

/-- The three-dimensional chained system. -/
def chainedSystem (q : X₃) (u : U₂) : X₃ := ![u 0, u 1, q 1 * u 0]

private def phase (τ t : ℝ) : Osc := (Real.sin (t + τ), Real.cos (t + τ))
private def rotation (w : Osc) : Osc := (w.2, -w.1)

private theorem phase_deriv (τ t : ℝ) :
    HasDerivAt (phase τ) (rotation (phase τ t)) t := by
  have h := (hasDerivAt_id' t).add_const τ
  unfold phase rotation
  simpa using h.sin.prodMk h.cos

private def err (w : Osc) (q : X₃) := q 0 - q 2 * w.1
private def speed (w : Osc) (q : X₃) := -err w q + q 2 * w.2
private def drive (w : Osc) (q : X₃) := -q 1 - (q 2 - err w q * w.1) * speed w q
private def command (w : Osc) (q : X₃) : U₂ := ![speed w q, drive w q]

/-- Smooth periodic control for the chain, using sine and cosine as a clock. -/
def chainedFeedback (t : ℝ) (q : X₃) : U₂ := command (Real.sin t, Real.cos t) q

theorem chainedFeedback_eq (t : ℝ) (q : X₃) :
    chainedFeedback t q =
      let e := q 0 - q 2 * Real.sin t
      let u := -e + q 2 * Real.cos t
      ![u, -q 1 - (q 2 - e * Real.sin t) * u] := rfl

private def energy (w : Osc) (q : X₃) := err w q ^ 2 + q 1 ^ 2 + q 2 ^ 2
private def loss (w : Osc) (q : X₃) := err w q ^ 2 + q 1 ^ 2

private theorem phase_bound (τ t : ℝ) : ‖phase τ t‖ ≤ 1 := by
  simp only [phase, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩

private theorem coord_le {n : ℕ} (q : Fin n → ℝ) (i : Fin n) : |q i| ≤ ‖q‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm q i

private theorem energy_bounds {w : Osc} (hw : ‖w‖ ≤ 1) (q : X₃) :
    ‖q‖ ≤ 2 * Real.sqrt (energy w q) ∧ energy w q ≤ 6 * ‖q‖ ^ 2 := by
  have hs : |w.1| ≤ 1 := (le_max_left _ _).trans (show max |w.1| |w.2| ≤ 1 by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using hw)
  have hm : |q 2 * w.1| ≤ |q 2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  have ha := abs_sub (q 0) (q 2 * w.1)
  have he : |err w q| ≤ 2 * ‖q‖ := by
    unfold err
    linarith [coord_le q 0, coord_le q 2]
  constructor
  · have ha' : |err w q| ≤ Real.sqrt (energy w q) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; unfold energy; nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)])
    have hb : |q 1| ≤ Real.sqrt (energy w q) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; unfold energy; nlinarith [sq_nonneg (err w q), sq_nonneg (q 2)])
    have hz : |q 2| ≤ Real.sqrt (energy w q) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; unfold energy; nlinarith [sq_nonneg (err w q), sq_nonneg (q 1)])
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (energy w q))).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · have h : |q 0| ≤ |err w q| + |q 2 * w.1| := by
        simpa [err] using abs_add_le (err w q) (q 2 * w.1)
      exact h.trans (by linarith)
    · exact hb.trans (by linarith [Real.sqrt_nonneg (energy w q)])
    · exact hz.trans (by linarith [Real.sqrt_nonneg (energy w q)])
  · unfold energy
    have hsquare {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2
    linarith only [hsquare he, hsquare (coord_le q 1), hsquare (coord_le q 2)]

private def ChainOn (τ : ℝ) (q : ℝ → X₃) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt q (chainedSystem (q t) (command (phase τ t) (q t))) s t

variable {τ t : ℝ} {q : ℝ → X₃} {s : Set ℝ}

private theorem energy_algebra (w : Osc) (p : X₃) :
    2 * err w p * (speed w p - (p 1 * speed w p * w.1 + p 2 * w.2)) +
      2 * p 1 * drive w p + 2 * p 2 * (p 1 * speed w p) = -2 * loss w p := by
  unfold loss drive speed
  ring

private theorem energy_deriv (h : ChainOn τ q s) (ht : t ∈ s) :
    HasDerivWithinAt (fun r => energy (phase τ r) (q r))
      (-2 * loss (phase τ t) (q t)) s t := by
  have hd := hasDerivWithinAt_pi.mp (h t ht)
  have hs : HasDerivWithinAt (fun r => (phase τ r).1) (phase τ t).2 s t := by
    simpa [rotation] using (phase_deriv τ t).hasFDerivAt.fst.hasDerivAt.hasDerivWithinAt (s := s)
  have he := (hd 0).sub ((hd 2).mul hs)
  rw [← energy_algebra]
  convert ((he.pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2) using 1
  all_goals first | rfl | simp [chainedSystem, command, err]

private theorem energy_decreases (hs : Convex ℝ s) (h : ChainOn τ q s) :
    AntitoneOn (fun r => energy (phase τ r) (q r)) s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun _ ht => (energy_deriv h ht).continuousWithinAt)
    (fun _ ht => (energy_deriv h (interior_subset ht)).mono interior_subset)
    (fun _ _ => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by unfold loss; positivity))

private theorem chain_bound (hs : Convex ℝ s) (h : ChainOn τ q s) (h0 : 0 ∈ s)
    (ht : t ∈ s) (ht' : 0 ≤ t) : ‖q t‖ ≤ 6 * ‖q 0‖ := by
  have he : energy (phase τ t) (q t) ≤ 6 * ‖q 0‖ ^ 2 :=
    (energy_decreases hs h h0 ht ht').trans (energy_bounds (phase_bound τ 0) (q 0)).2
  have hsq : Real.sqrt (energy (phase τ t) (q t)) ≤ 3 * ‖q 0‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg ‖q 0‖]⟩
  exact (energy_bounds (phase_bound τ t) (q t)).1.trans (by linarith)

private theorem command_smooth : ContDiff ℝ ∞ (Function.uncurry command) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, command, drive, speed, err] <;> fun_prop

private theorem chain_smooth : ContDiff ℝ ∞ (Function.uncurry chainedSystem) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, chainedSystem] <;> fun_prop

-- The clock makes the bounded state trajectory a trajectory of an autonomous
-- field on a compact set. Every continuous observable is uniformly continuous there.
private theorem observable_uc (h : ChainOn τ q (Ici 0)) {g : Lift → ℝ} (hg : Continuous g) :
    UniformContinuousOn (fun r => g (phase τ r, q r)) (Ici 0) := by
  let y : ℝ → Lift := fun r => (phase τ r, q r)
  let F : Lift → Lift := fun z => (rotation z.1, chainedSystem z.2 (command z.1 z.2))
  have hc : Continuous F :=
    (show Continuous (fun z : Lift => rotation z.1) by unfold rotation; fun_prop).prodMk
      (chain_smooth.continuous.comp (continuous_snd.prodMk command_smooth.continuous))
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt y (F (y r)) (Ici 0) r :=
    fun r hr => (phase_deriv τ r).hasDerivWithinAt.prodMk (h r hr)
  have hk := (isCompact_closedBall (0 : Osc) 1).prod
    (isCompact_closedBall (0 : X₃) (6 * ‖q 0‖))
  have hmem : MapsTo y (Ici 0) (closedBall 0 1 ×ˢ closedBall 0 (6 * ‖q 0‖)) := by
    intro r hr
    simp only [y, mem_prod, mem_closedBall, dist_zero_right]
    exact ⟨phase_bound _ _, chain_bound (convex_Ici _) h self_mem_Ici hr hr⟩
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have hu : UniformContinuousOn y (Ici 0) := by
    have hl := (norm_nonneg _).trans (hL _ (hmem self_mem_Ici))
    apply LipschitzOnWith.uniformContinuousOn (K := ⟨L, hl⟩)
    apply (convex_Ici _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd
    exact fun _ hr => hL _ (hmem hr)
  exact (hk.uniformContinuousOn_of_continuous hg.continuousOn).comp hu hmem

private theorem sample_bound (p : X₃) :
    energy (0, 1) p ≤ 2 * (loss (0, 1) p + |p 1| + |drive (0, 1) p|) := by
  have h := neg_le_abs (drive (0, 1) p)
  have hb := neg_le_abs (p 1)
  simp only [energy, loss, drive, speed, err, mul_zero, sub_zero, mul_one] at h ⊢
  linarith only [h, hb, sq_nonneg (p 2 - p 0), sq_nonneg (p 1)]

private theorem chain_tendsto (h : ChainOn τ q (Ici 0)) : Tendsto q atTop (𝓝 0) := by
  let d (r : ℝ) := loss (phase τ r) (q r)
  let v (r : ℝ) := drive (phase τ r) (q r)
  let W (r : ℝ) := energy (phase τ r) (q r)
  have hd : Tendsto d atTop (𝓝 0) := by
    apply tendsto_zero_of_lyapunov_descent (V := W) (d := fun r => -2 * d r)
      ⟨0, fun _ _ => by unfold W energy; positivity⟩ (fun _ ht => energy_deriv h ht)
    · intro r _
      linarith [show 0 ≤ d r by unfold d loss; positivity]
    · intro r _
      unfold d loss
      positivity
    · exact observable_uc h (g := fun z => loss z.1 z.2) (by unfold loss err; fun_prop)
  have hb : Tendsto (fun r => q r 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun r => norm_nonneg _) (g := fun r => Real.sqrt (d r))
    · intro r
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · simpa using hd.sqrt
  have hv : Tendsto v atTop (𝓝 0) :=
    barbalat_of_tendsto_antiderivative
      (observable_uc h (g := fun z => drive z.1 z.2) (by unfold drive speed err; fun_prop))
      (fun r hr => hasDerivWithinAt_pi.mp (h r hr) 1) hb
  have hsmall : Tendsto (fun r => 2 * (d r + |q r 1| + |v r|)) atTop (𝓝 0) := by
    simpa using ((hd.add hb.abs).add hv.abs).const_mul 2
  have hw : Tendsto W atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun r => ha.trans_le (by unfold W energy; positivity)
    · intro ε he
      let T (n : ℕ) := (n : ℝ) * (2 * π) + -τ
      have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right atTop (-τ)
        (Tendsto.atTop_mul_const Real.two_pi_pos tendsto_natCast_atTop_atTop)
      obtain ⟨n, hn, hε⟩ := ((hT.eventually (eventually_ge_atTop 0)).and
        ((hsmall.comp hT).eventually_lt_const he)).exists
      have hp : phase τ (T n) = (0, 1) := by
        have hsin := Real.sin_add_nat_mul_two_pi 0 n
        simp only [zero_add, Real.sin_zero] at hsin
        simp [phase, T, add_assoc, hsin, Real.cos_nat_mul_two_pi]
      have hW : W (T n) < ε := by
        change 2 * (d (T n) + |q (T n) 1| + |v (T n)|) < ε at hε
        unfold W
        unfold d v at hε
        rw [hp] at hε ⊢
        exact (sample_bound _).trans_lt hε
      filter_upwards [eventually_ge_atTop (T n)] with r hr
      exact (energy_decreases (convex_Ici _) h hn (hn.trans hr) hr).trans_lt hW
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun r => (energy_bounds (phase_bound τ r) (q r)).1)
    (by simpa [W] using hw.sqrt.const_mul 2)

section Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {p : E} {x y : ℝ → E} {T : ℝ}

private theorem restrict_solution (h : IsForwardSolutionOn F p s x) {u : Set ℝ} (hu : u ⊆ s) :
    IsForwardSolutionOn F p u x :=
  ⟨h.1, fun r hr => (h.2 r (hu hr)).mono hu⟩

private theorem segment_unique (hf : ContDiff ℝ 1 F)
    (hx : IsForwardSolutionOn F p (Icc 0 T) x)
    (hy : IsForwardSolutionOn F p (Icc 0 T) y) : EqOn x y (Icc 0 T) := by
  have cx : ContinuousOn x (Icc 0 T) := fun r hr => (hx.2 r hr).continuousWithinAt
  have cy : ContinuousOn y (Icc 0 T) := fun r hr => (hy.2 r hr).continuousWithinAt
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cx).union (isCompact_Icc.image_of_continuousOn cy))
    hf.locallyLipschitz.locallyLipschitzOn
  exact forward_solution_unique hK hx hy
    (fun _ hr => Or.inl (mem_image_of_mem x hr)) (fun _ hr => Or.inr (mem_image_of_mem y hr))

-- Assemble all finite solutions by uniqueness, then exclude a finite maximal
-- endpoint using the continuation theorem from ContinuousDependence.
private theorem complete_on_compact [ProperSpace E] {K : Set E} (hf : ContDiff ℝ 1 F)
    (hK : IsCompact K)
    (hinv : ∀ T y, IsForwardSolutionOn F p (Icc 0 T) y → MapsTo y (Icc 0 T) K) :
    ∃ x, IsForwardSolutionOn F p (Ici 0) x := by
  classical
  let D := {T : ℝ | ∃ z, IsForwardSolutionOn F p (Icc 0 T) z}
  have hstart : ∃ T ∈ D, 0 < T := by
    obtain ⟨z, hz, ε, he, hd⟩ :=
      (hf.contDiffAt (x := p)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    refine ⟨ε / 2, ⟨z, hz, fun r hr => (hd r ?_).hasDerivWithinAt⟩, half_pos he⟩
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨a, ha, ha0⟩ := hstart
  let z (r : ℝ) := if hr : r ∈ D then
    Classical.choose (show ∃ u, IsForwardSolutionOn F p (Icc 0 r) u from hr) r else p
  have agree {b : ℝ} {u : ℝ → E} (hu : IsForwardSolutionOn F p (Icc 0 b) u) :
      EqOn z u (Icc 0 b) := by
    intro r hr
    have hv := restrict_solution hu (Icc_subset_Icc (le_refl (0 : ℝ)) hr.2)
    have hrD : r ∈ D := ⟨u, hv⟩
    unfold z
    rw [dite_eq_left hrD]
    exact segment_unique hf (Classical.choose_spec
      (show ∃ v, IsForwardSolutionOn F p (Icc 0 r) v from hrD)) hv (right_mem_Icc.mpr hr.1)
  have hz0 : z 0 = p := by
    obtain ⟨u, hu⟩ := ha
    exact (agree hu (left_mem_Icc.mpr ha0.le)).trans hu.1
  have hlocal (s : Set ℝ) (hs : s ⊆ Ici 0) (h : ∀ r ∈ s, ∃ b ∈ D, r < b) :
      IsForwardSolutionOn F p s z ∧ MapsTo z s K := by
    have hseg (b : ℝ) (hb : b ∈ D) : IsForwardSolutionOn F p (Icc 0 b) z := by
      obtain ⟨u, hu⟩ := hb
      refine ⟨hz0, fun r hr => ?_⟩
      rw [agree hu hr]
      exact (hu.2 r hr).congr_of_mem (fun _ hv => agree hu hv) hr
    refine ⟨⟨hz0, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨b, hb, hlt⟩ := h r hr
      apply ((hseg b hb).2 r ⟨hs hr, hlt.le⟩).mono_of_mem_nhdsWithin
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio b, Iio_mem_nhds hlt, fun _ hv => ⟨hs hv.2, le_of_lt hv.1⟩⟩
    · intro r hr
      obtain ⟨b, hb, hlt⟩ := h r hr
      exact hinv b z (hseg b hb) (show r ∈ Icc 0 b from ⟨hs hr, hlt.le⟩)
  have hu : ¬ BddAbove D := by
    intro hb
    have ht := ha0.trans_le (le_csSup hb ha)
    obtain ⟨hz, hm⟩ := hlocal (Ico 0 (sSup D)) Ico_subset_Ici_self
      (fun _ hr => exists_lt_of_lt_csSup ⟨a, ha⟩ hr.2)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    have hbd : ∀ r ∈ Ico 0 (sSup D), ‖z r‖ ≤ B := fun _ hr => hB _ (hm hr)
    obtain ⟨b, hb', u, hsol, _⟩ := exists_extension_of_frequently_bounded
      hf.locallyLipschitz ht hz (eventually_of_mem (Ico_mem_nhdsLT ht) hbd).frequently
    exact hb'.not_ge (le_csSup hb (show b ∈ D from ⟨u, hsol⟩))
  exact ⟨z, (hlocal _ subset_rfl (fun r _ => not_bddAbove_iff.mp hu r)).1⟩

end Continuation


private def augmented (F : Osc → X₃ → X₃) (z : Lift) : Lift :=
  (rotation z.1, F z.1 z.2)

private theorem augmented_smooth {F : Osc → X₃ → X₃} (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ 1 (augmented F) := by
  apply ContDiff.prodMk
  · unfold rotation
    fun_prop
  · exact hf.of_le (by simp)

private theorem clock_eq {F : Osc → X₃ → X₃} {p : X₃} {y : ℝ → Lift} {T : ℝ}
    (hy : IsForwardSolutionOn (augmented F) (phase τ 0, p) (Icc 0 T) y) :
    EqOn (fun r => (y r).1) (phase τ) (Icc 0 T) := by
  have hc : ContDiff ℝ 1 rotation := by unfold rotation; fun_prop
  refine segment_unique (p := phase τ 0) hc ⟨congrArg Prod.fst hy.1, ?_⟩
    ⟨rfl, fun r _ => (phase_deriv τ r).hasDerivWithinAt⟩
  intro r hr
  simpa [augmented] using (hy.2 r hr).hasFDerivWithinAt.fst.hasDerivWithinAt

private theorem project_solution {F : Osc → X₃ → X₃} {p : X₃} {y : ℝ → Lift}
    (hy : IsForwardSolutionOn (augmented F) (phase τ 0, p) s y)
    (he : EqOn (fun r => (y r).1) (phase τ) s) :
    (y 0).2 = p ∧ ∀ r ∈ s, HasDerivWithinAt (fun u => (y u).2)
      (F (phase τ r) (y r).2) s r := by
  refine ⟨congrArg Prod.snd hy.1, fun r hr => ?_⟩
  rw [← he hr]
  simpa [augmented] using (hy.2 r hr).hasFDerivWithinAt.snd.hasDerivWithinAt

/-- Transform the chain feedback by a state map and an input map. -/
def feedbackVia (Q : X₃ → X₃) (A : X₃ → U₂ → U₂) (t : ℝ) (p : X₃) : U₂ :=
  A p (chainedFeedback t (Q p))

/-- Global stabilization for any smooth realization of the chain. The recovery
map only needs to be a continuous left inverse. The derivative condition is a
pointwise change of variables, applicable on arbitrary time intervals. -/
theorem periodicStabilizer_of_chained
    (f : X₃ → U₂ → X₃) (Q R : X₃ → X₃) (A : X₃ → U₂ → U₂)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hQ : ContDiff ℝ ∞ Q)
    (hR : Continuous R) (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hinv : Function.LeftInverse R Q) (hQ0 : Q 0 = 0) (hA0 : A 0 0 = 0) (hf0 : f 0 0 = 0)
    (hchange : ∀ (x : ℝ → X₃) (u : U₂) (s : Set ℝ) (t : ℝ),
      HasDerivWithinAt x (f (x t) (A (x t) u)) s t →
      HasDerivWithinAt (Q ∘ x) (chainedSystem (Q (x t)) u) s t) :
    PeriodicStabilizer f (feedbackVia Q A) := by
  let K : Osc → X₃ → U₂ := fun w p => A p (command w (Q p))
  let F : Osc → X₃ → X₃ := fun w p => f p (K w p)
  have hk : ContDiff ℝ ∞ (Function.uncurry K) :=
    hA.comp (contDiff_snd.prodMk (command_smooth.comp
      (contDiff_fst.prodMk (hQ.comp contDiff_snd))))
  have hfield : ContDiff ℝ 1 (augmented F) :=
    augmented_smooth (hf.comp (contDiff_snd.prodMk hk))
  have hk0 (t : ℝ) : feedbackVia Q A t 0 = 0 := by
    have he : chainedFeedback t 0 = 0 := by
      funext i
      fin_cases i <;> simp [chainedFeedback, command, drive, speed, err]
    simp only [feedbackVia, hQ0, he, hA0]
  have hchain {x : ℝ → X₃} {a : ℝ} {S : Set ℝ}
      (hx : ∀ r ∈ S, HasDerivWithinAt x (F (phase a r) (x r)) S r) :
      ChainOn a (Q ∘ x) S :=
    fun r hr => hchange x (command (phase a r) (Q (x r))) S r (hx r hr)
  have hR0 : R 0 = 0 := by simpa only [hQ0] using hinv 0
  refine ⟨?_, ?_, hk0, fun t => by rw [hk0, hf0], ?_, ?_, ?_⟩
  · exact hk.comp (show ContDiff ℝ ∞ (fun z : ℝ × X₃ =>
        ((Real.sin z.1, Real.cos z.1), z.2)) by fun_prop)
  · intro t
    funext p
    simp only [feedbackVia, chainedFeedback, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro a p
    have hK := (isCompact_closedBall (0 : Osc) 1).prod
      ((isCompact_closedBall (0 : X₃) (6 * ‖Q p‖)).image hR)
    have hinvK (T : ℝ) (y : ℝ → Lift)
        (hy : IsForwardSolutionOn (augmented F) (phase a 0, p) (Icc 0 T) y) :
        MapsTo y (Icc 0 T) (closedBall (0 : Osc) 1 ×ˢ (R '' closedBall 0 (6 * ‖Q p‖))) := by
      intro r hr
      have he := clock_eq hy
      obtain ⟨hp, hd⟩ := project_solution hy he
      constructor
      · rw [mem_closedBall, dist_zero_right, show (y r).1 = phase a r from he hr]
        exact phase_bound _ _
      · refine ⟨Q (y r).2, ?_, hinv _⟩
        rw [mem_closedBall, dist_zero_right]
        simpa only [Function.comp_apply, hp] using chain_bound (convex_Icc _ _) (hchain hd)
          (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
    obtain ⟨y, hy⟩ := complete_on_compact hfield hK hinvK
    have he : EqOn (fun r => (y r).1) (phase a) (Ici 0) := fun r hr =>
      clock_eq (restrict_solution hy (show Icc 0 r ⊆ Ici (0 : ℝ) from Icc_subset_Ici_self)) (right_mem_Icc.mpr hr)
    refine ⟨fun r => (y r).2, project_solution hy he, ?_⟩
    intro x hx r hr
    have hx' : IsForwardSolutionOn (augmented F) (phase a 0, p) (Ici 0)
        (fun u => (phase a u, x u)) :=
      ⟨Prod.ext rfl hx.1, fun u hu => (phase_deriv a u).hasDerivWithinAt.prodMk (hx.2 u hu)⟩
    exact congrArg Prod.snd (segment_unique hfield
      (restrict_solution hy Icc_subset_Ici_self) (restrict_solution hx' Icc_subset_Ici_self)
      (right_mem_Icc.mpr hr))
  · intro ε hε
    obtain ⟨η, hη, hr⟩ := Metric.continuousAt_iff.mp (hR.continuousAt (x := 0)) ε hε
    obtain ⟨δ, hδ, hq⟩ := Metric.continuousAt_iff.mp
      (hQ.continuous.continuousAt (x := 0)) (η / 6) (by positivity)
    refine ⟨δ, hδ, fun a p x hp hx r ht => ?_⟩
    have hsmall : ‖Q p‖ < η / 6 := by
      simpa [hQ0] using hq (x := p) (by simpa using hp)
    have hbound : ‖Q (x r)‖ ≤ 6 * ‖Q p‖ := by
      simpa only [Function.comp_apply, hx.1] using
        chain_bound (convex_Ici _) (hchain (a := a) hx.2) self_mem_Ici ht ht
    simpa [hR0, hinv (x r)] using hr (x := Q (x r)) (by rw [dist_zero_right]; linarith)
  · intro a p x hx
    have ht := (hR.tendsto 0).comp (chain_tendsto (hchain (a := a) hx.2))
    simpa only [hR0, ← Function.comp_assoc, hinv.id, Function.id_comp] using ht

theorem chained_periodicStabilizer : PeriodicStabilizer chainedSystem chainedFeedback := by
  refine periodicStabilizer_of_chained chainedSystem id id (fun _ u => u)
    chain_smooth contDiff_id continuous_id contDiff_snd (fun _ => rfl) rfl rfl ?_
    (fun _ _ _ _ h => h)
  funext i
  fin_cases i <;> simp [chainedSystem]


/-- For the benchmark sign `x₃' = x₁ u₂ - x₂ u₁`, the third chained coordinate
has derivative `x₂ u₁`. -/
def brockettCoordinates (x : X₃) : X₃ := ![x 0, x 1, (x 0 * x 1 - x 2) / 2]

def brockettFeedback : ℝ → X₃ → U₂ :=
  feedbackVia brockettCoordinates (fun _ u => u)

private theorem brockett_smooth : ContDiff ℝ ∞ (Function.uncurry brockettIntegrator) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, brockettIntegrator] <;> fun_prop

/-- The Brockett integrator has a smooth periodic global asymptotic stabilizer. -/
theorem brockett_periodicStabilizer : PeriodicStabilizer brockettIntegrator brockettFeedback := by
  let R : X₃ → X₃ := fun p => ![p 0, p 1, p 0 * p 1 - 2 * p 2]
  refine periodicStabilizer_of_chained brockettIntegrator brockettCoordinates R (fun _ u => u)
    brockett_smooth ?_ ?_ contDiff_snd ?_ ?_ rfl brockettIntegrator_equilibrium_zero ?_
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [brockettCoordinates] <;> fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [R] <;> fun_prop
  · intro p
    funext i
    fin_cases i <;> simp [R, brockettCoordinates]
    ring
  · funext i
    fin_cases i <;> simp [brockettCoordinates]
  · intro x u S r hx
    have hd := hasDerivWithinAt_pi.mp hx
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · exact hd 0
    · exact hd 1
    · convert (((hd 0).mul (hd 1)).sub (hd 2)).div_const 2 using 1
      all_goals first | rfl | (simp [chainedSystem, brockettCoordinates, brockettIntegrator]; ring)

/-- Heading, longitudinal displacement and signed transverse displacement. -/
def unicycleCoordinates (x : X₃) : X₃ :=
  ![x 2, x 0 * Real.cos (x 2) + x 1 * Real.sin (x 2),
    x 0 * Real.sin (x 2) - x 1 * Real.cos (x 2)]

/-- The benchmark input order is translational speed, then angular velocity. -/
def unicycleInput (x : X₃) (u : U₂) : U₂ := ![u 1 + unicycleCoordinates x 2 * u 0, u 0]

def unicycleFeedback : ℝ → X₃ → U₂ := feedbackVia unicycleCoordinates unicycleInput

private theorem unicycle_smooth : ContDiff ℝ ∞ (Function.uncurry unicycleKinematics) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, unicycleKinematics] <;> fun_prop

private theorem unicycle_change (x : ℝ → X₃) (u : U₂) (S : Set ℝ) (r : ℝ)
    (hx : HasDerivWithinAt x (unicycleKinematics (x r) (unicycleInput (x r) u)) S r) :
    HasDerivWithinAt (unicycleCoordinates ∘ x)
      (chainedSystem (unicycleCoordinates (x r)) u) S r := by
  have hd := hasDerivWithinAt_pi.mp hx
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact hd 2
  · convert ((hd 0).mul (hd 2).cos).add ((hd 1).mul (hd 2).sin) using 1
    all_goals try rfl
    simp [unicycleKinematics, unicycleInput, unicycleCoordinates, chainedSystem]
    linear_combination -(u 1 + (x r 0 * Real.sin (x r 2) - x r 1 * Real.cos (x r 2)) * u 0) *
      Real.sin_sq_add_cos_sq (x r 2)
  · convert ((hd 0).mul (hd 2).sin).sub ((hd 1).mul (hd 2).cos) using 1
    all_goals try rfl
    simp [unicycleKinematics, unicycleInput, unicycleCoordinates, chainedSystem]
    ring

/-- The unicycle has a smooth periodic global asymptotic stabilizer on real headings. -/
theorem unicycle_periodicStabilizer : PeriodicStabilizer unicycleKinematics unicycleFeedback := by
  let R : X₃ → X₃ := fun p =>
    ![p 1 * Real.cos (p 0) + p 2 * Real.sin (p 0), p 1 * Real.sin (p 0) - p 2 * Real.cos (p 0), p 0]
  refine periodicStabilizer_of_chained unicycleKinematics unicycleCoordinates R unicycleInput
    unicycle_smooth ?_ ?_ ?_ ?_ ?_ ?_ unicycleKinematics_equilibrium_zero unicycle_change
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [unicycleCoordinates] <;> fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [R] <;> fun_prop
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Function.uncurry, unicycleInput, unicycleCoordinates] <;> fun_prop
  · intro p
    funext i
    fin_cases i <;> simp [R, unicycleCoordinates]
    · linear_combination p 0 * Real.sin_sq_add_cos_sq (p 2)
    · linear_combination p 1 * Real.sin_sq_add_cos_sq (p 2)
  · funext i
    fin_cases i <;> simp [unicycleCoordinates]
  · funext i
    fin_cases i <;> simp [unicycleInput]


/-! ## Lie brackets of the benchmark control fields -/

def firstField (f : X₃ → U₂ → X₃) (p : X₃) := f p ![1, 0]
def secondField (f : X₃ → U₂ → X₃) (p : X₃) := f p ![0, 1]

/-- The two input fields and their first bracket already span the tangent space. -/
def BracketRankThree (f : X₃ → U₂ → X₃) (p : X₃) : Prop :=
  Submodule.span ℝ {firstField f p, secondField f p,
    VectorField.lieBracket ℝ (firstField f) (secondField f) p} = ⊤

private theorem bracket_coord {f : X₃ → U₂ → X₃} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (p : X₃) (i : Fin 3) :
    VectorField.lieBracket ℝ (firstField f) (secondField f) p i =
      fderiv ℝ (fun x => secondField f x i) p (firstField f p) -
      fderiv ℝ (fun x => firstField f x i) p (secondField f p) := by
  have hd (u : U₂) : DifferentiableAt ℝ (fun x => f x u) p :=
    (hf.differentiable (by simp)).differentiableAt.comp p
      (differentiableAt_id.prodMk (differentiableAt_const u))
  rw [fderiv_apply (show DifferentiableAt ℝ (secondField f) p from hd _),
    fderiv_apply (show DifferentiableAt ℝ (firstField f) p from hd _)]
  rfl

theorem brockett_lieBracket (p : X₃) :
    VectorField.lieBracket ℝ (firstField brockettIntegrator) (secondField brockettIntegrator) p =
      ![0, 0, 2] := by
  funext i
  rw [bracket_coord brockett_smooth]
  have hd (j : Fin 3) := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) j p).fderiv
  fin_cases i <;> simp [firstField, secondField, brockettIntegrator, fderiv_fun_neg, hd]
  norm_num

theorem unicycle_lieBracket (p : X₃) :
    VectorField.lieBracket ℝ (firstField unicycleKinematics) (secondField unicycleKinematics) p =
      ![Real.sin (p 2), -Real.cos (p 2), 0] := by
  funext i
  rw [bracket_coord unicycle_smooth]
  have hd := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) 2 p
  fin_cases i <;> simp [firstField, secondField, unicycleKinematics, hd.sin.fderiv, hd.cos.fderiv]

private theorem span_three (a b c : X₃)
    (h : ∀ v : X₃, ∃ r s t : ℝ, r • a + s • b + t • c = v) :
    Submodule.span ℝ {a, b, c} = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨r, s, t, rfl⟩ := h v
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ r (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ s (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ t (Submodule.subset_span (by simp)))

theorem brockett_larc (p : X₃) : BracketRankThree brockettIntegrator p := by
  unfold BracketRankThree
  rw [brockett_lieBracket]
  apply span_three
  intro v
  refine ⟨v 0, v 1, (v 2 + v 0 * p 1 - v 1 * p 0) / 2, ?_⟩
  funext i
  fin_cases i <;> simp [firstField, secondField, brockettIntegrator]

theorem unicycle_larc (p : X₃) : BracketRankThree unicycleKinematics p := by
  unfold BracketRankThree
  rw [unicycle_lieBracket]
  apply span_three
  intro v
  refine ⟨v 0 * Real.cos (p 2) + v 1 * Real.sin (p 2), v 2,
    v 0 * Real.sin (p 2) - v 1 * Real.cos (p 2), ?_⟩
  funext i
  fin_cases i <;> simp [firstField, secondField, unicycleKinematics]
  · linear_combination v 0 * Real.sin_sq_add_cos_sq (p 2)
  · linear_combination v 1 * Real.sin_sq_add_cos_sq (p 2)

/-- Both smooth driftless benchmarks have full bracket rank everywhere and
have the explicit periodic stabilizers proved above. -/
theorem benchmark_rank_and_stabilization :
    ∀ f ∈ ({brockettIntegrator, unicycleKinematics} : Set (X₃ → U₂ → X₃)),
      ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ p u, f p u = u 0 • firstField f p + u 1 • secondField f p) ∧
      (∀ p, BracketRankThree f p) ∧ ∃ k, PeriodicStabilizer f k := by
  intro f hf
  rcases hf with rfl | h
  · refine ⟨brockett_smooth, ?_, brockett_larc, brockettFeedback, brockett_periodicStabilizer⟩
    intro p u
    funext i
    fin_cases i <;> simp [firstField, secondField, brockettIntegrator]
    ring
  · obtain rfl := Set.mem_singleton_iff.mp h
    refine ⟨unicycle_smooth, ?_, unicycle_larc, unicycleFeedback, unicycle_periodicStabilizer⟩
    intro p u
    funext i
    fin_cases i <;> simp [firstField, secondField, unicycleKinematics]


/-! ## Obstruction to exponential stabilization -/

/-- A local exponential estimate, even allowing a choice of just one solution
per initial state and fixing the initial time. -/
def LocallyExponential (f : X₃ → U₂ → X₃) (k : ℝ → X₃ → U₂) (τ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : X₃, ‖p‖ < δ →
    ∃ x, ClosedLoop f k τ p x ∧ ∀ t ≥ 0, ‖x t‖ ≤ K * Real.exp (-rate * t) * ‖p‖

/-- At the origin the entire third row of the closed-loop Jacobian vanishes. -/
theorem brockett_thirdRow_zero {k : ℝ → X₃ → U₂} (a : ℝ)
    (hk : DifferentiableAt ℝ (k a) 0) (h0 : k a 0 = 0) (v : X₃) :
    fderiv ℝ (fun p => brockettIntegrator p (k a p)) 0 v 2 = 0 := by
  have hf : DifferentiableAt ℝ (fun p => brockettIntegrator p (k a p)) 0 :=
    (brockett_smooth.differentiable (by simp)).differentiableAt.comp 0
      (differentiableAt_id.prodMk hk)
  have hp (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i (0 : X₃)
  have hu (i : Fin 2) := hasFDerivAt_pi'.mp hk.hasFDerivAt i
  have hd := ((hp 0).fun_mul (hu 1)).fun_sub ((hp 1).fun_mul (hu 0))
  have he : fderiv ℝ (fun p => brockettIntegrator p (k a p) 2) 0 = 0 := by
    simpa [brockettIntegrator, h0] using hd.fderiv
  rw [fderiv_apply hf 2] at he
  exact DFunLike.congr_fun he v

private theorem third_bound (p : X₃) (u : U₂) {M : ℝ} (hu : ‖u‖ ≤ M * ‖p‖) :
    ‖brockettIntegrator p u 2‖ ≤ 2 * M * ‖p‖ ^ 2 := by
  have hm (i : Fin 3) (j : Fin 2) : |p i * u j| ≤ ‖p‖ * (M * ‖p‖) := by
    rw [abs_mul]
    exact mul_le_mul (coord_le p i) ((coord_le u j).trans hu) (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact (abs_sub (p 0 * u 1) (p 1 * u 0)).trans (by linarith only [hm 0 1, hm 1 0])

private theorem vertical_norm {ε : ℝ} (hε : 0 < ε) : ‖(![0, 0, ε] : X₃)‖ = ε := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro i
    fin_cases i <;> simp [hε.le, abs_of_pos hε]
  · simpa [abs_of_pos hε] using coord_le (![0, 0, ε] : X₃) 2

/-- Only a local linear bound on each finite time interval is needed. Fix a
time at which the proposed estimate would halve the norm. From a vertical
initial state of height ε, the third coordinate can move by at most O(ε²)
by that time. No differentiability with respect to time is required. -/
theorem brockett_no_exponential_of_growth {k : ℝ → X₃ → U₂} (a : ℝ)
    (hg : ∀ T > (0 : ℝ), ∃ M > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ p : X₃, ‖p‖ < ρ → ‖k (t + a) p‖ ≤ M * ‖p‖) :
    ¬ LocallyExponential brockettIntegrator k a := by
  rintro ⟨K, hK, rate, hrate, δ, hδ, hs⟩
  have hl : Tendsto (fun t => K * Real.exp (-rate * t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_neg_of_pos hrate))).const_mul K
  obtain ⟨T, hT, hhalf⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hl.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨M, hM, ρ, hρ, hg'⟩ := hg T hT
  obtain ⟨ε, hε, he⟩ := exists_between (lt_min hδ (lt_min (div_pos hρ hK)
    (show 0 < (1 / 2 : ℝ) / (2 * M * K ^ 2 * T) by positivity)))
  obtain ⟨hεδ, he'⟩ := lt_min_iff.mp he
  obtain ⟨hερ, he''⟩ := lt_min_iff.mp he'
  obtain ⟨x, hx, hxK⟩ := hs ![0, 0, ε] (by rwa [vertical_norm hε])
  rw [vertical_norm hε] at hxK
  have hbound (r : ℝ) (hr : 0 ≤ r) : ‖x r‖ ≤ K * ε := by
    have he1 : Real.exp (-rate * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr)
    exact (hxK r hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK.le he1) hε.le)
  let y (r : ℝ) := x r 2
  let d (r : ℝ) := brockettIntegrator (x r) (k (r + a) (x r)) 2
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : HasDerivWithinAt y (d r) (Icc 0 T) r :=
    (hasDerivWithinAt_pi.mp (hx.2 r hr.1) 2).mono Icc_subset_Ici_self
  have hle (r : ℝ) (hr : r ∈ Ico (0 : ℝ) T) : ‖d r‖ ≤ 2 * M * (K * ε) ^ 2 := by
    have hb := hbound r hr.1
    have hrho : ‖x r‖ < ρ := hb.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hερ)
    exact (third_bound _ _ (hg' r (Ico_subset_Icc_self hr) _ hrho)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity))
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment' hd hle T (right_mem_Icc.mpr hT.le)
  have hy0 : y 0 = ε := by unfold y; rw [hx.1]; rfl
  rw [Real.norm_eq_abs, hy0, sub_zero] at hdiff
  have hmove : |y T - ε| < ε / 2 := by
    apply hdiff.trans_lt
    have hl' := (lt_div_iff₀ (by positivity : 0 < 2 * M * K ^ 2 * T)).mp he''
    linarith only [mul_lt_mul_of_pos_right hl' hε]
  have hend : y T < ε / 2 := by
    have hu := (le_abs_self _).trans ((coord_le (x T) 2).trans (hxK T hT.le))
    exact hu.trans_lt (by linarith only [mul_lt_mul_of_pos_right hhalf hε])
  linarith only [hend, (abs_lt.mp hmove).1]

/-- A time-uniform bound on the state Jacobian near zero suffices, without
any uniform continuity assumption on that Jacobian. -/
theorem brockett_no_exponential {k : ℝ → X₃ → U₂} (a : ℝ)
    (h0 : ∀ t, k t 0 = 0) (hk : ∀ t, ContDiff ℝ 1 (k t))
    {M ρ : ℝ} (hρ : 0 < ρ) (hb : ∀ t p, ‖p‖ < ρ → ‖fderiv ℝ (k t) p‖ ≤ M) :
    ¬ LocallyExponential brockettIntegrator k a := by
  apply brockett_no_exponential_of_growth
  intro T _
  refine ⟨|M| + 1, by positivity, ρ, hρ, fun r _ p hp => ?_⟩
  have h := (convex_ball (0 : X₃) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hk (r + a)).differentiable one_ne_zero x)
    (fun x hx => (hb (r + a) x (by simpa [mem_ball] using hx)).trans
      (show M ≤ |M| + 1 by linarith [le_abs_self M]))
    (mem_ball_self hρ) (show p ∈ ball (0 : X₃) ρ by simpa [mem_ball] using hp)
  simpa only [h0, sub_zero] using h

/-- For jointly locally Lipschitz feedback, compactness supplies the needed
bounds on finite time intervals, even if the gains grow with time. -/
theorem brockett_no_exponential_of_locallyLipschitz {k : ℝ → X₃ → U₂} (a : ℝ)
    (h0 : ∀ t, k t 0 = 0) (hk : LocallyLipschitz (Function.uncurry k)) :
    ¬ LocallyExponential brockettIntegrator k a := by
  apply brockett_no_exponential_of_growth
  intro T _
  have hc := (isCompact_Icc (a := a) (b := T + a)).prod (isCompact_closedBall (0 : X₃) 1)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hk.locallyLipschitzOn
  refine ⟨(L : ℝ) + 1, by positivity, 1, one_pos, fun r hr p hp => ?_⟩
  have ht : r + a ∈ Icc a (T + a) := ⟨le_add_of_nonneg_left hr.1, add_le_add_left hr.2 _⟩
  have he := hL.norm_sub_le (x := (r + a, p)) (y := (r + a, 0))
    ⟨ht, by simpa [mem_closedBall] using hp.le⟩ ⟨ht, mem_closedBall_self zero_le_one⟩
  have hh : ‖k (r + a) p‖ ≤ L * ‖p‖ := by
    simpa [Function.uncurry, h0, Prod.norm_def] using he
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- The explicit smooth stabilizer above is subject to the same obstruction. -/
theorem brockettFeedback_not_exponential (a : ℝ) :
    ¬ LocallyExponential brockettIntegrator brockettFeedback a :=
  brockett_no_exponential_of_locallyLipschitz a brockett_periodicStabilizer.2.2.1
    (brockett_periodicStabilizer.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz

end ControlPaperLib.Applications.TimeVarying
end
