import ControlPaperLib.Composition.PassivityAndSmallGain
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Causal feedback on extended L₂

Signals are identified up to almost-everywhere equality. A compatible family of
zero-extended finite histories represents an extended signal without imposing
finite energy on the whole half-line. The feedback estimates use zero initial data.

Reference: G. Zames, On the input-output stability of time-varying nonlinear
feedback systems, Part I, IEEE Transactions on Automatic Control 11 (1966), 228–238.
-/

set_option autoImplicit false

namespace ControlPaperLib.Composition

open MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

/-- Square-integrable signals on the nonnegative real half-line. -/
abbrev HalfLineL2 (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume.restrict (Ici (0 : ℝ)))

variable {E : Type*} [NormedAddCommGroup E]

/-- Keep a signal through time T and set its future to zero. -/
def truncate (T : ℝ) (u : ℝ → E) (t : ℝ) : E := if t ≤ T then u t else 0

private def cutFn (T : ℝ≥0) (x : HalfLineL2 E) : HalfLineL2 E :=
  ((Lp.memLp x).indicator (measurableSet_Iic (a := (T : ℝ))).nullMeasurableSet).toLp _

private theorem cutFn_ae (T : ℝ≥0) (x : HalfLineL2 E) :
    ⇑(cutFn T x) =ᵐ[volume.restrict (Ici 0)] truncate T x :=
  MemLp.coeFn_toLp _

private theorem cutFn_le (T : ℝ≥0) (x : HalfLineL2 E) : ‖cutFn T x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutFn_ae T x] with t ht
  rw [ht]
  exact norm_indicator_le_norm_self (s := Iic (T : ℝ)) x t

variable [InnerProductSpace ℝ E]

/-- The orthogonal time projection on the half-line Hilbert space. -/
def cutL2 (T : ℝ≥0) : HalfLineL2 E →L[ℝ] HalfLineL2 E :=
  LinearMap.mkContinuous
    { toFun := cutFn T
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [cutFn_ae T (x + y), Lp.coeFn_add (cutFn T x) (cutFn T y),
          cutFn_ae T x, cutFn_ae T y, Lp.coeFn_add x y] with t h₁ h₂ hx hy h
        rw [h₁, h₂, Pi.add_apply, hx, hy]
        by_cases ht : t ≤ T <;> simp only [truncate, ht, ite_true, ite_false, h, Pi.add_apply,
          zero_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [cutFn_ae T (c • x), Lp.coeFn_smul c (cutFn T x),
          cutFn_ae T x, Lp.coeFn_smul c x] with t h₁ h₂ hx h
        by_cases ht : t ≤ T <;> simp [h₁, h₂, hx, truncate, ht, h] }
    1 (fun x => by simpa using cutFn_le T x)

theorem cutL2_ae (T : ℝ≥0) (x : HalfLineL2 E) :
    ⇑(cutL2 T x) =ᵐ[volume.restrict (Ici 0)] truncate T x := cutFn_ae T x

theorem norm_cutL2_le (T : ℝ≥0) (x : HalfLineL2 E) : ‖cutL2 T x‖ ≤ ‖x‖ := cutFn_le T x

theorem cutL2_cutL2 {S T : ℝ≥0} (h : S ≤ T) (x : HalfLineL2 E) :
    cutL2 S (cutL2 T x) = cutL2 S x := by
  apply Lp.ext
  filter_upwards [cutL2_ae S (cutL2 T x), cutL2_ae S x, cutL2_ae T x] with t h₁ h₂ ht
  by_cases hs : t ≤ S
  · simp [h₁, h₂, ht, truncate, hs, hs.trans (show (S : ℝ) ≤ T from h)]
  · simp [h₁, h₂, truncate, hs]

/-- An extended signal consists of compatible L₂ histories for all finite horizons. -/
@[ext] structure L2e (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  cut : ℝ≥0 → HalfLineL2 E
  compatible : ∀ {S T : ℝ≥0}, S ≤ T → cutL2 S (cut T) = cut S

namespace L2e

instance : Zero (L2e E) := ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩
instance : Add (L2e E) := ⟨fun u v => ⟨fun T => u.cut T + v.cut T, fun h => by
  rw [map_add, u.compatible h, v.compatible h]⟩⟩
instance : Sub (L2e E) := ⟨fun u v => ⟨fun T => u.cut T - v.cut T, fun h => by
  rw [map_sub, u.compatible h, v.compatible h]⟩⟩

@[simp] theorem cut_zero (T : ℝ≥0) : (0 : L2e E).cut T = 0 := rfl
@[simp] theorem cut_add (u v : L2e E) (T : ℝ≥0) : (u + v).cut T = u.cut T + v.cut T := rfl
@[simp] theorem cut_sub (u v : L2e E) (T : ℝ≥0) : (u - v).cut T = u.cut T - v.cut T := rfl

/-- Regard a globally square-integrable signal as an extended one. -/
def ofL2 (x : HalfLineL2 E) : L2e E := ⟨fun T => cutL2 T x, fun h => cutL2_cutL2 h x⟩

@[simp] theorem cut_ofL2 (x : HalfLineL2 E) (T : ℝ≥0) : (ofL2 x).cut T = cutL2 T x := rfl

/-- Construct an extended signal from a function with square-integrable truncations. -/
def ofSignal (f : ℝ → E)
    (hf : ∀ T : ℝ≥0, MemLp (truncate T f) 2 (volume.restrict (Ici 0))) : L2e E where
  cut T := (hf T).toLp _
  compatible := by
    intro S T h
    apply Lp.ext
    filter_upwards [cutL2_ae S ((hf T).toLp _), (hf T).coeFn_toLp, (hf S).coeFn_toLp]
      with t h₁ h₂ h₃
    by_cases hs : t ≤ S
    · simp [h₁, h₂, h₃, truncate, hs, hs.trans (show (S : ℝ) ≤ T from h)]
    · simp [h₁, h₃, truncate, hs]

/-- Choose a single function by taking the history at the first integer horizon
covering each time. Only countably many representatives enter this choice. -/
def representative (u : L2e E) (t : ℝ) : E := u.cut ⌈t⌉₊ t

theorem cut_ae (u : L2e E) (T : ℝ≥0) :
    ⇑(u.cut T) =ᵐ[volume.restrict (Ici 0)] truncate T u.representative := by
  have h (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      t ≤ (T : ℝ) → t ≤ n → u.cut T t = u.cut n t := by
    rcases le_total T (n : ℝ≥0) with hn | hn
    · have h := cutL2_ae T (u.cut n)
      rw [u.compatible hn] at h
      filter_upwards [h] with t ht htT _
      simpa only [truncate, ite_eq_left htT] using ht
    · have h := cutL2_ae n (u.cut T)
      rw [u.compatible hn] at h
      filter_upwards [h] with t ht _ htn
      simpa only [truncate, NNReal.coe_natCast, ite_eq_left htn] using ht.symm
  have hs := cutL2_ae T (u.cut T)
  rw [u.compatible le_rfl] at hs
  filter_upwards [ae_all_iff.mpr h, hs] with t ht hself
  by_cases htT : t ≤ T
  · rw [truncate, ite_eq_left htT]
    exact ht ⌈t⌉₊ htT (Nat.le_ceil t)
  · simpa only [truncate, ite_eq_right htT] using hself

/-- On a global L₂ input, choosing representatives preserves the input almost everywhere. -/
theorem representative_ofL2 (x : HalfLineL2 E) :
    (ofL2 x).representative =ᵐ[volume.restrict (Ici 0)] x := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => cutL2_ae n x)] with t ht
  have h : t ≤ ((⌈t⌉₊ : ℝ≥0) : ℝ) := by simpa only [NNReal.coe_natCast] using Nat.le_ceil t
  simpa only [representative, cut_ofL2, truncate, ite_eq_left h] using ht ⌈t⌉₊

theorem ofL2_injective : Function.Injective (ofL2 (E := E)) := by
  intro x y h
  apply Lp.ext
  apply (representative_ofL2 x).symm.trans
  rw [h]
  exact representative_ofL2 y

theorem representative_memLp (u : L2e E) (T : ℝ≥0) :
    MemLp (truncate T u.representative) 2 (volume.restrict (Ici 0)) :=
  (Lp.memLp (u.cut T)).ae_eq (u.cut_ae T)

theorem ofSignal_representative (u : L2e E) :
    ofSignal u.representative u.representative_memLp = u := by
  apply L2e.ext
  funext T
  exact Lp.ext ((u.representative_memLp T).coeFn_toLp.trans (u.cut_ae T).symm)

end L2e

/-- L₂ norm on the interval from zero through T. -/
def truncL2Norm (T : ℝ≥0) (u : L2e E) : ℝ := ‖u.cut T‖

/-- Real L₂ pairing on the interval from zero through T. -/
def truncL2Inner (T : ℝ≥0) (u v : L2e E) : ℝ := ⟪u.cut T, v.cut T⟫

theorem truncL2Inner_eq_integral (T : ℝ≥0) (u v : L2e E) :
    truncL2Inner T u v = ∫ t in Icc (0 : ℝ) T, ⟪u.representative t, v.representative t⟫ := by
  rw [truncL2Inner, L2.inner_def, ← Iic_inter_Ici,
    ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [u.cut_ae T, v.cut_ae T] with t hu hv
  by_cases h : t ≤ T <;> simp [hu, hv, truncate, h]

private theorem inner_cutL2 (T : ℝ≥0) (x : HalfLineL2 E) :
    ⟪cutL2 T x, x⟫ = ‖cutL2 T x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutL2_ae T x] with t ht
  by_cases h : t ≤ T <;> simp [ht, truncate, h]

/-- Uniformly bounded compatible histories converge in L₂. Thus a bound on
all finite horizons gives the same bound on the genuine half-line norm. -/
theorem L2e.exists_of_bounded [CompleteSpace E] (u : L2e E) {B : ℝ}
    (hb : ∀ T, truncL2Norm T u ≤ B) :
    ∃ x : HalfLineL2 E, L2e.ofL2 x = u ∧ ‖x‖ ≤ B := by
  let a (T : ℝ≥0) := ‖u.cut T‖
  have hm : Monotone a := by
    intro S T h
    simpa only [u.compatible h] using norm_cutL2_le S (u.cut T)
  have hB : BddAbove (range a) := ⟨B, forall_mem_range.mpr hb⟩
  have hc : CauchySeq u.cut := by
    apply cauchySeq_of_le_tendsto_0' (fun T => Real.sqrt ((⨆ S, a S) ^ 2 - a T ^ 2))
    · intro S T h
      apply Real.le_sqrt_of_sq_le
      have hi := inner_cutL2 S (u.cut T)
      rw [u.compatible h] at hi
      rw [dist_eq_norm, norm_sub_sq_real, hi]
      have ht : ‖u.cut T‖ ^ 2 ≤ (⨆ S, a S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hB T) _
      dsimp only [a]
      linarith only [ht]
    · have hl : Tendsto a atTop (𝓝 (⨆ S, a S)) := tendsto_atTop_ciSup hm hB
      have hz := ((tendsto_const_nhds (x := (⨆ S, a S) ^ 2)).sub (hl.pow 2)).sqrt
      rw [sub_self, Real.sqrt_zero] at hz
      exact hz
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, L2e.ext ?_, le_of_tendsto hx.norm (Eventually.of_forall hb)⟩
  funext S
  exact tendsto_nhds_unique_of_eventuallyEq ((cutL2 S).continuous.continuousAt.tendsto.comp hx)
    tendsto_const_nhds ((eventually_ge_atTop S).mono fun _ h => u.compatible h)

section Feedback

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The finite-horizon operator acts on zero-extended L₂ histories. -/
def horizonOp (H : L2e E → L2e F) (T : ℝ≥0) (x : HalfLineL2 E) : HalfLineL2 F :=
  (H (L2e.ofL2 x)).cut T

/-- The output through T depends only on the input through T. -/
def IsCausal (H : L2e E → L2e F) : Prop :=
  ∀ T u, (H u).cut T = horizonOp H T (u.cut T)

/-- Uniform zero-bias L₂ gain over finite time intervals. -/
def HasL2eGain (H : L2e E → L2e F) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ T u, truncL2Norm T (H u) ≤ γ * truncL2Norm T u

/-- Incremental gain with zero response to the zero input. -/
def HasIncrementalL2eGain (H : L2e E → L2e F) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ H 0 = 0 ∧ ∀ T u v, truncL2Norm T (H u - H v) ≤ γ * truncL2Norm T (u - v)

variable {H : L2e E → L2e F} {γ : ℝ}

theorem HasIncrementalL2eGain.gain (h : HasIncrementalL2eGain H γ) : HasL2eGain H γ := by
  refine ⟨h.1, fun T u => ?_⟩
  simpa only [h.2.1, truncL2Norm, L2e.cut_sub, L2e.cut_zero, sub_zero] using h.2.2 T u 0

theorem HasIncrementalL2eGain.causal (h : HasIncrementalL2eGain H γ) : IsCausal H := by
  intro T u
  have hb := h.2.2 T u (L2e.ofL2 (u.cut T))
  simp only [truncL2Norm, L2e.cut_sub, L2e.cut_ofL2, u.compatible le_rfl, sub_self,
    norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

theorem HasIncrementalL2eGain.horizon (h : HasIncrementalL2eGain H γ)
    (T : ℝ≥0) (x y : HalfLineL2 E) :
    ‖horizonOp H T x - horizonOp H T y‖ ≤ γ * ‖x - y‖ := by
  have hxy := h.2.2 T (L2e.ofL2 x) (L2e.ofL2 y)
  simp only [truncL2Norm, L2e.cut_sub, L2e.cut_ofL2, ← map_sub] at hxy
  exact hxy.trans (mul_le_mul_of_nonneg_left (norm_cutL2_le T (x - y)) h.1)

theorem IsCausal.cut_horizonOp (h : IsCausal H) {S T : ℝ≥0} (hst : S ≤ T)
    (x : HalfLineL2 E) : cutL2 S (horizonOp H T x) = horizonOp H S (cutL2 S x) :=
  ((H (L2e.ofL2 x)).compatible hst).trans (h S (L2e.ofL2 x))

/-- The two negative-feedback equations in the extended signal spaces. -/
def IsL2eFeedback (H₁ : L2e E → L2e F) (H₂ : L2e F → L2e E)
    (u₁ : L2e E) (u₂ : L2e F) (e : L2e E × L2e F) : Prop :=
  e.1 = u₁ - H₂ e.2 ∧ e.2 = u₂ + H₁ e.1

/-- Finite-horizon equations with all four signals extended by zero after T. -/
def IsHorizonFeedback (H₁ : L2e E → L2e F) (H₂ : L2e F → L2e E)
    (u₁ : L2e E) (u₂ : L2e F) (T : ℝ≥0) (e : HalfLineL2 E × HalfLineL2 F) : Prop :=
  e.1 = u₁.cut T - horizonOp H₂ T e.2 ∧ e.2 = u₂.cut T + horizonOp H₁ T e.1

variable {H₁ : L2e E → L2e F} {H₂ : L2e F → L2e E} {γ₁ γ₂ : ℝ}
  {u₁ : L2e E} {u₂ : L2e F} {e : L2e E × L2e F}

theorem IsHorizonFeedback.restrict {S T : ℝ≥0} {x : HalfLineL2 E × HalfLineL2 F}
    (hx : IsHorizonFeedback H₁ H₂ u₁ u₂ T x) (hc₁ : IsCausal H₁) (hc₂ : IsCausal H₂)
    (hst : S ≤ T) : IsHorizonFeedback H₁ H₂ u₁ u₂ S (cutL2 S x.1, cutL2 S x.2) := by
  constructor
  · simp only [hx.1, map_sub, u₁.compatible hst, hc₂.cut_horizonOp hst]
  · simp only [hx.2, map_add, u₂.compatible hst, hc₁.cut_horizonOp hst]

theorem isL2eFeedback_iff_horizon (hc₁ : IsCausal H₁) (hc₂ : IsCausal H₂) :
    IsL2eFeedback H₁ H₂ u₁ u₂ e ↔
      ∀ T, IsHorizonFeedback H₁ H₂ u₁ u₂ T (e.1.cut T, e.2.cut T) := by
  constructor
  · intro he T
    constructor
    · exact (congrArg (fun x => L2e.cut x T) he.1).trans
        (congrArg (u₁.cut T - ·) (hc₂ T e.2))
    · exact (congrArg (fun x => L2e.cut x T) he.2).trans
        (congrArg (u₂.cut T + ·) (hc₁ T e.1))
  · intro h
    constructor
    · apply L2e.ext
      funext T
      rw [L2e.cut_sub, hc₂ T e.2]
      exact (h T).1
    · apply L2e.ext
      funext T
      rw [L2e.cut_add, hc₁ T e.1]
      exact (h T).2

section WellPosedness

variable [CompleteSpace E]

/-- Banach's fixed point theorem on the first port yields a unique pair on [0,T]. -/
theorem zames_small_gain_horizon (h₁ : HasIncrementalL2eGain H₁ γ₁)
    (h₂ : HasIncrementalL2eGain H₂ γ₂) (hloop : γ₁ * γ₂ < 1)
    (u₁ : L2e E) (u₂ : L2e F) (T : ℝ≥0) :
    ∃! x, IsHorizonFeedback H₁ H₂ u₁ u₂ T x := by
  let g (x : HalfLineL2 E) := u₂.cut T + horizonOp H₁ T x
  let f (x : HalfLineL2 E) := u₁.cut T - horizonOp H₂ T (g x)
  have hc : ContractingWith ⟨γ₁ * γ₂, mul_nonneg h₁.1 h₂.1⟩ f := by
    refine ⟨hloop, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖u₁.cut T - _ - (u₁.cut T - _)‖ ≤ γ₁ * γ₂ * ‖x - y‖
    rw [sub_sub_sub_cancel_left, norm_sub_rev, mul_comm γ₁, mul_assoc]
    refine (h₂.horizon T (g x) (g y)).trans (mul_le_mul_of_nonneg_left ?_ h₂.1)
    simpa only [g, add_sub_add_left_eq_sub] using h₁.horizon T x y
  let z := ContractingWith.fixedPoint f hc
  refine ⟨(z, g z), ⟨hc.fixedPoint_isFixedPt.symm, rfl⟩, ?_⟩
  intro y hy
  have hy₂ : y.2 = g y.1 := hy.2
  have hy₁ : y.1 = z := hc.fixedPoint_unique (show f y.1 = y.1 by
    unfold f
    rw [← hy₂]
    exact hy.1.symm)
  exact Prod.ext hy₁ (hy₂.trans (congrArg g hy₁))

/-- Uniqueness on shorter intervals forces the finite solutions to agree.
Their compatible histories give the unique global extended feedback solution. -/
theorem zames_small_gain_wellPosed (h₁ : HasIncrementalL2eGain H₁ γ₁)
    (h₂ : HasIncrementalL2eGain H₂ γ₂) (hloop : γ₁ * γ₂ < 1)
    (u₁ : L2e E) (u₂ : L2e F) : ∃! e, IsL2eFeedback H₁ H₂ u₁ u₂ e := by
  have hu := zames_small_gain_horizon h₁ h₂ hloop u₁ u₂
  choose x hx using fun T => (hu T).exists
  have hst {S T : ℝ≥0} (h : S ≤ T) : (cutL2 S (x T).1, cutL2 S (x T).2) = x S :=
    (hu S).unique ((hx T).restrict h₁.causal h₂.causal h) (hx S)
  let e₁ : L2e E := ⟨fun T => (x T).1, fun h => congrArg Prod.fst (hst h)⟩
  let e₂ : L2e F := ⟨fun T => (x T).2, fun h => congrArg Prod.snd (hst h)⟩
  refine ⟨(e₁, e₂), (isL2eFeedback_iff_horizon h₁.causal h₂.causal).mpr hx, ?_⟩
  intro y hy
  have heq (T : ℝ≥0) := (hu T).unique
    ((isL2eFeedback_iff_horizon h₁.causal h₂.causal).mp hy T) (hx T)
  exact Prod.ext (L2e.ext (funext fun T => congrArg Prod.fst (heq T)))
    (L2e.ext (funext fun T => congrArg Prod.snd (heq T)))

end WellPosedness


/-- The two sharp small-gain estimates need only ordinary gains along a solution. -/
theorem zames_small_gain_bounds (h₁ : HasL2eGain H₁ γ₁) (h₂ : HasL2eGain H₂ γ₂)
    (hloop : γ₁ * γ₂ < 1) (he : IsL2eFeedback H₁ H₂ u₁ u₂ e) (T : ℝ≥0) :
    truncL2Norm T e.1 ≤ (truncL2Norm T u₁ + γ₂ * truncL2Norm T u₂) / (1 - γ₁ * γ₂) ∧
    truncL2Norm T e.2 ≤ (truncL2Norm T u₂ + γ₁ * truncL2Norm T u₁) / (1 - γ₁ * γ₂) := by
  have ha : truncL2Norm T e.1 ≤ truncL2Norm T u₁ + γ₂ * truncL2Norm T e.2 := by
    rw [he.1]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (h₂.2 T e.2))
  have hb : truncL2Norm T e.2 ≤ truncL2Norm T u₂ + γ₁ * truncL2Norm T e.1 := by
    rw [he.2]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (h₁.2 T e.1))
  rw [le_div_iff₀ (sub_pos.mpr hloop), le_div_iff₀ (sub_pos.mpr hloop)]
  constructor
  · linarith only [ha, mul_le_mul_of_nonneg_left hb h₂.1]
  · linarith only [hb, mul_le_mul_of_nonneg_left ha h₁.1]

/-- For L₂ inputs every extended solution has L₂ representatives with the same
bounds on the entire half-line. -/
theorem zames_small_gain_L2 [CompleteSpace E] [CompleteSpace F]
    (h₁ : HasL2eGain H₁ γ₁) (h₂ : HasL2eGain H₂ γ₂) (hloop : γ₁ * γ₂ < 1)
    {x : HalfLineL2 E} {y : HalfLineL2 F}
    (he : IsL2eFeedback H₁ H₂ (L2e.ofL2 x) (L2e.ofL2 y) e) :
    ∃ a : HalfLineL2 E, ∃ b : HalfLineL2 F, L2e.ofL2 a = e.1 ∧ L2e.ofL2 b = e.2 ∧
      ‖a‖ ≤ (‖x‖ + γ₂ * ‖y‖) / (1 - γ₁ * γ₂) ∧
      ‖b‖ ≤ (‖y‖ + γ₁ * ‖x‖) / (1 - γ₁ * γ₂) := by
  have h := zames_small_gain_bounds h₁ h₂ hloop he
  have hd := (sub_pos.mpr hloop).le
  obtain ⟨a, ha, ha'⟩ := e.1.exists_of_bounded fun T => (h T).1.trans
    (div_le_div_of_nonneg_right (add_le_add (norm_cutL2_le T x)
      (mul_le_mul_of_nonneg_left (norm_cutL2_le T y) h₂.1)) hd)
  obtain ⟨b, hb, hb'⟩ := e.2.exists_of_bounded fun T => (h T).2.trans
    (div_le_div_of_nonneg_right (add_le_add (norm_cutL2_le T y)
      (mul_le_mul_of_nonneg_left (norm_cutL2_le T x) h₁.1)) hd)
  exact ⟨a, b, ha, hb, ha', hb'⟩

end Feedback

section Neumann

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Causality for operators defined on the half-line L₂ spaces. -/
def IsCausalL2 (A : HalfLineL2 E →L[ℝ] HalfLineL2 F) : Prop :=
  ∀ T x, cutL2 T (A x) = cutL2 T (A (cutL2 T x))

private theorem causal_right_inverse {A B : HalfLineL2 E →L[ℝ] HalfLineL2 E}
    (hc : IsCausalL2 A) (ha : ‖A‖ < 1) (hb : (1 + A) * B = 1) : IsCausalL2 B := by
  intro T x
  let d := B x - B (cutL2 T x)
  have hid (y : HalfLineL2 E) : B y + A (B y) = y :=
    DFunLike.congr_fun hb y
  have hd : d + A d = x - cutL2 T x := by
    unfold d
    rw [map_sub, sub_add_sub_comm, hid, hid]
  have hz : cutL2 T d + cutL2 T (A (cutL2 T d)) = 0 := by
    rw [← hc T d, ← map_add, hd, map_sub, cutL2_cutL2 le_rfl, sub_self]
  have hnorm : ‖cutL2 T d‖ ≤ ‖A‖ * ‖cutL2 T d‖ := calc
    ‖cutL2 T d‖ = ‖cutL2 T (A (cutL2 T d))‖ := by
      exact (congrArg norm (eq_neg_of_add_eq_zero_left hz)).trans (norm_neg _)
    _ ≤ _ := (norm_cutL2_le _ _).trans (A.le_opNorm _)
  have he : cutL2 T d = 0 := by
    by_contra h
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) ha).not_ge hnorm
  exact sub_eq_zero.mp ((map_sub (cutL2 T) _ _).symm.trans he)

private theorem neumann_series {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (A : G →L[ℝ] G) {q : ℝ} (ha : ‖A‖ ≤ q) (hq : q < 1) :
    let B := ∑' k : ℕ, (-1 : ℝ) ^ k • A ^ k
    Summable (fun k : ℕ => ‖(-1 : ℝ) ^ k • A ^ k‖) ∧
      (1 + A) * B = 1 ∧ B * (1 + A) = 1 ∧ ‖B‖ ≤ 1 / (1 - q) := by
  have hneg : ‖-A‖ < 1 := (norm_neg A).trans_lt (ha.trans_lt hq)
  have hr : (1 + A) * (∑' k : ℕ, (-A) ^ k) = 1 := by
    simpa only [sub_neg_eq_add] using mul_neg_geom_series (-A) hneg
  have hl : (∑' k : ℕ, (-A) ^ k) * (1 + A) = 1 := by
    simpa only [sub_neg_eq_add] using geom_series_mul_neg (-A) hneg
  have hk (k : ℕ) : (-1 : ℝ) ^ k • A ^ k = (-A) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ← ih]
      ext1 x
      simp only [smul_apply, mul_apply_eq_comp, neg_apply,
        map_neg, smul_neg, mul_smul, neg_one_smul]
  dsimp only
  simp only [hk]
  refine ⟨summable_norm_geometric_of_norm_lt_one hneg, hr, hl, ?_⟩
  have hid : ‖(1 : G →L[ℝ] G)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  apply (tsum_geometric_le_of_norm_lt_one (-A) hneg).trans
  rw [norm_neg A, ← one_div]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr hid)).trans
    (one_div_le_one_div_of_le (sub_pos.mpr hq) (sub_le_sub_left ha 1))

/-- Absolute convergence in operator norm, both inverse identities, causality
and the geometric gain bound for the inverse of I + H₂ H₁. -/
theorem zames_neumann_inverse [CompleteSpace E]
    {H₁ : HalfLineL2 E →L[ℝ] HalfLineL2 F} {H₂ : HalfLineL2 F →L[ℝ] HalfLineL2 E}
    {γ₁ γ₂ : ℝ} (hc₁ : IsCausalL2 H₁) (hc₂ : IsCausalL2 H₂)
    (h₁ : ‖H₁‖ ≤ γ₁) (h₂ : ‖H₂‖ ≤ γ₂) (hloop : γ₁ * γ₂ < 1) :
    let A := H₂.comp H₁
    let B := ∑' k : ℕ, (-1 : ℝ) ^ k • A ^ k
    Summable (fun k : ℕ => ‖(-1 : ℝ) ^ k • A ^ k‖) ∧
      (1 + A) * B = 1 ∧ B * (1 + A) = 1 ∧ IsCausalL2 B ∧
      ‖B‖ ≤ 1 / (1 - γ₁ * γ₂) := by
  let A := H₂.comp H₁
  have ha : ‖A‖ ≤ γ₁ * γ₂ := by
    rw [mul_comm]
    exact (H₂.opNorm_comp_le H₁).trans
      (mul_le_mul h₂ h₁ (norm_nonneg H₁) ((norm_nonneg H₂).trans h₂))
  have hc : IsCausalL2 A := by
    intro T x
    change cutL2 T (H₂ (H₁ x)) = cutL2 T (H₂ (H₁ (cutL2 T x)))
    rw [hc₂ T (H₁ x), hc₁ T x, ← hc₂ T (H₁ (cutL2 T x))]
  obtain ⟨hs, hr, hl, hb⟩ := neumann_series A ha hloop
  exact ⟨hs, hr, hl, causal_right_inverse hc (ha.trans_lt hloop) hr, hb⟩

end Neumann

section Passivity

/-- Causality and nonnegative supplied energy on every finite horizon. -/
def IsL2ePassive (H : L2e E → L2e E) : Prop :=
  IsCausal H ∧ ∀ T u, 0 ≤ truncL2Inner T (H u) u

/-- Input strictness lower-bounds the supply by the energy of the input. -/
def IsL2eInputStrictlyPassive (H : L2e E → L2e E) (δ : ℝ) : Prop :=
  IsCausal H ∧ 0 < δ ∧
    ∀ T u, δ * truncL2Norm T u ^ 2 ≤ truncL2Inner T (H u) u

variable {H₁ H₂ : L2e E → L2e E} {δ γ₂ : ℝ} {u₁ u₂ : L2e E} {e : L2e E × L2e E}

/-- The exact cancellation for a passive first block and an input-strict
second block leaves a term involving the first error and the second input. -/
theorem zames_passivity_energy (h₁ : IsL2ePassive H₁)
    (h₂ : IsL2eInputStrictlyPassive H₂ δ) (he : IsL2eFeedback H₁ H₂ u₁ u₂ e) (T : ℝ≥0) :
    δ * truncL2Norm T e.2 ^ 2 ≤
      truncL2Norm T u₁ * truncL2Norm T e.2 + truncL2Norm T u₂ * truncL2Norm T e.1 := by
  have hy₁ : (H₁ e.1).cut T = e.2.cut T - u₂.cut T := by
    rw [he.2, L2e.cut_add, add_sub_cancel_left]
  have hy₂ : (H₂ e.2).cut T = u₁.cut T - e.1.cut T := by
    rw [he.1, L2e.cut_sub, sub_sub_cancel]
  have hp := h₁.2 T e.1
  have hs := h₂.2.2 T e.2
  rw [truncL2Inner, hy₁, inner_sub_left] at hp
  rw [truncL2Inner, hy₂, inner_sub_left, real_inner_comm (e.2.cut T) (e.1.cut T)] at hs
  have h₃ := (le_abs_self _).trans (abs_real_inner_le_norm (u₁.cut T) (e.2.cut T))
  have h₄ := (neg_le_abs _).trans (abs_real_inner_le_norm (u₂.cut T) (e.1.cut T))
  unfold truncL2Norm at hs ⊢
  linarith only [hp, hs, h₃, h₄]

private theorem passive_bound {a b r s g d : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hg : 0 ≤ g) (hd : 0 < d)
    (ha : a ≤ r + g * b) (he : d * b ^ 2 ≤ r * b + s * a) :
    b ≤ s + (2 * r + g * s) / d := by
  rcases le_or_gt b s with h | h
  · exact h.trans (le_add_of_nonneg_right (div_nonneg
      (add_nonneg (mul_nonneg zero_le_two hr) (mul_nonneg hg hs)) hd.le))
  have hpos := hs.trans_lt h
  apply le_add_of_nonneg_of_le hs
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ hpos
  linarith only [he, mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_right h.le hr]

/-- With finite gain on the input-strict block, both errors have linear
bounds. No small-gain condition or gain bound on the first block is needed. -/
theorem zames_passivity_of_second_gain (h₁ : IsL2ePassive H₁)
    (h₂ : IsL2eInputStrictlyPassive H₂ δ) (hg : HasL2eGain H₂ γ₂)
    (he : IsL2eFeedback H₁ H₂ u₁ u₂ e) (T : ℝ≥0) :
    let b := truncL2Norm T u₂ + (2 * truncL2Norm T u₁ + γ₂ * truncL2Norm T u₂) / δ
    truncL2Norm T e.1 ≤ truncL2Norm T u₁ + γ₂ * b ∧ truncL2Norm T e.2 ≤ b := by
  have ha : truncL2Norm T e.1 ≤ truncL2Norm T u₁ + γ₂ * truncL2Norm T e.2 := by
    rw [he.1]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hg.2 T e.2))
  have hb := passive_bound (norm_nonneg (u₁.cut T))
    (norm_nonneg (u₂.cut T)) hg.1 h₂.2.1 ha (zames_passivity_energy h₁ h₂ he T)
  exact ⟨ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hg.1)), hb⟩

/-- The same passivity gains on the whole half-line for square-integrable inputs. -/
theorem zames_passivity_L2_of_second_gain [CompleteSpace E] (h₁ : IsL2ePassive H₁)
    (h₂ : IsL2eInputStrictlyPassive H₂ δ) (hg : HasL2eGain H₂ γ₂)
    {x y : HalfLineL2 E} (he : IsL2eFeedback H₁ H₂ (L2e.ofL2 x) (L2e.ofL2 y) e) :
    let b := ‖y‖ + (2 * ‖x‖ + γ₂ * ‖y‖) / δ
    ∃ a₁ a₂ : HalfLineL2 E, L2e.ofL2 a₁ = e.1 ∧ L2e.ofL2 a₂ = e.2 ∧
      ‖a₁‖ ≤ ‖x‖ + γ₂ * b ∧ ‖a₂‖ ≤ b := by
  have hb (T : ℝ≥0) :
      truncL2Norm T e.2 ≤ ‖y‖ + (2 * ‖x‖ + γ₂ * ‖y‖) / δ := by
    apply (zames_passivity_of_second_gain h₁ h₂ hg he T).2.trans
    apply add_le_add (norm_cutL2_le T y)
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (norm_cutL2_le T x) zero_le_two)
      (mul_le_mul_of_nonneg_left (norm_cutL2_le T y) hg.1)) h₂.2.1.le
  have ha (T : ℝ≥0) :
      truncL2Norm T e.1 ≤ ‖x‖ + γ₂ * (‖y‖ + (2 * ‖x‖ + γ₂ * ‖y‖) / δ) := by
    rw [he.1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_cutL2_le T x)
      ((hg.2 T e.2).trans (mul_le_mul_of_nonneg_left (hb T) hg.1)))
  obtain ⟨a₁, h₁', ha₁⟩ := e.1.exists_of_bounded ha
  obtain ⟨a₂, h₂', ha₂⟩ := e.2.exists_of_bounded hb
  exact ⟨a₁, a₂, h₁', h₂', ha₁, ha₂⟩

end Passivity

section Counterexample

private theorem exp_mem (u : L2e ℝ) (T : ℝ≥0) :
    MemLp (fun t => Real.exp t * u.cut T t) 2 (volume.restrict (Ici (0 : ℝ))) := by
  apply (Lp.memLp (u.cut T)).of_le_mul (c := Real.exp T)
    (Real.continuous_exp.aestronglyMeasurable.mul (Lp.memLp (u.cut T)).aestronglyMeasurable)
  filter_upwards [u.cut_ae T] with t ht
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  by_cases h : t ≤ T
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _)
  · simp [ht, truncate, h]

/-- Multiplication by exp(t) is bounded on each finite interval. -/
private def expBlock (u : L2e ℝ) : L2e ℝ where
  cut T := (exp_mem u T).toLp _
  compatible := by
    intro S T h
    apply Lp.ext
    have hu := cutL2_ae S (u.cut T)
    rw [u.compatible h] at hu
    filter_upwards [cutL2_ae S ((exp_mem u T).toLp _), (exp_mem u T).coeFn_toLp,
      (exp_mem u S).coeFn_toLp, hu] with t h₁ h₂ h₃ ht
    by_cases hs : t ≤ S <;> simp [h₁, h₂, h₃, ht, truncate, hs]

private theorem expBlock_ae (u : L2e ℝ) (T : ℝ≥0) :
    ⇑((expBlock u).cut T) =ᵐ[volume.restrict (Ici 0)] fun t => Real.exp t * u.cut T t :=
  (exp_mem u T).coeFn_toLp

private theorem expBlock_strict : IsL2eInputStrictlyPassive expBlock 1 := by
  refine ⟨?_, zero_lt_one, ?_⟩
  · intro T u
    unfold horizonOp
    apply Lp.ext
    apply (expBlock_ae u T).trans
    symm
    simpa only [L2e.cut_ofL2, u.compatible le_rfl] using expBlock_ae (L2e.ofL2 (u.cut T)) T
  · intro T u
    rw [one_mul, truncL2Norm, ← real_inner_self_eq_norm_sq, truncL2Inner,
      L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (u.cut T) (u.cut T))
      (L2.integrable_inner (𝕜 := ℝ) ((expBlock u).cut T) (u.cut T))
    filter_upwards [expBlock_ae u T, ae_restrict_mem measurableSet_Ici] with t ht h0
    rw [ht, ← smul_eq_mul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr h0)

private theorem exp_neg_mem :
    MemLp (fun t : ℝ => Real.exp (-t)) 2 (volume.restrict (Ici (0 : ℝ))) := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_exp.comp
    continuous_neg).aestronglyMeasurable).mpr
  have hi := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
  rw [IntegrableOn, restrict_Ioi_eq_restrict_Ici] at hi
  refine hi.congr (Eventually.of_forall fun t => ?_)
  change Real.exp (-2 * t) = Real.exp (-t) ^ 2
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem expBlock_not_L2 :
    ¬ ∃ y : HalfLineL2 ℝ, L2e.ofL2 y =
      L2e.ofL2 (0 : HalfLineL2 ℝ) - expBlock (L2e.ofL2 (exp_neg_mem.toLp _)) := by
  rintro ⟨y, hy⟩
  let x := exp_neg_mem.toLp _
  have h (T : ℝ≥0) : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), t ≤ (T : ℝ) → y t = -1 := by
    have hyT := congrArg (fun u => L2e.cut u T) hy
    change cutL2 T y = cutL2 T 0 - (expBlock (L2e.ofL2 x)).cut T at hyT
    rw [map_zero, zero_sub] at hyT
    have he := cutL2_ae T y
    rw [hyT] at he
    filter_upwards [he, Lp.coeFn_neg ((expBlock (L2e.ofL2 x)).cut T),
      expBlock_ae (L2e.ofL2 x) T, cutL2_ae T x, exp_neg_mem.coeFn_toLp]
      with t h₁ h₂ h₃ h₄ h₅ ht
    change x t = Real.exp (-t) at h₅
    rw [L2e.cut_ofL2] at h₃
    simpa only [truncate, ite_eq_left ht, h₂, Pi.neg_apply, h₃, h₄, h₅,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero] using h₁.symm
  have hy' : ⇑y =ᵐ[volume.restrict (Ici 0)] fun _ => (-1 : ℝ) := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ => h n)] with t ht
    exact ht ⌈t⌉₊ (by simpa only [NNReal.coe_natCast] using Nat.le_ceil t)
  have hm := (Lp.memLp y).ae_eq hy'
  simp [memLp_const_iff (p := 2) (by norm_num) (by norm_num), Real.volume_Ici] at hm


/-- Finite gain on the passive first block alone does not suffice. For H₁ = 0,
H₂u(t) = exp(t)u(t) and inputs (0, exp(-t)), the unique first error equals -1
almost everywhere. Both blocks are causal and preserve zero. -/
theorem inputStrict_passivity_counterexample :
    ∃ H₁ H₂ : L2e ℝ → L2e ℝ, IsL2ePassive H₁ ∧ HasL2eGain H₁ 0 ∧
      IsL2eInputStrictlyPassive H₂ 1 ∧ H₁ 0 = 0 ∧ H₂ 0 = 0 ∧
      ∃ x : HalfLineL2 ℝ, ∃ e : L2e ℝ × L2e ℝ,
        IsL2eFeedback H₁ H₂ (L2e.ofL2 0) (L2e.ofL2 x) e ∧
        (∀ y, IsL2eFeedback H₁ H₂ (L2e.ofL2 0) (L2e.ofL2 x) y → y = e) ∧
        (¬ ∃ a : HalfLineL2 ℝ, L2e.ofL2 a = e.1) ∧
        ∀ B : ℝ, ∃ T, B < truncL2Norm T e.1 := by
  let x := exp_neg_mem.toLp _
  let u := L2e.ofL2 x
  have hzero : expBlock 0 = 0 := by
    apply L2e.ext
    funext T
    apply Lp.ext
    filter_upwards [expBlock_ae 0 T, Lp.coeFn_zero
      (μ := volume.restrict (Ici (0 : ℝ))) (E := ℝ) (p := 2)] with t ht hz
    simp only [ht, L2e.cut_zero, hz, Pi.zero_apply, mul_zero]
  have hu : u + 0 = u := L2e.ext (funext fun T => add_zero (u.cut T))
  refine ⟨fun _ => 0, expBlock, ⟨fun _ _ => rfl, ?_⟩, ⟨le_rfl, ?_⟩, expBlock_strict,
    rfl, hzero, x, (L2e.ofL2 0 - expBlock u, u), ⟨rfl, hu.symm⟩, ?_,
    expBlock_not_L2, ?_⟩
  · intro T v
    simp [truncL2Inner]
  · intro T v
    simp [truncL2Norm]
  · intro y hy
    have hy₂ : y.2 = u := hy.2.trans hu
    exact Prod.ext (hy.1.trans (congrArg (fun z => L2e.ofL2 0 - expBlock z) hy₂)) hy₂
  · intro B
    by_contra! h
    obtain ⟨a, ha, _⟩ := L2e.exists_of_bounded _ h
    exact expBlock_not_L2 ⟨a, ha⟩

end Counterexample

end

end ControlPaperLib.Composition
