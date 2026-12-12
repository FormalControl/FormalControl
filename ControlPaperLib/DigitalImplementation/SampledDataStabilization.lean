import Mathlib
import ControlPaperLib.DigitalImplementation.PredictorL2Feedback

/-!
# Sampled-data stabilization by discrete-time approximation

D. Nešić, A. R. Teel and P. V. Kokotović, *Sufficient conditions for stabilization
of sampled-data nonlinear systems via discrete-time approximations*, Systems &
Control Letters 38 (1999), 259–270.

An interval carries its own one-sided endpoint derivatives. Adjacent intervals
share the state and may have different velocities. The nonlinear result uses
uniformly bounded controls on bounded sets to apply open-loop consistency.
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open ControlPaperLib.Foundations Set Filter Metric
open scoped Topology NNReal

noncomputable section

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact solution with input frozen at `u` from time `a` through `a + T`. -/
def IsHeldSolution (f : E → U → E) (u : U) (a T : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Icc a (a + T), HasDerivWithinAt x (f (x t) u) (Icc a (a + T)) t

/-- A full forward trajectory with a fixed period and no delay. -/
def IsSampledFeedbackSolution (s : SamplingSpec) (f : E → U → E)
    (κ : E → U) (x : ℝ → E) : Prop :=
  ∀ k : ℕ, IsHeldSolution f (κ (x (k * s.period))) (k * s.period) s.period x

/-- The frozen input agrees with the sampled feedback throughout the half-open hold. -/
theorem IsSampledFeedbackSolution.zoh {s : SamplingSpec} {f : E → U → E}
    {κ : E → U} {x : ℝ → E} (hx : IsSampledFeedbackSolution s f κ x)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ico (k * s.period) (k * s.period + s.period)) :
    HasDerivWithinAt x (f (x t) (zohSampledFeedback s x κ t)) (Ici t) t := by
  have h : sampleTime s t = k * s.period := by
    simpa using sampleTime_const_on_Ico s (k : ℤ) (t := t) (by simpa using ht.1)
      (by simpa [add_mul] using ht.2)
  rw [zohSampledFeedback, h]
  exact (hx k t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

/-- Forward Euler for one hold. -/
def eulerHold (f : E → U → E) (T : ℝ) (x : E) (u : U) : E := x + T • f x u

section Consistency

variable {f : E → U → E}

private theorem held_estimates {a T R M L : ℝ} {u : U} {x : ℝ → E}
    (hT : 0 < T) (hM : 0 < M) (hL : 0 ≤ L) (hsmall : M * T ≤ 1)
    (hb : ∀ z : E, ‖z‖ ≤ R + 1 → ‖f z u‖ < M)
    (hl : ∀ z w : E, ‖z‖ ≤ R + 1 → ‖w‖ ≤ R + 1 → ‖f z u - f w u‖ ≤ L * ‖z - w‖)
    (hx : IsHeldSolution f u a T x) (hr : ‖x a‖ ≤ R) :
    (∀ t ∈ Icc a (a + T), ‖x t - x a‖ ≤ M * T) ∧
    ‖x (a + T) - eulerHold f T (x a) u‖ ≤ T * (L * M * T) := by
  have htime (t : ℝ) (ht : t ∈ Icc a (a + T)) : M * (t - a) ≤ M * T :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM.le
  have drift (t : ℝ) (ht : t ∈ Icc a (a + T)) : ‖x t - x a‖ ≤ M * T := by
    apply le_trans _ (htime t ht)
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (f := fun r => x r - x a) (f' := fun r => f (x r) u)
      (B := fun r => M * (r - a)) (B' := fun _ => M)
      (fun r h => ((hx r h).sub_const _).continuousWithinAt)
      (fun r h => ((hx r (Ico_subset_Icc_self h)).sub_const _).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem h)) (by simp)
      (fun r => by simpa using ((hasDerivAt_id' r).sub_const a).const_mul M) ?_ ht
    intro r h he
    exact hb _ (by linarith [norm_sub_norm_le (x r) (x a), htime r (Ico_subset_Icc_self h)])
  refine ⟨drift, ?_⟩
  let y (t : ℝ) := x t - (t - a) • f (x a) u
  have hd (t : ℝ) (ht : t ∈ Icc a (a + T)) :
      HasDerivWithinAt y (f (x t) u - f (x a) u) (Icc a (a + T)) t := by
    have hv : HasDerivAt (fun r => (r - a) • f (x a) u) (f (x a) u) t := by
      simpa using ((hasDerivAt_id' t).sub_const a).smul_const (f (x a) u)
    exact (hx t ht).sub hv.hasDerivWithinAt
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := L * (M * T))
    (fun t ht => by
      have h := drift t (Ico_subset_Icc_self ht)
      exact (hl _ _ (by linarith [norm_sub_norm_le (x t) (x a)]) (by linarith)).trans
        (mul_le_mul_of_nonneg_left h hL)) (a + T) (right_mem_Icc.mpr (by linarith))
  simp only [y, add_sub_cancel_left, sub_self, zero_smul, sub_zero] at he
  rw [eulerHold, add_comm (x a), ← sub_sub]
  exact he.trans_eq (by ring)

variable [NormedAddCommGroup U] [ProperSpace E]

/-- Uniform existence, intersample drift and Euler consistency on a compact
state-input set. The constants are obtained on a larger state ball, so there
is no hypothesis that solutions remain in the given set. -/
theorem euler_one_step_consistency (hf : LocallyLipschitz (Function.uncurry f))
    {S : Set (E × U)} (hS : IsCompact S) :
    ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧ Tendsto (fun T => C * T) (𝓝[>] 0) (𝓝 0) ∧
      ∀ (a T : ℝ), 0 < T → M * T ≤ 1 → ∀ (z : E) (u : U), (z, u) ∈ S →
        ‖f z u‖ ≤ M ∧ (∃ x, x a = z ∧ IsHeldSolution f u a T x) ∧
        ∀ x, x a = z → IsHeldSolution f u a T x →
          (∀ t ∈ Icc a (a + T), ‖x t - z‖ ≤ M * T) ∧
          ‖x (a + T) - eulerHold f T z u‖ ≤ T * (C * T) := by
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn continuous_fst.continuousOn
  let r := R.toNNReal
  let D := closedBall (0 : E) ((r + 1 : ℝ≥0) : ℝ)
  have hD : IsCompact (D ×ˢ (Prod.snd '' S)) :=
    (isCompact_closedBall _ _).prod (hS.image continuous_snd)
  obtain ⟨L, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hD
    hf.locallyLipschitzOn
  obtain ⟨b, hb⟩ := hD.exists_bound_of_continuousOn hf.continuous.continuousOn
  let M := b.toNNReal + 1
  have hM : 0 < (M : ℝ) := by positivity
  refine ⟨M, L * (M : ℝ), hM, by positivity, ?_, ?_⟩
  · simpa only [id_eq, mul_zero] using
      (tendsto_const_nhds (x := (L : ℝ) * M)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  intro a T hT ht z u hzu
  have hz : ‖z‖ ≤ (r : ℝ) := (hR (z, u) hzu).trans (Real.le_coe_toNNReal R)
  have hu : u ∈ Prod.snd '' S := ⟨(z, u), hzu, rfl⟩
  have bound (w : E) (hw : w ∈ D) : ‖f w u‖ < (M : ℝ) :=
    (hb (w, u) ⟨hw, hu⟩).trans_lt ((Real.le_coe_toNNReal b).trans_lt
      (by simp [M]))
  have lip : LipschitzOnWith L (fun w => f w u) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa [Function.uncurry, Prod.dist_eq] using
      hl.dist_le_mul (x := (v, u)) (y := (w, u)) ⟨hv, hu⟩ ⟨hw, hu⟩
  have mem (w : E) (h : ‖w‖ ≤ (r : ℝ) + 1) : w ∈ D := by
    simpa [D, mem_closedBall] using h
  refine ⟨(bound _ (mem z (by linarith))).le, ?_, ?_⟩
  · let t₀ : Icc a (a + T) := ⟨a, left_mem_Icc.mpr (by linarith)⟩
    have hp : IsPicardLindelof (fun _ w => f w u) t₀ 0 (r + 1) r M L := by
      apply IsPicardLindelof.of_time_independent (fun w hw => (bound w hw).le) lip
      change (M : ℝ) * max (a + T - a) (a - a) ≤ _
      simpa [max_eq_left hT.le] using ht
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := z)
      (by simpa [mem_closedBall] using hz)
  · intro x hx hsol
    subst z
    exact held_estimates hT hM L.coe_nonneg ht (fun w hw => bound w (mem w hw))
      (fun v w hv hw => lip.norm_sub_le (mem v hv) (mem w hw)) hsol hz

end Consistency

section Assembly

private theorem cover_hold (s : SamplingSpec) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, t ∈ Icc (k * s.period) (k * s.period + s.period) := by
  have hk : 0 ≤ sampleIndex s t := Int.floor_nonneg.mpr (div_nonneg ht s.period_pos.le)
  have he : ((sampleIndex s t).toNat : ℝ) * s.period = sampleTime s t := by
    rw [sampleTime, ← Int.cast_natCast, Int.toNat_of_nonneg hk]
  exact ⟨(sampleIndex s t).toNat, by rw [he]; exact
    ⟨sampleTime_le s t, (lt_sampleTime_add_period s t).le⟩⟩

private theorem assemble_holds {s : SamplingSpec} {f : E → U → E} {κ : E → U}
    {y : ℕ → ℝ → E}
    (hy : ∀ k : ℕ, IsHeldSolution f (κ (y k (k * s.period))) (k * s.period) s.period (y k))
    (join : ∀ k : ℕ, y k (k * s.period + s.period) = y (k+1) ((↑k + 1) * s.period)) :
    ∃ x, IsSampledFeedbackSolution s f κ x ∧ ∀ k : ℕ, x (k * s.period) = y k (k * s.period) := by
  let x (t : ℝ) := y (sampleIndex s t).toNat t
  have half (k : ℕ) (t : ℝ) (ht : t ∈ Ico (k * s.period) (k * s.period + s.period)) :
      x t = y k t := by
    have h := sampleIndex_const_on_Ico s (k : ℤ) (t := t)
      (by simpa using ht.1) (by simpa [add_mul] using ht.2)
    simp [x, h]
  have sample (k : ℕ) : x (k * s.period) = y k (k * s.period) :=
    half k _ (left_mem_Ico.mpr (lt_add_of_pos_right _ s.period_pos))
  have agree (k : ℕ) : EqOn x (y k) (Icc (k * s.period) (k * s.period + s.period)) := by
    intro t ht
    rcases ht.2.eq_or_lt with he | hlt
    · rw [he, join k]
      simpa [add_mul] using sample (k + 1)
    · exact half k t ⟨ht.1, hlt⟩
  refine ⟨x, ?_, sample⟩
  intro k t ht
  rw [sample, agree k ht]
  exact (hy k t ht).congr_of_mem (fun _ h => agree k h) ht

private theorem exists_sampled_solution {s : SamplingSpec} {f : E → U → E} {κ : E → U}
    {P : E → Prop} {z : E} (hz : P z)
    (step : ∀ (a : ℝ) (w : E), P w → ∃ y, y a = w ∧ IsHeldSolution f (κ w) a s.period y ∧
      P (y (a + s.period))) :
    ∃ x, x 0 = z ∧ IsSampledFeedbackSolution s f κ x := by
  choose seg hseg using fun (a : ℝ) (w : Subtype P) => step a w.val w.property
  let v : ℕ → Subtype P := Nat.rec ⟨z, hz⟩ (fun k w =>
    ⟨seg (k * s.period) w (k * s.period + s.period), (hseg (k * s.period) w).2.2⟩)
  let y (k : ℕ) := seg (k * s.period) (v k)
  have start (k : ℕ) : y k (k * s.period) = (v k).val := (hseg _ _).1
  have sol (k : ℕ) : IsHeldSolution f (κ (y k (k * s.period))) (k * s.period) s.period (y k) := by
    rw [start]
    exact (hseg _ _).2.1
  have join (k : ℕ) : y k (k * s.period + s.period) = y (k+1) ((↑k + 1) * s.period) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (start (k+1)).symm
  obtain ⟨x, hx, h⟩ := assemble_holds sol join
  exact ⟨x, by simpa [v] using (h 0).trans (start 0), hx⟩

end Assembly

/-- Lyapunov certificates for the Euler family. Comparison functions do not
depend on the period. On each ball the decrease is uniform outside any
prescribed positive energy sublevel. No decrease is asked for inside it. -/
def HasEulerLyapunov (f : E → U → E) (κ : ℝ → E → U) : Prop :=
  ∃ (V : ℝ → E → ℝ) (α β : ℝ → ℝ), IsClassKInf α ∧ IsClassKInf β ∧
    ∀ R > 0, ∀ e > 0, ∃ L c δ : ℝ, 0 < L ∧ 0 < c ∧ 0 < δ ∧
      ∀ T ∈ Ioo 0 δ, ∀ x : E, ‖x‖ ≤ R →
        (α ‖x‖ ≤ V T x ∧ V T x ≤ β ‖x‖) ∧
        (∀ y : E, ‖y‖ ≤ R → |V T y - V T x| ≤ L * ‖y - x‖) ∧
        (e ≤ V T x → V T (eulerHold f T x (κ T x)) ≤ V T x - c * T)

/-- A common physical settling time and a common bound, for all sufficiently
short periods. Existence is included, and the estimates cover every solution. -/
def SampledSPAS (f : E → U → E) (κ : ℝ → E → U) : Prop :=
  ∀ r > 0, ∀ ν > 0, ∃ δ R τ : ℝ, 0 < δ ∧ 0 < R ∧ 0 < τ ∧
    ∀ s : SamplingSpec, s.period < δ → ∀ z : E, ‖z‖ ≤ r →
      (∃ x, x 0 = z ∧ IsSampledFeedbackSolution s f (κ s.period) x) ∧
      ∀ x, x 0 = z → IsSampledFeedbackSolution s f (κ s.period) x →
        (∀ k : ℕ, ‖x (k * s.period)‖ ≤ R ∧ (τ ≤ k * s.period → ‖x (k * s.period)‖ ≤ ν)) ∧
        ∀ t ≥ 0, ‖x t‖ ≤ R ∧ (τ ≤ t → ‖x t‖ ≤ ν)


section Transfer

/-- Semiglobal practical stabilization under the same sampled feedback.
The input bound may depend on the state radius. The proof first chooses
a trapping sublevel, then restricts the period on a larger ball. -/
theorem sampled_spas_of_euler [ProperSpace E] [NormedAddCommGroup U] [ProperSpace U]
    {f : E → U → E} {κ : ℝ → E → U} (hf : LocallyLipschitz (Function.uncurry f))
    (hk : ∀ R > 0, ∃ b δ : ℝ, 0 < δ ∧ ∀ T ∈ Ioo 0 δ, ∀ x : E, ‖x‖ ≤ R → ‖κ T x‖ ≤ b)
    (hV : HasEulerLyapunov f κ) : SampledSPAS f κ := by
  obtain ⟨V, α, β, ha, hb, cert⟩ := hV
  intro r hr ν hν
  let e := α (ν / 2) / 2
  have he : 0 < e := half_pos (ha.pos (half_pos hν))
  let D := β r + 2 * e
  have hb0 := hb.pos hr
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨R, hrR, hR⟩ := ((eventually_gt_atTop r).and
    (ha.tendsto_atTop.eventually (eventually_gt_atTop D))).exists
  have hR0 : 0 < R := hr.trans hrR
  obtain ⟨b, δu, hδu, hu⟩ := hk R hR0
  obtain ⟨L, c, δv, hL, hc, hδv, hv⟩ := cert (R + 1) (by linarith) e he
  obtain ⟨M, C, hM, hC, _, consistency⟩ := euler_one_step_consistency hf
    ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : U) b))
  let δ := min (min δu δv) (min (min 1 ((min 1 (ν / 2)) / M))
    (min (e / (L * M)) ((c / 2) / (L * (C + 1)))))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, R + 1, D / (c / 2) + 1, hδ, by positivity, by positivity, ?_⟩
  intro s hs z hz
  let T := s.period
  have hT : 0 < T := s.period_pos
  simp only [δ, lt_min_iff] at hs
  obtain ⟨⟨htu, htv⟩, ⟨ht1, htm⟩, hte, htc⟩ := hs
  have hmt : M * T ≤ min 1 (ν / 2) := ((lt_div_iff₀' hM).mp htm).le
  have hm1 := hmt.trans (min_le_left _ _)
  have hmν := hmt.trans (min_le_right _ _)
  have hle : L * (M * T) ≤ e := by
    rw [← mul_assoc]
    exact ((lt_div_iff₀' (mul_pos hL hM)).mp hte).le
  have herr : L * (T * (C * T)) ≤ c / 2 * T := by
    have h := (lt_div_iff₀' (show 0 < L * (C + 1) by positivity)).mp htc
    calc
      _ = L * C * T * T := by ring
      _ ≤ L * (C + 1) * T * T := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h.le hT.le
  have certT := hv T ⟨hT, htv⟩
  have info (a : ℝ) (w : E) (hw : ‖w‖ ≤ R) :=
    consistency a T hT hm1 w (κ T w)
      ⟨by simpa [mem_closedBall] using hw,
       by simpa [mem_closedBall] using hu T ⟨hT, htu⟩ w hw⟩
  let P (w : E) := ‖w‖ ≤ R ∧ V T w ≤ D
  have init : P z := by
    refine ⟨hz.trans hrR.le, (certT z (by linarith)).1.2.trans ?_⟩
    exact (hb.strictMonoOn.monotoneOn (norm_nonneg z) hr.le hz).trans
      (le_add_of_nonneg_right (by positivity))
  have descent (a : ℝ) (x : ℝ → E) (h : P (x a))
      (hx : IsHeldSolution f (κ T (x a)) a T x) :
      P (x (a + T)) ∧ V T (x (a + T)) ≤ max (2 * e) (V T (x a) - c / 2 * T) := by
    obtain ⟨hxa, hVa⟩ := h
    obtain ⟨hvel, _, hest⟩ := info a (x a) hxa
    obtain ⟨hd, heul⟩ := hest x rfl hx
    have hmove := hd (a + T) (right_mem_Icc.mpr (by linarith))
    have hend : ‖x (a + T)‖ ≤ R + 1 := by
      linarith [norm_sub_norm_le (x (a + T)) (x a)]
    have step : V T (x (a + T)) ≤ max (2 * e) (V T (x a) - c / 2 * T) := by
      obtain ⟨_, lip, diss⟩ := certT (x a) (by linarith)
      rcases le_total e (V T (x a)) with hact | hsmall
      · apply le_max_of_le_right
        have hnorm : ‖eulerHold f T (x a) (κ T (x a))‖ ≤ R + 1 := by
          apply (norm_add_le _ _).trans
          rw [norm_smul, Real.norm_of_nonneg hT.le, mul_comm]
          exact add_le_add hxa ((mul_le_mul_of_nonneg_right hvel hT.le).trans hm1)
        have hdiff := ((le_abs_self _).trans
          ((certT _ hnorm).2.1 _ hend)).trans
            ((mul_le_mul_of_nonneg_left heul hL.le).trans herr)
        linarith only [diss hact, hdiff]
      · apply le_max_of_le_left
        have hdiff := ((le_abs_self _).trans (lip _ hend)).trans
          ((mul_le_mul_of_nonneg_left hmove hL.le).trans hle)
        linarith only [hdiff, hsmall]
    have hnext : V T (x (a + T)) ≤ D := step.trans
      (max_le (by unfold D; linarith) ((sub_le_self _ (by positivity)).trans hVa))
    refine ⟨⟨?_, hnext⟩, step⟩
    by_contra! hgt
    exact (not_le_of_gt hR) ((ha.strictMonoOn.monotoneOn hR0.le (norm_nonneg _) hgt.le).trans
      ((certT _ hend).1.1.trans hnext))
  constructor
  · apply exists_sampled_solution (P := P) init
    intro a w hw
    obtain ⟨x, hx, sol⟩ := (info a w hw.1).2.1
    subst w
    exact ⟨x, rfl, sol, (descent a x hw sol).1⟩
  intro x hx sol
  have samples (k : ℕ) : P (x (k * T)) ∧
      V T (x (k * T)) ≤ max (2 * e) (D - c / 2 * (k * T)) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, hx, mul_zero, sub_zero]
      exact ⟨init, le_max_of_le_right init.2⟩
    | succ k ih =>
      obtain ⟨hp, hstep⟩ := descent _ x ih.1 (sol k)
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨hp, hstep.trans (max_le (le_max_left _ _) ?_)⟩
      rcases le_max_iff.mp ih.2 with h | h
      · exact le_max_of_le_left ((sub_le_self _ (by positivity)).trans h)
      · exact le_max_of_le_right (by linarith only [h])
  have all (t : ℝ) (ht : 0 ≤ t) :
      ‖x t‖ ≤ R + 1 ∧ (D / (c / 2) + 1 ≤ t → ‖x t‖ ≤ ν) := by
    obtain ⟨k, htk⟩ := cover_hold s ht
    change t ∈ Icc (k * T) (k * T + T) at htk
    obtain ⟨⟨hstate, _⟩, henergy⟩ := samples k
    have hd := ((info (k * T) _ hstate).2.2 x rfl (sol k)).1 t htk
    have hbnd := (norm_sub_norm_le (x t) (x (k * T))).trans hd
    refine ⟨by linarith, fun htτ => ?_⟩
    have htime : D ≤ c / 2 * (k * T) := (div_le_iff₀' (half_pos hc)).mp
      (by change T < 1 at ht1; linarith [htk.2])
    have low : α ‖x (k * T)‖ ≤ α (ν / 2) := by
      apply (certT _ (show ‖x (k * T)‖ ≤ R + 1 by linarith)).1.1.trans
      apply henergy.trans
      exact max_le (by unfold e; linarith) (by linarith [ha.pos (half_pos hν)])
    have hhalf : ‖x (k * T)‖ ≤ ν / 2 := by
      by_contra! hgt
      exact low.not_gt (ha.strictMonoOn (half_pos hν).le (norm_nonneg _) hgt)
    linarith
  exact ⟨fun k => all _ (mul_nonneg (Nat.cast_nonneg k) hT.le), all⟩

end Transfer

section Counterexample

/-- The Euler map can vanish identically while the exact samples grow.
For frozen controls the scalar flow multiplies the previous sample by
`(3 - exp 2) / 2`. Thus uniform local Lipschitz bounds on the Lyapunov
functions alone do not suffice to transfer stability. -/
theorem euler_spas_counterexample :
    let f := fun (x : ℝ) (u : ℝ × ℝ) => u.1 * x + u.2
    let κ := fun (T x : ℝ) => (2 / T, -3 * x / T)
    LocallyLipschitz (Function.uncurry f) ∧
      (∀ T > 0, ∀ x : ℝ, eulerHold f T x (κ T x) = 0) ∧
      HasEulerLyapunov f κ ∧ ¬ SampledSPAS f κ := by
  intro f κ
  have zero (T : ℝ) (hT : 0 < T) (x : ℝ) : eulerHold f T x (κ T x) = 0 := by
    simp only [eulerHold, f, κ, smul_eq_mul]
    field_simp
    ring
  refine ⟨(show ContDiff ℝ 1 (Function.uncurry f) from by
    unfold Function.uncurry f; fun_prop).locallyLipschitz, zero, ?_, ?_⟩
  · refine ⟨fun _ x => ‖x‖, fun r => 1 * r, fun r => 1 * r,
      isClassKInf_linear one_pos, isClassKInf_linear one_pos, ?_⟩
    intro R _ e he
    refine ⟨1, e, 1, one_pos, he, one_pos, ?_⟩
    intro T hT x _
    refine ⟨by simp, fun y _ => by simpa using abs_norm_sub_norm_le y x, ?_⟩
    intro hx
    simp only [zero T hT.1, norm_zero]
    exact sub_nonneg.mpr ((mul_le_of_le_one_right he.le hT.2.le).trans hx)
  · intro spas
    obtain ⟨δ, R, τ, hδ, _, _, bound⟩ := spas 1 one_pos (1 / 2) (by norm_num)
    let s : SamplingSpec := ⟨δ / 2, half_pos hδ⟩
    let T := s.period
    have hT : 0 < T := s.period_pos
    let q := (3 - Real.exp 2) / 2
    let y (k : ℕ) (t : ℝ) :=
      (3 - Real.exp ((2 / T) * (t - k * T))) * q ^ k / 2
    have start (k : ℕ) : y k (k * T) = q ^ k := by simp [y]; ring
    have sol (k : ℕ) : IsHeldSolution f (κ T (y k (k * T))) (k * T) T (y k) := by
      rw [start]
      intro t _
      have dh := (((((hasDerivAt_id' t).sub_const (k * T)).const_mul (2 / T)).exp.const_sub
        3).mul_const (q ^ k)).div_const 2
      apply HasDerivAt.hasDerivWithinAt
      convert dh using 1
      simp only [y, f, κ]
      ring
    have join (k : ℕ) : y k (k * T + T) = y (k+1) ((↑k + 1) * T) := by
      rw [← Nat.cast_succ, start, pow_succ]
      simp only [y, add_sub_cancel_left, div_mul_cancel₀ _ hT.ne']
      unfold q
      ring
    obtain ⟨x, hx, heq⟩ := assemble_holds (s := s) (κ := κ T) sol join
    have samples (k : ℕ) : x (k * T) = q ^ k := (heq k).trans (start k)
    have h0 : x 0 = 1 := by simpa using samples 0
    have hlarge : 1 ≤ |q| := by
      have h2 : 5 ≤ Real.exp 2 := by
        linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact le_trans (by unfold q; linarith) (neg_le_abs q)
    obtain ⟨k, hk⟩ := exists_nat_gt (τ / T)
    have late := ((bound s (half_lt_self hδ) 1 (by simp)).2 x h0 hx).1 k
    have hsmall := late.2 ((div_lt_iff₀ hT).mp hk).le
    change ‖x (k * T)‖ ≤ 1 / 2 at hsmall
    rw [samples, Real.norm_eq_abs, abs_pow] at hsmall
    linarith [one_le_pow₀ hlarge (n := k)]

end Counterexample

section Linear

open Matrix
open scoped Matrix.Norms.Operator

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)

private def heldLinearFlow (t : ℝ) (z : Fin n → ℝ) :=
  zohMatrixA A t *ᵥ z + zohMatrixB A B t *ᵥ (K *ᵥ z)

private theorem heldLinearFlow_zero (z : Fin n → ℝ) : heldLinearFlow A B K 0 z = z := by
  simp [heldLinearFlow, zohMatrixB]

private theorem input_transition_deriv (t : ℝ) :
    HasDerivAt (zohMatrixB A B) (zohMatrixA A t * B) t := by
  have ha : Continuous (zohMatrixA A) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_zohMatrixA_left A r).continuousAt
  have h : Continuous (fun r => zohMatrixA A r * B) := ha.matrix_mul continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    ⟨Icc (t-1) (t+1), Icc_mem_nhds (by linarith) (by linarith),
      h.integrableOn_Icc.aestronglyMeasurable⟩ h.continuousAt

private theorem heldLinearFlow_deriv (t : ℝ) (z : Fin n → ℝ) :
    HasDerivAt (fun r => heldLinearFlow A B K r z)
      (A *ᵥ heldLinearFlow A B K t z + B *ᵥ (K *ᵥ z)) t := by
  let L := ((Matrix.mulVecBilin (m := Fin n) ℝ ℝ).flip z).toContinuousLinearMap
  let R := ((Matrix.mulVecBilin (m := Fin n) ℝ ℝ).flip (K *ᵥ z)).toContinuousLinearMap
  have hl : HasDerivAt (fun r => zohMatrixA A r *ᵥ z) ((A * zohMatrixA A t) *ᵥ z) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_zohMatrixA_left A t)
  have hr : HasDerivAt (fun r => zohMatrixB A B r *ᵥ (K *ᵥ z))
      ((zohMatrixA A t * B) *ᵥ (K *ᵥ z)) t :=
    R.hasFDerivAt.comp_hasDerivAt t (input_transition_deriv A B t)
  unfold heldLinearFlow
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec _ A (zohMatrixB A B t), mul_zohMatrixB,
    Matrix.sub_mul, Matrix.one_mul, sub_mulVec, add_assoc, sub_add_cancel]
  exact hl.fun_add hr

private def energy (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) := v ⬝ᵥ (P *ᵥ v)

private theorem energy_bounds {P : Matrix (Fin n) (Fin n) ℝ} (hp : P.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z, a * ‖z‖ ^ 2 ≤ energy P z ∧ energy P z ≤ b * ‖z‖ ^ 2 := by
  have h : Continuous (energy P) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hs := isCompact_sphere (0 : Fin n → ℝ) 1
  obtain ⟨a, ha, hl⟩ := hs.exists_forall_le' h.continuousOn (a := 0) (by
    intro z hz
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    simpa only [energy, star_trivial] using hp.dotProduct_mulVec_pos hn)
  obtain ⟨b, hb⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  refine ⟨a, |b| + 1, ha, by positivity, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz, energy]
  have hn := (norm_pos_iff.mpr hz).ne'
  have hu : ‖z‖⁻¹ • z ∈ sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  have eq : energy P (‖z‖⁻¹ • z) * ‖z‖ ^ 2 = energy P z := by
    simp only [energy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  have upper : energy P (‖z‖⁻¹ • z) ≤ |b| + 1 := by
    have h' := hb _ hu
    rw [Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans ((le_abs_self b).trans (by linarith)))
  exact ⟨(mul_le_mul_of_nonneg_right (hl _ hu) (sq_nonneg _)).trans_eq eq,
    eq.ge.trans (mul_le_mul_of_nonneg_right upper (sq_nonneg _))⟩

private def heldEnergyRate (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (z : Fin n → ℝ) :=
  let y := heldLinearFlow A B K t z
  let v := A *ᵥ y + B *ᵥ (K *ᵥ z)
  v ⬝ᵥ (P *ᵥ y) + y ⬝ᵥ (P *ᵥ v)

private theorem heldEnergyRate_deriv (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (z : Fin n → ℝ) :
    HasDerivAt (fun r => energy P (heldLinearFlow A B K r z))
      (heldEnergyRate A B K P t z) t := by
  have hx := heldLinearFlow_deriv A B K t z
  have hp : HasDerivAt (fun r => P *ᵥ heldLinearFlow A B K r z)
      (P *ᵥ (A *ᵥ heldLinearFlow A B K t z + B *ᵥ (K *ᵥ z))) t :=
    P.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx
  unfold energy heldEnergyRate dotProduct
  dsimp only
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hp i)

private theorem heldEnergyRate_zero {P : Matrix (Fin n) (Fin n) ℝ}
    (h : SatisfiesContinuousLyapunov (A + B * K) P 1) (z : Fin n → ℝ) :
    heldEnergyRate A B K P 0 z = -(z ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ z)) := by
  unfold heldEnergyRate
  rw [heldLinearFlow_zero]
  dsimp only
  rw [mulVec_mulVec z B K, ← add_mulVec, ← h.2, neg_mulVec, dotProduct_neg, neg_neg,
    add_mulVec ((A + B * K)ᵀ * P), dotProduct_add,
    ← mulVec_mulVec z _ P, ← mulVec_mulVec z P (A + B * K),
    dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ z)]

-- Strict dissipation at zero hold time persists on a common interval
-- for the entire unit sphere. Homogeneity then removes the normalization.
private theorem short_hold_dissipation {P : Matrix (Fin n) (Fin n) ℝ}
    (h : SatisfiesContinuousLyapunov (A + B * K) P 1) :
    ∃ δ μ : ℝ, 0 < δ ∧ 0 < μ ∧ ∀ t ∈ Ico 0 δ, ∀ z,
      heldEnergyRate A B K P t z ≤ -μ * energy P (heldLinearFlow A B K t z) := by
  let F (p : (ℝ × ℝ) × (Fin n → ℝ)) :=
    heldEnergyRate A B K P p.1.1 p.2 + p.1.2 * energy P (heldLinearFlow A B K p.1.1 p.2)
  have ha : Continuous (zohMatrixA A) :=
    continuous_iff_continuousAt.mpr fun r => (hasDerivAt_zohMatrixA_left A r).continuousAt
  have hb : Continuous (zohMatrixB A B) :=
    continuous_iff_continuousAt.mpr fun r => (input_transition_deriv A B r).continuousAt
  have hy : Continuous (fun p : (ℝ × ℝ) × (Fin n → ℝ) => heldLinearFlow A B K p.1.1 p.2) :=
    ((ha.comp continuous_fst.fst).matrix_mulVec continuous_snd).add
      ((hb.comp continuous_fst.fst).matrix_mulVec (continuous_const.matrix_mulVec continuous_snd))
  have hv : Continuous (fun p : (ℝ × ℝ) × (Fin n → ℝ) =>
      A *ᵥ heldLinearFlow A B K p.1.1 p.2 + B *ᵥ (K *ᵥ p.2)) :=
    (continuous_const.matrix_mulVec hy).add
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_snd))
  have hF : Continuous F :=
    ((hv.dotProduct (continuous_const.matrix_mulVec hy)).add
      (hy.dotProduct (continuous_const.matrix_mulVec hv))).add
      (continuous_fst.snd.mul (hy.dotProduct (continuous_const.matrix_mulVec hy)))
  let S := sphere (0 : Fin n → ℝ) 1
  have hneg : ({(0, 0)} : Set (ℝ × ℝ)) ×ˢ S ⊆ F ⁻¹' Iio 0 := by
    rintro ⟨p,z⟩ ⟨(rfl : p = (0, 0)), hz⟩
    have hn : z ≠ 0 := by rintro rfl; simp [S] at hz
    have hid : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := PosDef.one
    change F ((0, 0), z) < 0
    simp only [F, heldEnergyRate_zero A B K h, zero_mul, add_zero, neg_lt_zero]
    simpa only [star_trivial] using hid.dotProduct_mulVec_pos hn
  obtain ⟨u, v, hu, _, h0, hs, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) (isOpen_Iio.preimage hF) hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (singleton_subset_iff.mp h0))
  refine ⟨δ, δ / 2, hδ, half_pos hδ, ?_⟩
  intro t ht z
  have hpair : (t, δ / 2) ∈ u := by
    apply hball
    rw [mem_ball, Prod.dist_eq]
    simpa [Real.dist_eq, abs_of_nonneg ht.1, abs_of_pos hδ] using
      max_lt ht.2 (half_lt_self hδ)
  by_cases hz : z = 0
  · simp [hz, heldEnergyRate, heldLinearFlow, energy]
  have hn := (norm_pos_iff.mpr hz).ne'
  have hunit : ‖z‖⁻¹ • z ∈ S := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  have hstrict : F ((t, δ / 2), ‖z‖⁻¹ • z) < 0 := huv ⟨hpair, hs hunit⟩
  have scale : F ((t, δ / 2), ‖z‖⁻¹ • z) * ‖z‖ ^ 2 = F ((t, δ / 2), z) := by
    simp only [F, heldEnergyRate, energy, heldLinearFlow, mulVec_smul, ← smul_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  have hle := mul_nonpos_of_nonpos_of_nonneg hstrict.le (sq_nonneg ‖z‖)
  rw [scale] at hle
  unfold F at hle
  dsimp only at hle
  linarith only [hle]

/-- Emulation of a Hurwitz continuous feedback by a periodic zero-order hold.
The overshoot factor and physical-time decay rate work for all sufficiently
small periods, both at the samples and at every intermediate time. -/
theorem emulated_linear_feedback_exponential (h : IsHurwitzPoly (A + B * K).charpoly) :
    ∃ δ C lam : ℝ, 0 < δ ∧ 0 < C ∧ 0 < lam ∧ ∀ s : SamplingSpec, s.period < δ →
      (∀ z : Fin n → ℝ, ∃ x, x 0 = z ∧ IsSampledFeedbackSolution s
        (fun w u => A *ᵥ w + B *ᵥ u) (fun w => K *ᵥ w) x) ∧
      ∀ x, IsSampledFeedbackSolution s (fun w u => A *ᵥ w + B *ᵥ u) (fun w => K *ᵥ w) x →
        (∀ k : ℕ, ‖x (k * s.period)‖ ≤ C * Real.exp (-lam * (k * s.period)) * ‖x 0‖) ∧
        ∀ t ≥ 0, ‖x t‖ ≤ C * Real.exp (-lam * t) * ‖x 0‖ := by
  obtain ⟨_, hp, _, hly, _⟩ := hurwitz_lyapunov_bridge (A + B * K) h
  let P := hurwitzGramian (A + B * K)
  obtain ⟨a, b, ha, hb, hquad⟩ := energy_bounds hp
  obtain ⟨δ, μ, hδ, hμ, hrate⟩ := short_hold_dissipation A B K hly
  refine ⟨δ, Real.sqrt (b / a), μ / 2, hδ, by positivity, half_pos hμ, ?_⟩
  intro s hs
  constructor
  · intro z
    apply exists_sampled_solution (P := fun _ => True) trivial
    intro t w _
    refine ⟨fun r => heldLinearFlow A B K (r - t) w, ?_, ?_, trivial⟩
    · simp only [sub_self, heldLinearFlow_zero]
    · intro r _
      exact ((heldLinearFlow_deriv A B K (r - t) w).comp_sub_const r t).hasDerivWithinAt
  intro x hx
  let times (k : ℕ) := k * s.period
  have strict : StrictMono times := fun _ _ hlt =>
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) s.period_pos
  have nextTime (k : ℕ) : times (k + 1) = times k + s.period := by
    simp [times, add_mul]
  have flow (k : ℕ) (t : ℝ) (ht : t ∈ Icc (times k) (times (k+1))) :
      energy P (x t) ≤ Real.exp (-μ * (t - times k)) * energy P (x (times k)) := by
    rw [nextTime] at ht
    have ht₀ := sub_nonneg.mpr ht.1
    have ht₁ : t - times k ≤ s.period := by linarith [ht.2]
    have hx' : x t = heldLinearFlow A B K (t - times k) (x (times k)) := by
      have he := exact_zoh_step_formula A B (a := times k) ht₀ (K *ᵥ x (times k)) x
        (fun r hr => by
          have sub : Icc (times k) (times k + (t - times k)) ⊆
              Icc (times k) (times k + s.period) :=
            Icc_subset_Icc le_rfl (by linarith)
          exact (hx k r (sub hr)).mono sub)
      rwa [add_sub_cancel] at he
    have hdec := exp_decay_on_Icc (a := 0) (b := t - times k) (k := -μ)
      (V := fun r => energy P (heldLinearFlow A B K r (x (times k))))
      (d := fun r => heldEnergyRate A B K P r (x (times k)))
      (fun r _ => (heldEnergyRate_deriv A B K P r _).hasDerivWithinAt)
      (fun r hr => hrate r ⟨hr.1, (hr.2.trans ht₁).trans_lt hs⟩ _)
      (t - times k) (right_mem_Icc.mpr ht₀)
    rw [hx']
    simpa only [sub_zero, heldLinearFlow_zero] using hdec
  have globalEnergy := piecewise_exp_decay_with_jump (V := fun _ r => energy P (x r))
    (lam := μ) (μ := 1) (show times 0 = 0 by simp [times]) strict zero_le_one flow
    (fun _ => by simp)
  have full (t : ℝ) (ht : 0 ≤ t) :
      ‖x t‖ ≤ Real.sqrt (b / a) * Real.exp (-(μ / 2) * t) * ‖x 0‖ := by
    obtain ⟨k, hk⟩ := cover_hold s ht
    have htk : t ∈ Icc (times k) (times (k+1)) := by rw [nextTime]; exact hk
    have hE := globalEnergy k t htk
    simp only [one_pow, one_mul] at hE
    have hn := (hquad (x t)).1.trans (hE.trans
      (mul_le_mul_of_nonneg_left (hquad (x 0)).2 (Real.exp_pos _).le))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
      show -(μ / 2) * t + -(μ / 2) * t = -μ * t by ring]
    apply (mul_le_mul_iff_right₀ ha).mp
    exact hn.trans_eq (by field_simp)
  exact ⟨fun k => full _ (mul_nonneg (Nat.cast_nonneg k) s.period_pos.le), full⟩

end Linear

end

end ControlPaperLib.DigitalImplementation
