import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Stability.LyapunovAndISS
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-! # Detectability and noise-free moving horizon estimation

The observer construction successively removes the directions visible in a finite
number of samples. Only the unobservable dynamics require a decay assumption.

For estimation, each horizon has its own minimizer. Truncation bounds the cost of
the *tail* of a new solution by a difference of optimal values. In particular,
summability concerns penalties (squared norms for least squares), and does not
require the solutions at successive horizons to agree.

References: Rao, Rawlings and Mayne, IEEE TAC 48 (2003), 246–258,
and Rawlings, Mayne and Diehl, Model Predictive Control, 2nd ed., Ch. 4.
-/

set_option autoImplicit false

namespace ControlPaperLib.Estimation

open ControlPaperLib.Foundations Filter Set
open scoped Topology

noncomputable section

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
  [NormedAddCommGroup Y]

/-- The sup norm of the samples strictly before time `k`, zero for an empty history. -/
def historyNorm {E : Type*} [NormedAddCommGroup E] (a : ℕ → E) (k : ℕ) : ℝ :=
  ‖fun i : Fin k => a i.val‖

private theorem history_le {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} {k : ℕ}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i < k, ‖a i‖ ≤ b) : historyNorm a k ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun i => h _ i.isLt

private theorem le_history {E : Type*} [NormedAddCommGroup E] (a : ℕ → E)
    {i k : ℕ} (hi : i < k) : ‖a i‖ ≤ historyNorm a k :=
  norm_le_pi_norm (fun j : Fin k => a j.val) ⟨i, hi⟩

/-- Incremental input/output-to-state stability, sampling the class KL function at
integer times. Both disturbance and output differences use the interval `[0,k)`. -/
def IsIIOSS (f : X → W → X) (h : X → Y) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γw γy : ℝ → ℝ), IsClassKL β ∧ IsClassK γw ∧ IsClassK γy ∧
    ∀ (x z : ℕ → X) (w u : ℕ → W),
      (∀ i, x (i+1) = f (x i) (w i)) → (∀ i, z (i+1) = f (z i) (u i)) →
      ∀ k, ‖x k - z k‖ ≤ β ‖x 0 - z 0‖ k +
        γw (historyNorm (fun i => w i - u i) k) +
        γy (historyNorm (fun i => h (x i) - h (z i)) k)

section Linear

variable [NormedSpace ℝ X] [NormedSpace ℝ W] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ X]

/-- Discrete detectability by a constant observer gain with exponential power decay. -/
def Detectable (A : Module.End ℝ X) (C : X →ₗ[ℝ] Y) : Prop :=
  ∃ (L : Y →ₗ[ℝ] X) (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (k : ℕ) (x : X), ‖((A - L.comp C) ^ k) x‖ ≤ M * ‖x‖ * ρ ^ k

-- Build a projection P onto S so that the powers of A P eventually have range
-- in S. The next subspace consists of those x in S with A x still in S.
private theorem eventual_range (A : Module.End ℝ X) (S : Submodule ℝ X) :
    ∃ (P : Module.End ℝ X) (n : ℕ), (∀ x, P x ∈ S) ∧ (∀ x ∈ S, P x = x) ∧
      ∀ k ≥ n, ∀ x, ((A * P) ^ k) x ∈ S := by
  induction S using WellFounded.induction
      (measure (fun T : Submodule ℝ X => Module.finrank ℝ T)).wf with
  | h S ih =>
    let T := S ⊓ S.comap A
    by_cases he : S ≤ T
    · obtain ⟨D, hd⟩ := S.exists_isCompl
      refine ⟨S.projection D hd, 1, Submodule.projection_apply_mem hd,
        fun _ hx => Submodule.projection_apply_of_mem_left hd hx, ?_⟩
      rintro (_ | k) hk x
      · omega
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (he (Submodule.projection_apply_mem hd _)).2
    have ht : T < S := lt_of_le_not_ge inf_le_left he
    obtain ⟨Q, n, hQ, hfix, htail⟩ := ih T (Submodule.finrank_lt_finrank_of_lt ht)
    have hd : Disjoint ((S ⊓ LinearMap.ker Q).map A) S := by
      apply Submodule.disjoint_def.mpr
      rintro _ ⟨x, ⟨hx, hxQ⟩, rfl⟩ hAx
      have hz : Q x = 0 := hxQ
      rw [hfix x ⟨hx, hAx⟩] at hz
      rw [hz, map_zero]
    obtain ⟨D, hD, hc⟩ := hd.exists_isCompl
    let P := S.projection D hc.symm
    have hp (x : X) : P x ∈ S := Submodule.projection_apply_mem hc.symm _
    have hpx (x : X) (hx : x ∈ S) : P x = x :=
      Submodule.projection_apply_of_mem_left hc.symm hx
    have hpa (x : X) (hx : x ∈ S) : P (A x) = A (Q x) := by
      have hz : P (A (x - Q x)) = 0 := by
        apply Submodule.projection_apply_of_mem_right hc.symm
        apply hD
        refine ⟨x - Q x, ⟨S.sub_mem hx (hQ x).1, ?_⟩, rfl⟩
        change Q (x - Q x) = 0
        rw [map_sub, hfix _ (hQ x), sub_self]
      rw [map_sub, map_sub, hpx _ (hQ x).2, sub_eq_zero] at hz
      exact hz
    have shift (k : ℕ) (x : X) : P (((A * P) ^ k) x) = ((A * Q) ^ k) (P x) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ' (A * Q), mul_apply_eq_comp, mul_apply_eq_comp,
          hpa _ (hp _), ih]
        rfl
    refine ⟨P, n + 1, hp, hpx, ?_⟩
    rintro (_ | k) hk x
    · omega
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, shift]
    exact (htail k (by omega) (P x)).2

-- Factor A - A P through C by extending a map on the range of C.
private theorem eventual_zero_output (A : Module.End ℝ X) (C : X →ₗ[ℝ] Y) :
    ∃ (L : Y →ₗ[ℝ] X) (n : ℕ), ∀ k ≥ n, ∀ x, C (((A - L.comp C) ^ k) x) = 0 := by
  obtain ⟨P, n, _, hfix, htail⟩ := eventual_range A (LinearMap.ker C)
  have hker : LinearMap.ker C ≤ LinearMap.ker (A - A * P) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, mul_apply_eq_comp, hfix x hx, sub_self]
  let D := (LinearMap.ker C).liftQ (A - A * P) hker
  obtain ⟨L, hL⟩ := (D.comp C.quotKerEquivRange.symm.toLinearMap).exists_extend
  have hl : L.comp C = A - A * P := by
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun hL (C.rangeRestrict x)
    change L (C x) = D (C.quotKerEquivRange.symm ⟨C x, _⟩) at hh
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at hh
    exact hh
  refine ⟨L, n, ?_⟩
  rw [hl, sub_sub_cancel]
  exact htail

private theorem exponential_of_block (F : Module.End ℝ X) {d : ℕ} (hd : 0 < d)
    (hb : ∀ x, ‖x‖ = 1 → ‖(F ^ d) x‖ ≤ 1/2) :
    ∃ M ρ : ℝ, 0 < M ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (k : ℕ) (x : X), ‖(F ^ k) x‖ ≤ M * ‖x‖ * ρ ^ k := by
  let ρ := (1/2 : ℝ) ^ (d : ℝ)⁻¹
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hpow : ρ ^ d = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hd.ne'
  have hblock (x : X) : ‖(F ^ d) x‖ ≤ ‖x‖ * ρ ^ d := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have h := hb (‖x‖⁻¹ • x)
      (by rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne'])
    rw [map_smul, norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ hn] at h
    rwa [hpow]
  let b (i : ℕ) := ‖(LinearMap.toContinuousLinearMap (F ^ i))‖ / ρ ^ i
  have hnn (i : ℕ) : 0 ≤ b i := by unfold b; positivity
  let M := (∑ i ∈ Finset.range d, b i) + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hnn i) one_pos
  refine ⟨M, ρ, hm, hr, hr1, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x
    by_cases hk : k < d
    · have hc : b k ≤ M := (Finset.single_le_sum (fun i _ => hnn i)
        (Finset.mem_range.mpr hk)).trans (le_add_of_nonneg_right zero_le_one)
      have ht := (div_le_iff₀ (pow_pos hr k)).mp hc
      exact ((LinearMap.toContinuousLinearMap (F ^ k)).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (mul_right_comm _ _ _))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    rw [pow_add, mul_apply_eq_comp]
    calc
      _ ≤ ‖(F ^ j) x‖ * ρ ^ d := hblock _
      _ ≤ M * ‖x‖ * ρ ^ j * ρ ^ d :=
        mul_le_mul_of_nonneg_right (ih j (by omega) x) (pow_nonneg hr.le _)
      _ = _ := by rw [pow_add]; ring

/-- After the finite observable transient, the zero-output i-IOSS bound contracts
the whole unit sphere in a common number of steps. -/
theorem IsIIOSS.detectable {A : Module.End ℝ X} {C : X →ₗ[ℝ] Y} {G : W →ₗ[ℝ] X}
    (hi : IsIIOSS (fun x w => A x + G w) C) : Detectable A C := by
  obtain ⟨β, γw, γy, hβ, hw, hy, h⟩ := hi
  obtain ⟨L, n, ht⟩ := eventual_zero_output A C
  let F := A - L.comp C
  let B := ‖(LinearMap.toContinuousLinearMap (F ^ n))‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hlim : Tendsto (fun k : ℕ => β B k) atTop (𝓝 0) :=
    (hβ.tendsto_zero B hB).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num))).exists
  refine ⟨L, exponential_of_block F (d := n + k) (by omega) ?_⟩
  intro x hx
  let z (j : ℕ) := (F ^ (n+j)) x
  have hout (j : ℕ) : C (z j) = 0 := ht _ (by omega) _
  have hz (j : ℕ) : z (j+1) = A (z j) + G 0 := by
    unfold z
    rw [← Nat.add_assoc, pow_succ', mul_apply_eq_comp]
    change A (z j) - L (C (z j)) = A (z j) + G 0
    rw [hout, map_zero, map_zero, sub_zero, add_zero]
  have h0 := h z (fun _ => 0) (fun _ => 0) (fun _ => 0) hz (by simp) k
  simp only [sub_zero, hout, map_zero, historyNorm, Pi.zero_def.symm, norm_zero,
    hw.zero_eq, hy.zero_eq, add_zero] at h0
  have hzB : ‖z 0‖ ≤ B := by
    have hb := (LinearMap.toContinuousLinearMap (F ^ n)).le_opNorm x
    rw [hx, mul_one] at hb
    exact hb.trans (le_add_of_nonneg_right zero_le_one)
  exact h0.trans (((hβ.classK k (by positivity)).strictMonoOn.monotoneOn
    (norm_nonneg _) hB.le hzB).trans hsmall.le)

-- Applying an extra power j to the error keeps the geometric tail explicit
-- throughout the induction, without requiring a one-step contraction.
omit [FiniteDimensional ℝ X] in
private theorem forced_bound {F : Module.End ℝ X} {M ρ : ℝ}
    (hm : 0 < M) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hp : ∀ (k : ℕ) (x : X), ‖(F ^ k) x‖ ≤ M * ‖x‖ * ρ ^ k)
    (e u : ℕ → X) (hs : ∀ i, e (i+1) = F (e i) + u i)
    (k : ℕ) {B : ℝ} (hb : 0 ≤ B) (hu : ∀ i < k, ‖u i‖ ≤ B) :
    ‖e k‖ ≤ M * ‖e 0‖ * ρ ^ k + M * B / (1 - ρ) := by
  let D := M * B / (1 - ρ)
  have hd : 0 ≤ D := div_nonneg (mul_nonneg hm.le hb) (sub_nonneg.mpr hr1.le)
  have he : D * (1 - ρ) = M * B := div_mul_cancel₀ _ (sub_pos.mpr hr1).ne'
  have h (n : ℕ) (hn : n ≤ k) (j : ℕ) :
      ‖(F ^ j) (e n)‖ ≤ M * ‖e 0‖ * ρ ^ (j+n) + D * ρ ^ j := by
    induction n generalizing j with
    | zero => exact (hp j _).trans (le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      rw [hs, map_add, ← mul_apply_eq_comp, ← pow_succ]
      apply (norm_add_le _ _).trans
      have hv : ‖(F ^ j) (u n)‖ ≤ M * B * ρ ^ j :=
        (hp j _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hu n hn) hm.le) (pow_nonneg hr.le _))
      apply (add_le_add (ih (by omega) (j+1)) hv).trans_eq
      rw [show j + 1 + n = j + (n + 1) by omega, pow_succ ρ j, ← he]
      ring
  simpa [D] using h k le_rfl 0

omit [FiniteDimensional ℝ X] in
private theorem positive_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] X) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, ‖T x‖ ≤ b * ‖x‖ := by
  let U := LinearMap.toContinuousLinearMap T
  exact ⟨‖U‖ + 1, by positivity, fun x => (U.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))⟩

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
/-- A Schur observer gives i-IOSS for any disturbance matrix. -/
theorem Detectable.isIIOSS {A : Module.End ℝ X} {C : X →ₗ[ℝ] Y}
    (hd : Detectable A C) (G : W →ₗ[ℝ] X) : IsIIOSS (fun x w => A x + G w) C := by
  obtain ⟨L, M, ρ, hm, hr, hr1, hp⟩ := hd
  obtain ⟨a, ha, hg⟩ := positive_bound G
  obtain ⟨b, hb, hl⟩ := positive_bound L
  have hd' := sub_pos.mpr hr1
  refine ⟨_, _, _, isClassKL_exp hm (neg_pos.mpr (Real.log_neg hr hr1)),
    (isClassKInf_linear (show 0 < M * a / (1-ρ) by positivity)).toIsClassK,
    (isClassKInf_linear (show 0 < M * b / (1-ρ) by positivity)).toIsClassK, ?_⟩
  intro x z w u hx hz k
  let dw (j : ℕ) := w j - u j
  let dy (j : ℕ) := C (x j) - C (z j)
  let e (j : ℕ) := x j - z j
  let v (j : ℕ) := G (dw j) + L (dy j)
  have he (i : ℕ) : e (i+1) = (A - L.comp C) (e i) + v i := by
    simp only [e, v, dw, dy, hx, hz, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  have hv (i : ℕ) (hi : i < k) :
      ‖v i‖ ≤ a * historyNorm dw k + b * historyNorm dy k :=
    (norm_add_le _ _).trans (add_le_add
      ((hg _).trans (mul_le_mul_of_nonneg_left (le_history dw hi) ha.le))
      ((hl _).trans (mul_le_mul_of_nonneg_left (le_history dy hi) hb.le)))
  refine (forced_bound hm hr hr1 hp e v he k (by unfold historyNorm; positivity) hv).trans_eq ?_
  rw [neg_neg, mul_comm (Real.log ρ), Real.exp_nat_mul, Real.exp_log hr]
  unfold e dw dy
  ring

/-- Linear i-IOSS iff detectability, including additive state noise by taking
`G = LinearMap.id`. No reachability assumption on the disturbance channel is needed. -/
theorem linear_isIIOSS_iff_detectable (A : Module.End ℝ X) (G : W →ₗ[ℝ] X)
    (C : X →ₗ[ℝ] Y) : IsIIOSS (fun x w => A x + G w) C ↔ Detectable A C :=
  ⟨IsIIOSS.detectable, fun hd => hd.isIIOSS G⟩

end Linear

section Estimates

variable {f : X → W → X} {h : X → Y} {x : ℕ → X}
  {ℓw : W → ℝ} {ℓv : Y → ℝ} {Γ : X → ℝ}

/-- A noise penalty vanishing at the origin with a radial class K lower bound. -/
def IsEstimationPenalty {E : Type*} [NormedAddCommGroup E] (ℓ : E → ℝ) : Prop :=
  ℓ 0 = 0 ∧ ∃ α, IsClassK α ∧ ∀ d, α ‖d‖ ≤ ℓ d

/-- Only one sublevel of each cost is needed, at the cost of the true trajectory. -/
def BoundedCostSublevel {E : Type*} [NormedAddCommGroup E] (ℓ : E → ℝ) (c : ℝ) : Prop :=
  ∃ R > 0, ∀ d, ℓ d ≤ c → ‖d‖ ≤ R

private theorem radius_of_classKInf {α : ℝ → ℝ} (ha : IsClassKInf α) (c : ℝ) :
    ∃ R > 0, ∀ r ≥ 0, α r ≤ c → r ≤ R := by
  obtain ⟨R, hr, hc⟩ := ((eventually_gt_atTop 0).and
    (ha.tendsto_atTop.eventually (eventually_gt_atTop c))).exists
  refine ⟨R, hr, fun r h₀ h => le_of_not_gt fun hlt => ?_⟩
  exact hc.not_ge ((ha.strictMonoOn.monotoneOn hr.le h₀ hlt.le).trans h)

/-- In particular every coercive quadratic prior or stage penalty has bounded sublevels. -/
theorem boundedCostSublevel_of_classKInf {E : Type*} [NormedAddCommGroup E]
    {ℓ : E → ℝ} {α : ℝ → ℝ} (ha : IsClassKInf α) (p : E)
    (hl : ∀ d, α ‖d - p‖ ≤ ℓ d) (c : ℝ) : BoundedCostSublevel ℓ c := by
  obtain ⟨R, hr, hb⟩ := radius_of_classKInf ha c
  refine ⟨R + ‖p‖, by positivity, fun d hd => ?_⟩
  calc
    ‖d‖ = ‖d - p + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖d - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (hb _ (norm_nonneg _) ((hl d).trans hd)) _

private theorem penalty_nn {E : Type*} [NormedAddCommGroup E] {ℓ : E → ℝ}
    (hl : IsEstimationPenalty ℓ) (d : E) : 0 ≤ ℓ d := by
  obtain ⟨_, α, ha, hb⟩ := hl
  exact (ha.nonneg (norm_nonneg _)).trans (hb d)

/-- Stage cost with the measured output minus the predicted output as residual. -/
def estimationStage (h : X → Y) (ℓw : W → ℝ) (ℓv : Y → ℝ) (y : ℕ → Y)
    (z : ℕ → X) (w : ℕ → W) (i : ℕ) : ℝ :=
  ℓw (w i) + ℓv (y i - h (z i))

/-- Prior at time `s` plus the next `n` stage costs. Full information uses `s = 0`. -/
def estimationCost (h : X → Y) (ℓw : W → ℝ) (ℓv : Y → ℝ) (y : ℕ → Y)
    (prior : X → ℝ) (s n : ℕ) (z : ℕ → X) (w : ℕ → W) : ℝ :=
  prior (z s) + ∑ i ∈ Finset.range n, estimationStage h ℓw ℓv y z w (s+i)

/-- An attained minimum. Every finite candidate extends beyond the window by recursion.
Only its initial state and the `n` disturbance samples affect the problem. -/
def IsOptimalEstimate (f : X → W → X) (h : X → Y) (ℓw : W → ℝ) (ℓv : Y → ℝ)
    (y : ℕ → Y) (prior : X → ℝ) (s n : ℕ) (z : ℕ → X) (w : ℕ → W) : Prop :=
  (∀ i ≥ s, z (i+1) = f (z i) (w i)) ∧
  ∀ (a : ℕ → X) (u : ℕ → W), (∀ i ≥ s, a (i+1) = f (a i) (u i)) →
    estimationCost h ℓw ℓv y prior s n z w ≤ estimationCost h ℓw ℓv y prior s n a u

omit [NormedAddCommGroup X] in
private theorem stage_nn (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv)
    (y : ℕ → Y) (z : ℕ → X) (w : ℕ → W) (i : ℕ) :
    0 ≤ estimationStage h ℓw ℓv y z w i :=
  add_nonneg (penalty_nn hw _) (penalty_nn hv _)

private theorem summable_gap {V : ℕ → ℝ} {c : ℝ} (h₀ : ∀ t, 0 ≤ V t)
    (hc : ∀ t, V t ≤ c) {p q : ℕ} (hle : ∀ t, V (t+p) ≤ V (t+q)) :
    Summable (fun t => V (t+q) - V (t+p)) := by
  apply summable_of_sum_range_le (fun i => sub_nonneg.mpr (hle i))
    (c := (q : ℝ) * c + ∑ i ∈ Finset.range p, V i)
  intro n
  have shift (k : ℕ) :
      ∑ i ∈ Finset.range n, V (i+k) =
        (∑ i ∈ Finset.range n, V i) + (∑ i ∈ Finset.range k, V (n+i)) -
          ∑ i ∈ Finset.range k, V i := by
    rw [← Finset.sum_range_add, Nat.add_comm n, Finset.sum_range_add, add_sub_cancel_left]
    simp only [Nat.add_comm k]
  have hb : (∑ i ∈ Finset.range q, V (n+i)) ≤ (q : ℝ) * c := by
    simpa using Finset.sum_le_sum (s := Finset.range q) (fun i _ => hc (n+i))
  rw [Finset.sum_sub_distrib, shift, shift]
  linarith only [hb, Finset.sum_nonneg (s := Finset.range q) (fun i _ => h₀ i),
    Finset.sum_nonneg (s := Finset.range p) (fun i _ => h₀ (n+i))]

private theorem small_of_classK {E : Type*} [NormedAddCommGroup E]
    {α : ℝ → ℝ} (ha : IsClassK α) {a : ℕ → E} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (ha' : ∀ t, α ‖a t‖ ≤ g t) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg.eventually_lt_const (ha.pos hε)] with t ht
  rw [dist_zero_right]
  exact lt_of_not_ge fun he =>
    ht.not_ge ((ha.strictMonoOn.monotoneOn hε.le (norm_nonneg _) he).trans (ha' t))

private theorem small_stage {a : ℕ → W} {b : ℕ → Y} {g : ℕ → ℝ}
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv)
    (hg : Tendsto g atTop (𝓝 0)) (hs : ∀ t, ℓw (a t) + ℓv (b t) ≤ g t) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  obtain ⟨α, ha, hw'⟩ := hw.2
  obtain ⟨δ, hd, hv'⟩ := hv.2
  exact ⟨small_of_classK ha hg fun t => (hw' _).trans
    ((le_add_of_nonneg_right (penalty_nn hv _)).trans (hs t)),
    small_of_classK hd hg fun t => (hv' _).trans
    ((le_add_of_nonneg_left (penalty_nn hw _)).trans (hs t))⟩

private theorem small_history {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    {γ : ℝ → ℝ} (hg : IsClassK γ) (a : ℕ → ℕ → E)
    (ha : ∀ i < k, Tendsto (fun t => a t i) atTop (𝓝 0)) :
    Tendsto (fun t => γ (historyNorm (a t) k)) atTop (𝓝 0) := by
  have hv : Tendsto (fun t (i : Fin k) => a t i.val) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => ha _ i.isLt
  have hu : Tendsto (fun t => historyNorm (a t) k) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mp hv,
      Eventually.of_forall fun _ => norm_nonneg _⟩
  have ht := (hg.continuousOn 0 (by simp)).tendsto.comp hu
  rwa [hg.zero_eq] at ht

-- Restart i-IOSS on a fixed final segment. Its length is chosen from the KL
-- bound first, and only then is the starting time sent to infinity.
private theorem terminal_convergence (hi : IsIIOSS f h)
    (hx : ∀ t, x (t+1) = f (x t) 0) (p : ℕ → X) {R : ℝ} (hr : 0 < R)
    (windows : ∀ k : ℕ, ∃ (z : ℕ → ℕ → X) (w : ℕ → ℕ → W),
      (∀ t i, z t (i+1) = f (z t i) (w t i)) ∧
      (∀ t, ‖x t - z t 0‖ ≤ R) ∧
      (∀ i < k, Tendsto (fun t => w t i) atTop (𝓝 0)) ∧
      (∀ i < k, Tendsto (fun t => h (x (t+i)) - h (z t i)) atTop (𝓝 0)) ∧
      Tendsto (fun t => z t k - p (t+k)) atTop (𝓝 0)) :
    Tendsto (fun T => ‖p T - x T‖) atTop (𝓝 0) := by
  obtain ⟨β, γw, γy, hβ, hw, hy, hios⟩ := hi
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  have hkl : Tendsto (fun k : ℕ => β R k) atTop (𝓝 0) :=
    (hβ.tendsto_zero R hr).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := (hkl.eventually_lt_const hε).exists
  obtain ⟨z, u, hz, hb, hu, hv, he⟩ := windows k
  have h₁ := small_history (k := k) hw (fun t i => 0 - u t i)
    (fun i hi => by simpa using (hu i hi).neg)
  have h₂ := small_history (k := k) hy (fun t i => h (x (t+i)) - h (z t i)) hv
  have h₃ := tendsto_zero_iff_norm_tendsto_zero.mp he
  have hl := (((tendsto_const_nhds (x := β R k)).add h₁).add h₂).add h₃
  simp only [add_zero] at hl
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hl.eventually_lt_const hk)
  apply eventually_atTop.mpr
  refine ⟨m+k, fun T hT => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ T by omega)
  have hest := hios (fun i => x (t+i)) (z t) (fun _ => 0) (u t)
    (fun i => hx (t+i)) (hz t) k
  have hle := (hβ.classK k (by positivity)).strictMonoOn.monotoneOn
    (norm_nonneg _) hr.le (hb t)
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (z t k) _).trans_lt
    ((add_le_add_left (hest.trans (add_le_add_left (add_le_add_left hle _) _)) _).trans_lt
      (hm t (by omega)))

section FullInformation

variable {z : ℕ → ℕ → X} {w : ℕ → ℕ → W}

omit [NormedAddCommGroup X] in
private theorem fie_comparison (hx : ∀ t, x (t+1) = f (x t) 0)
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv) (hΓ : ∀ a, 0 ≤ Γ a)
    (opt : ∀ T, IsOptimalEstimate f h ℓw ℓv (h ∘ x) Γ 0 T (z T) (w T))
    {V : ℕ → ℝ} (hV : ∀ T, V T = estimationCost h ℓw ℓv (h ∘ x) Γ 0 T (z T) (w T)) :
    (∀ T, 0 ≤ V T) ∧ (∀ T, V T ≤ Γ (x 0)) ∧
    ∀ t k, (∑ i ∈ Finset.range k,
      estimationStage h ℓw ℓv (h ∘ x) (z (t+k)) (w (t+k)) (t+i)) ≤ V (t+k) - V t := by
  refine ⟨fun T => ?_, fun T => ?_, fun t k => ?_⟩
  · rw [hV, estimationCost]
    exact add_nonneg (hΓ _) (Finset.sum_nonneg fun _ _ => stage_nn hw hv _ _ _ _)
  · rw [hV]
    apply ((opt T).2 x (fun _ => 0) (fun i _ => hx i)).trans
    simp [estimationCost, estimationStage, hw.1, hv.1]
  · rw [hV, hV, le_sub_iff_add_le, add_comm]
    have hc := (opt t).2 (z (t+k)) (w (t+k)) (opt (t+k)).1
    simp only [estimationCost, Nat.zero_add, Finset.sum_range_add, ← add_assoc] at hc ⊢
    exact add_le_add_left hc _

omit [NormedAddCommGroup X] in
/-- Full-information minimizers have uniformly bounded cost and uniformly small
tails. At every fixed lag from the end, the penalties are summable across solves,
and both the estimated disturbances and the residuals vanish. No coercivity of
the prior is required for these conclusions. -/
theorem fullInformation_bounds (hx : ∀ t, x (t+1) = f (x t) 0)
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv) (hΓ : ∀ a, 0 ≤ Γ a)
    (opt : ∀ T, IsOptimalEstimate f h ℓw ℓv (h ∘ x) Γ 0 T (z T) (w T)) :
    (∀ T, estimationCost h ℓw ℓv (h ∘ x) Γ 0 T (z T) (w T) ≤ Γ (x 0)) ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ∀ k : ℕ, (∑ i ∈ Finset.range k,
      estimationStage h ℓw ℓv (h ∘ x) (z (t+k)) (w (t+k)) (t+i)) < ε) ∧
    ∀ k i : ℕ, i < k →
      Summable (fun t => estimationStage h ℓw ℓv (h ∘ x) (z (t+k)) (w (t+k)) (t+i)) ∧
      Tendsto (fun t => w (t+k) (t+i)) atTop (𝓝 0) ∧
      Tendsto (fun t => h (x (t+i)) - h (z (t+k) (t+i))) atTop (𝓝 0) := by
  let V (T : ℕ) := estimationCost h ℓw ℓv (h ∘ x) Γ 0 T (z T) (w T)
  obtain ⟨h₀, hc, ht⟩ := fie_comparison hx hw hv hΓ opt (V := V) (fun _ => rfl)
  have hm : Monotone V := by
    intro t T hT
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
    exact sub_nonneg.mp ((Finset.sum_nonneg fun _ _ => stage_nn hw hv _ _ _ _).trans (ht t k))
  refine ⟨hc, ?_, fun k i hi => ?_⟩
  · have hb : BddAbove (range V) := ⟨_, forall_mem_range.mpr hc⟩
    intro ε hε
    have hl := tendsto_atTop_ciSup hm hb
    filter_upwards [hl.eventually_const_lt (sub_lt_self _ hε)] with t he k
    exact (ht t k).trans_lt (by linarith only [le_ciSup hb (t+k), he])
  · have hs : Summable (fun t =>
        estimationStage h ℓw ℓv (h ∘ x) (z (t+k)) (w (t+k)) (t+i)) :=
      Summable.of_nonneg_of_le (fun _ => stage_nn hw hv _ _ _ _)
        (fun t => (Finset.single_le_sum (fun j _ => stage_nn hw hv _ _ _ (t+j))
          (Finset.mem_range.mpr hi)).trans (ht t k))
        (summable_gap h₀ hc (p := 0) (q := k) fun _ => hm (by omega))
    exact ⟨hs, small_stage hw hv hs.tendsto_atTop_zero (fun _ => le_rfl)⟩

/-- Noise-free full-information convergence. The finite cost at the true initial
state must bound the candidate magnitudes, as it does for least squares with a
positive definite prior. Mere nonnegativity of a flat prior would allow arbitrarily
large initial estimates even in an unobserved, strictly stable scalar system. -/
theorem fullInformation_convergence (hi : IsIIOSS f h) (hx : ∀ t, x (t+1) = f (x t) 0)
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv) (hΓ : ∀ a, 0 ≤ Γ a)
    (bΓ : BoundedCostSublevel Γ (Γ (x 0))) (bw : BoundedCostSublevel ℓw (Γ (x 0)))
    (bv : BoundedCostSublevel ℓv (Γ (x 0)))
    (opt : ∀ T, IsOptimalEstimate f h ℓw ℓv (h ∘ x) Γ 0 T (z T) (w T)) :
    Tendsto (fun T => ‖z T T - x T‖) atTop (𝓝 0) := by
  obtain ⟨hc, _, ht⟩ := fullInformation_bounds hx hw hv hΓ opt
  obtain ⟨D, hd, hD⟩ := bΓ
  obtain ⟨B, hb, hB⟩ := bw
  obtain ⟨E, he, hE⟩ := bv
  obtain ⟨β, γw, γy, hβ, hγw, hγy, hios⟩ := hi
  let R := ‖x 0‖ + D
  have hr : 0 < R := by unfold R; positivity
  let M := β R 0 + γw B + γy E
  have hm : 0 < M := add_pos (add_pos ((hβ.classK 0 le_rfl).pos hr) (hγw.pos hb)) (hγy.pos he)
  have hbound (T t : ℕ) (hlt : t ≤ T) : ‖x t - z T t‖ ≤ M := by
    let s := estimationStage h ℓw ℓv (h ∘ x) (z T) (w T)
    have hn (i : ℕ) : 0 ≤ s i := stage_nn hw hv _ _ _ _
    have hcost : Γ (z T 0) + ∑ i ∈ Finset.range T, s i ≤ Γ (x 0) := by
      simpa only [estimationCost, Nat.zero_add] using hc T
    have hinit : ‖x 0 - z T 0‖ ≤ R :=
      (norm_sub_le _ _).trans (add_le_add_right (hD _ ((le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ => hn i)).trans hcost)) _)
    have hs (i : ℕ) (hi : i < t) : s i ≤ Γ (x 0) :=
      (Finset.single_le_sum (fun j _ => hn j)
        (Finset.mem_range.mpr (hi.trans_le hlt))).trans
          ((le_add_of_nonneg_left (hΓ _)).trans hcost)
    have hw' : historyNorm (fun i => 0 - w T i) t ≤ B := by
      apply history_le hb.le
      intro i hi
      rw [zero_sub, norm_neg]
      exact hB _ ((le_add_of_nonneg_right (penalty_nn hv _)).trans (hs i hi))
    have hy' : historyNorm (fun i => h (x i) - h (z T i)) t ≤ E :=
      history_le he.le fun i hi =>
        hE _ ((le_add_of_nonneg_left (penalty_nn hw _)).trans (hs i hi))
    apply (hios x (z T) (fun _ => 0) (w T) hx (fun i => (opt T).1 i (Nat.zero_le _)) t).trans
    have ht₀ : 0 ≤ (t : ℝ) := by positivity
    exact add_le_add (add_le_add (((hβ.classK _ ht₀).strictMonoOn.monotoneOn
      (norm_nonneg _) hr.le hinit).trans (hβ.antitoneOn R hr (mem_Ici.mpr le_rfl) ht₀ ht₀))
      (hγw.strictMonoOn.monotoneOn (norm_nonneg _) hb.le hw'))
      (hγy.strictMonoOn.monotoneOn (norm_nonneg _) he.le hy')
  apply terminal_convergence ⟨β, γw, γy, hβ, hγw, hγy, hios⟩ hx (fun T => z T T) hm
  intro k
  refine ⟨fun t i => z (t+k) (t+i), fun t i => w (t+k) (t+i),
    fun t i => (opt (t+k)).1 (t+i) (Nat.zero_le _), fun t => hbound _ t (by omega),
    fun i hi => (ht k i hi).2.1, fun i hi => (ht k i hi).2.2, ?_⟩
  simp

private theorem square_classKInf : IsClassKInf (fun r : ℝ => r ^ 2) :=
  ⟨⟨by simp, (continuous_id.pow 2).continuousOn,
    fun _ ha _ _ hab => pow_lt_pow_left₀ hab ha (by decide)⟩, tendsto_pow_atTop (by decide)⟩

private theorem square_penalty {E : Type*} [NormedAddCommGroup E] :
    IsEstimationPenalty (fun d : E => ‖d‖ ^ 2) :=
  ⟨by simp, _, square_classKInf.toIsClassK, fun _ => le_rfl⟩

/-- Ordinary least squares with a finite quadratic prior needs no separate bound
on the optimizers. In particular the latest disturbance and output residual are
square summable over the successive estimates. -/
theorem fullInformation_leastSquares (hi : IsIIOSS f h) (hx : ∀ t, x (t+1) = f (x t) 0)
    (p₀ : X) (opt : ∀ T, IsOptimalEstimate f h (fun u => ‖u‖ ^ 2) (fun v => ‖v‖ ^ 2)
      (h ∘ x) (fun a => ‖a - p₀‖ ^ 2) 0 T (z T) (w T)) :
    (∀ T, estimationCost h (fun u => ‖u‖ ^ 2) (fun v => ‖v‖ ^ 2) (h ∘ x)
      (fun a => ‖a - p₀‖ ^ 2) 0 T (z T) (w T) ≤ ‖x 0 - p₀‖ ^ 2) ∧
    Summable (fun t => ‖w (t+1) t‖ ^ 2 + ‖h (x t) - h (z (t+1) t)‖ ^ 2) ∧
    Tendsto (fun t => w (t+1) t) atTop (𝓝 0) ∧
    Tendsto (fun t => h (x t) - h (z (t+1) t)) atTop (𝓝 0) ∧
    Tendsto (fun T => ‖z T T - x T‖) atTop (𝓝 0) := by
  have hΓ (a : X) : 0 ≤ ‖a - p₀‖ ^ 2 := sq_nonneg _
  obtain ⟨hc, _, ht⟩ := fullInformation_bounds hx square_penalty square_penalty hΓ opt
  obtain ⟨hs, hw, hv⟩ := ht 1 0 Nat.zero_lt_one
  refine ⟨hc, hs, hw, hv, fullInformation_convergence hi hx square_penalty square_penalty
    hΓ ?_ ?_ ?_ opt⟩
  · exact boundedCostSublevel_of_classKInf square_classKInf p₀ (fun _ => le_rfl) _
  · exact boundedCostSublevel_of_classKInf square_classKInf 0 (by simp) _
  · exact boundedCostSublevel_of_classKInf square_classKInf 0 (by simp) _

/-- A finite nonnegative prior by itself does not guarantee FIE convergence.
For the stable unmeasured scalar system, starting the horizon-`T` solution
at `2^T` is optimal for the flat prior and gives terminal error one. -/
theorem flat_prior_counterexample :
    IsIIOSS (fun x (_ : ℝ) => (1/2 : ℝ) * x) (fun _ => (0 : ℝ)) ∧
    ∃ z : ℕ → ℕ → ℝ, (∀ T, IsOptimalEstimate (fun x (_ : ℝ) => (1/2 : ℝ) * x)
      (fun _ => (0 : ℝ)) (fun u => ‖u‖ ^ 2) (fun v => ‖v‖ ^ 2) 0 (fun _ => 0)
      0 T (z T) 0) ∧ ∀ T, ‖z T T - 0‖ = 1 := by
  let A : Module.End ℝ ℝ := (1/2 : ℝ) • (1 : Module.End ℝ ℝ)
  have hd : Detectable A (0 : ℝ →ₗ[ℝ] ℝ) := by
    refine ⟨0, 1, 1/2, one_pos, by norm_num, by norm_num, fun k x => ?_⟩
    simp only [A, LinearMap.zero_comp, sub_zero, smul_pow, one_pow, LinearMap.smul_apply,
      one_apply_eq_self, norm_smul_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ) ^ k)]
    rw [one_mul, mul_comm]
  refine ⟨?_, fun T i => (1/2 : ℝ) ^ i * 2 ^ T, fun T => ⟨?_, ?_⟩, fun T => ?_⟩
  · have hlin := hd.isIIOSS (0 : ℝ →ₗ[ℝ] ℝ)
    change IsIIOSS (fun x (_ : ℝ) => (1/2 : ℝ) * x + 0) (fun _ => (0 : ℝ)) at hlin
    simpa only [add_zero] using hlin
  · intro i _
    simp only [pow_succ', mul_assoc]
  · intro a u _
    simp only [estimationCost, estimationStage, Pi.zero_apply, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, Finset.sum_const_zero, zero_add]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · simp

end FullInformation

section MovingHorizon

variable {N : ℕ} {Z : ℕ → X → ℝ} {V : ℕ → ℝ} {p : ℕ → X}
  {z : ℕ → ℕ → X} {w : ℕ → ℕ → W}

/-- Arrival underestimator with one-step dissipation and a positive definite
lower bound relative to the value and estimate already computed at time `t`.
The first two inequalities imply the full-information upper bound for every
reachable endpoint, with no need for an attained endpoint-constrained infimum. -/
def IsArrivalCost (f : X → W → X) (h : X → Y) (ℓw : W → ℝ) (ℓv : Y → ℝ)
    (y : ℕ → Y) (Γ : X → ℝ) (Z : ℕ → X → ℝ) (V : ℕ → ℝ) (p : ℕ → X) : Prop :=
  (∀ a, Z 0 a ≤ Γ a) ∧
  (∀ t a u, Z (t+1) (f a u) ≤ Z t a + (ℓw u + ℓv (y t - h a))) ∧
  (∀ t, 0 ≤ V t) ∧
  ∃ α, IsClassKInf α ∧ ∀ t a, V t + α ‖a - p t‖ ≤ Z t a

omit [NormedAddCommGroup W] in
/-- The arrival cost is no larger than the cost of any full-information
history reaching the specified endpoint, hence no larger than the optimal one. -/
theorem IsArrivalCost.le_fullInformation {y : ℕ → Y}
    (ha : IsArrivalCost f h ℓw ℓv y Γ Z V p)
    (a : ℕ → X) (u : ℕ → W) (hs : ∀ i, a (i+1) = f (a i) (u i)) (T : ℕ) :
    Z T (a T) ≤ estimationCost h ℓw ℓv y Γ 0 T a u := by
  simp only [estimationCost, Nat.zero_add]
  induction T with
  | zero => simpa using ha.1 (a 0)
  | succ T ih =>
    rw [hs, Finset.sum_range_succ, ← add_assoc]
    exact (ha.2.1 T (a T) (u T)).trans (add_le_add_left ih _)

/-- At time `T = t + N` the solution for the window starting at `t` determines
both the optimal cost `V T` and the terminal estimate `p T`. The initialization
for times below `N` can be any initialization satisfying the arrival bounds. -/
def IsMovingHorizonEstimate (f : X → W → X) (h : X → Y) (ℓw : W → ℝ) (ℓv : Y → ℝ)
    (y : ℕ → Y) (Z : ℕ → X → ℝ) (N : ℕ) (z : ℕ → ℕ → X) (w : ℕ → ℕ → W)
    (V : ℕ → ℝ) (p : ℕ → X) : Prop :=
  ∀ t, IsOptimalEstimate f h ℓw ℓv y (Z t) t N (z t) (w t) ∧
    V (t+N) = estimationCost h ℓw ℓv y (Z t) t N (z t) (w t) ∧ p (t+N) = z t (t+N)

/-- One step of the true trajectory can always be appended at zero cost. -/
private theorem arrival_true (hx : ∀ t, x (t+1) = f (x t) 0)
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv)
    (ha : IsArrivalCost f h ℓw ℓv (h ∘ x) Γ Z V p) (t : ℕ) : Z t (x t) ≤ Γ (x 0) := by
  simpa [estimationCost, estimationStage, hw.1, hv.1] using
    ha.le_fullInformation x (fun _ => 0) hx t

-- Each solved window pays for the displacement of the old estimate and all
-- stages. The first transition also pays for the next displacement. This uses
-- two different gaps, neither of which assumes monotonicity between neighbors.
private theorem window_gaps (hn : 1 ≤ N) (hw : IsEstimationPenalty ℓw)
    (hv : IsEstimationPenalty ℓv) (ha : IsArrivalCost f h ℓw ℓv (h ∘ x) Γ Z V p)
    (opt : IsMovingHorizonEstimate f h ℓw ℓv (h ∘ x) Z N z w V p)
    (t : ℕ) :
    (∀ i < N, Z t (z t t) + estimationStage h ℓw ℓv (h ∘ x) (z t) (w t) (t+i)
      ≤ V (t+N)) ∧ Z (t+1) (z t (t+1)) ≤ V (t+N) := by
  have hs (i : ℕ) (hi : i < N) :
      Z t (z t t) + estimationStage h ℓw ℓv (h ∘ x) (z t) (w t) (t+i) ≤ V (t+N) := by
    rw [(opt t).2.1, estimationCost]
    exact add_le_add_right (Finset.single_le_sum (fun j _ =>
      stage_nn hw hv _ _ _ (t+j)) (Finset.mem_range.mpr hi)) _
  refine ⟨hs, ?_⟩
  rw [(opt t).1.1 t le_rfl]
  exact (ha.2.1 t (z t t) (w t t)).trans (hs 0 hn)

/-- Noise-free boundedness and summability at every position in a moving window.
The first two states of the optimized trajectory also agree asymptotically with
the estimates previously reported at those times. -/
theorem movingHorizon_bounds (hn : 1 ≤ N) (hx : ∀ t, x (t+1) = f (x t) 0)
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv)
    (ha : IsArrivalCost f h ℓw ℓv (h ∘ x) Γ Z V p)
    (opt : IsMovingHorizonEstimate f h ℓw ℓv (h ∘ x) Z N z w V p) :
    (∀ t, V t ≤ Γ (x 0)) ∧
    (∀ i < N, Summable (fun t => estimationStage h ℓw ℓv (h ∘ x) (z t) (w t) (t+i)) ∧
      Tendsto (fun t => w t (t+i)) atTop (𝓝 0) ∧
      Tendsto (fun t => h (x (t+i)) - h (z t (t+i))) atTop (𝓝 0)) ∧
    Tendsto (fun t => z t t - p t) atTop (𝓝 0) ∧
    Tendsto (fun t => z t (t+1) - p (t+1)) atTop (𝓝 0) := by
  have h₀ := ha.2.2.1
  obtain ⟨α, hα, hlow⟩ := ha.2.2.2
  have hle (t : ℕ) (a : X) : V t ≤ Z t a :=
    (le_add_of_nonneg_right (hα.nonneg (norm_nonneg _))).trans (hlow t a)
  have hc (t : ℕ) : V t ≤ Γ (x 0) :=
    (hle t (x t)).trans (arrival_true hx hw hv ha t)
  have hg := window_gaps hn hw hv ha opt
  have hstart (t : ℕ) : Z t (z t t) ≤ V (t+N) :=
    (le_add_of_nonneg_right (stage_nn hw hv _ _ _ _)).trans ((hg t).1 0 hn)
  have hs : Summable (fun t => V (t+N) - V t) :=
    summable_gap h₀ hc (p := 0) (fun t => (hle _ _).trans (hstart t))
  have hs' := summable_gap h₀ hc (p := 1) (q := N)
    (fun t => (hle _ _).trans (hg t).2)
  refine ⟨hc, fun i hi => ?_, small_of_classK hα.toIsClassK hs.tendsto_atTop_zero ?_,
    small_of_classK hα.toIsClassK hs'.tendsto_atTop_zero ?_⟩
  · have hsum : Summable (fun t =>
        estimationStage h ℓw ℓv (h ∘ x) (z t) (w t) (t+i)) := by
      apply Summable.of_nonneg_of_le (fun _ => stage_nn hw hv _ _ _ _) _ hs
      intro t
      rw [le_sub_iff_add_le, add_comm]
      exact (add_le_add_left (hle t (z t t)) _).trans ((hg t).1 i hi)
    exact ⟨hsum, small_stage hw hv hsum.tendsto_atTop_zero (fun _ => le_rfl)⟩
  · intro t
    rw [le_sub_iff_add_le, add_comm]
    exact (hlow _ _).trans (hstart t)
  · intro t
    rw [le_sub_iff_add_le, add_comm]
    exact (hlow _ _).trans (hg t).2

private theorem moving_path (hn : 1 ≤ N) (hx : ∀ t, x (t+1) = f (x t) 0)
    (hw : IsEstimationPenalty ℓw) (hv : IsEstimationPenalty ℓv)
    (ha : IsArrivalCost f h ℓw ℓv (h ∘ x) Γ Z V p)
    (opt : IsMovingHorizonEstimate f h ℓw ℓv (h ∘ x) Z N z w V p) :
    ∃ (a : ℕ → X) (u : ℕ → W) (R : ℝ), 0 < R ∧ (∀ t, ‖x t - a t‖ ≤ R) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto (fun t => h (x t) - h (a t)) atTop (𝓝 0) ∧
      Tendsto (fun t => a t - p t) atTop (𝓝 0) ∧
      Tendsto (fun t => a (t+1) - f (a t) (u t)) atTop (𝓝 0) := by
  obtain ⟨hc, hs, hfirst, hnext⟩ := movingHorizon_bounds hn hx hw hv ha opt
  obtain ⟨α, hα, hlow⟩ := ha.2.2.2
  obtain ⟨R, hr, hR⟩ := radius_of_classKInf hα (Γ (x 0))
  have hb (t : ℕ) (b : X) (hle : Z t b ≤ Γ (x 0)) : ‖b - p t‖ ≤ R :=
    hR _ (norm_nonneg _) ((le_add_of_nonneg_left (ha.2.2.1 t)).trans
      ((hlow t b).trans hle))
  refine ⟨fun t => z t t, fun t => w t t, R + R, by positivity, fun t => ?_,
    (hs 0 hn).2.1, (hs 0 hn).2.2, hfirst, ?_⟩
  · have hstart : Z t (z t t) ≤ V (t+N) :=
      (le_add_of_nonneg_right (stage_nn hw hv _ _ _ _)).trans
        ((window_gaps hn hw hv ha opt t).1 0 hn)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (p t) _).trans
    rw [norm_sub_rev (p t)]
    exact add_le_add (hb _ _ (arrival_true hx hw hv ha t)) (hb _ _ (hstart.trans (hc _)))
  · have hh := (hfirst.comp (tendsto_add_atTop_nat 1)).sub hnext
    simp only [Function.comp_def, sub_sub_sub_cancel_right, sub_zero] at hh
    simpa only [fun t => (opt t).1.1 t le_rfl] using hh

/-- The augmented-input version of i-IOSS (MHE detectability in Rawlings,
Mayne and Diehl, Definition 4.24) directly absorbs the mismatch between
successively reoptimized windows. No continuity assumption is needed here. -/
theorem movingHorizon_convergence_augmented (hn : 1 ≤ N)
    (hi : IsIIOSS (fun a (u : W × X) => f a u.1 + u.2) h)
    (hx : ∀ t, x (t+1) = f (x t) 0) (hw : IsEstimationPenalty ℓw)
    (hv : IsEstimationPenalty ℓv) (ha : IsArrivalCost f h ℓw ℓv (h ∘ x) Γ Z V p)
    (opt : IsMovingHorizonEstimate f h ℓw ℓv (h ∘ x) Z N z w V p) :
    Tendsto (fun T => ‖p T - x T‖) atTop (𝓝 0) := by
  obtain ⟨a, u, R, hr, hb, hu, hy, hp, hd⟩ := moving_path hn hx hw hv ha opt
  apply terminal_convergence hi (x := x) (by simpa using hx) p hr
  intro k
  let v (t : ℕ) := (u t, a (t+1) - f (a t) (u t))
  have hlim : Tendsto v atTop (𝓝 0) := hu.prodMk_nhds hd
  refine ⟨fun t i => a (t+i), fun t i => v (t+i), ?_, hb,
    fun i _ => hlim.comp (tendsto_add_atTop_nat i),
    fun i _ => hy.comp (tendsto_add_atTop_nat i), hp.comp (tendsto_add_atTop_nat k)⟩
  intro t i
  simp [v, ← Nat.add_assoc]

private theorem map_close {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} (hc : UniformContinuous g) {a b : ℕ → E}
    (hd : Tendsto (fun i => a i - b i) atTop (𝓝 0)) :
    Tendsto (fun i => g (a i) - g (b i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  filter_upwards [Metric.tendsto_nhds.mp hd δ hδ] with i hi
  rw [dist_zero_right, ← dist_eq_norm] at hi ⊢
  exact hle hi

-- The one-step i-IOSS estimate already controls the change in dynamics when
-- the state and output differences vanish and the input is shared.
private theorem step_close (hi : IsIIOSS f h) {a b : ℕ → X} (u : ℕ → W)
    (hab : Tendsto (fun t => a t - b t) atTop (𝓝 0))
    (hy : Tendsto (fun t => h (a t) - h (b t)) atTop (𝓝 0)) :
    Tendsto (fun t => f (a t) (u t) - f (b t) (u t)) atTop (𝓝 0) := by
  obtain ⟨β, γw, γy, hβ, hw, hv, hest⟩ := hi
  let sol (t : ℕ) (q : X) :=
    discreteFlow (fun r (_ : Unit) d => f r d) q (fun _ => ()) (fun _ => u t)
  have ht : Tendsto (fun t => ‖a t - b t‖) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mp hab,
      Eventually.of_forall fun _ => norm_nonneg _⟩
  have hb := ((hβ.classK (1 : ℕ) (by simp)).continuousOn 0 (by simp)).tendsto.comp ht
  have hu := small_history (k := 1) hw (fun t _ => u t - u t) (by simp)
  have ho := small_history (k := 1) hv
    (fun t i => h (sol t (a t) i) - h (sol t (b t) i)) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      exact hy)
  have hlim := (hb.add hu).add ho
  simp only [hβ.zero_eq _ (by simp : (0 : ℝ) ≤ (1 : ℕ)), add_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => hest (sol t (a t)) (sol t (b t))
    (fun _ => u t) (fun _ => u t) (fun _ => rfl) (fun _ => rfl) 1) hlim

/-- Ordinary i-IOSS suffices for a uniformly continuous output map.
On each fixed comparison interval an exact trajectory started at the first
window estimate shadows the sequence of first estimates. Its terminal point
therefore approaches the estimate reported at the end of that interval. -/
theorem movingHorizon_convergence (hn : 1 ≤ N) (hi : IsIIOSS f h)
    (hh : UniformContinuous h)
    (hx : ∀ t, x (t+1) = f (x t) 0) (hw : IsEstimationPenalty ℓw)
    (hv : IsEstimationPenalty ℓv) (ha : IsArrivalCost f h ℓw ℓv (h ∘ x) Γ Z V p)
    (opt : IsMovingHorizonEstimate f h ℓw ℓv (h ∘ x) Z N z w V p) :
    Tendsto (fun T => ‖p T - x T‖) atTop (𝓝 0) := by
  obtain ⟨a, u, R, hr, hb, hu, hy, hp, hd⟩ := moving_path hn hx hw hv ha opt
  let b (t : ℕ) := discreteFlow (fun q (_ : Unit) d => f q d) (a t)
    (fun _ => ()) (fun i => u (t+i))
  have hstep (t i : ℕ) : b t (i+1) = f (b t i) (u (t+i)) := rfl
  have hclose (i : ℕ) : Tendsto (fun t => a (t+i) - b t i) atTop (𝓝 0) := by
    induction i with
    | zero =>
      change Tendsto (fun t => a t - a t) atTop (𝓝 0)
      simp
    | succ i ih =>
      have hc := step_close hi (a := fun t => a (t+i)) (b := fun t => b t i)
        (fun t => u (t+i)) ih (map_close hh ih)
      simpa only [Function.comp_def, sub_add_sub_cancel,
        add_zero, hstep, ← Nat.add_assoc] using
        (hd.comp (tendsto_add_atTop_nat i)).add hc
  apply terminal_convergence hi hx p hr
  intro k
  refine ⟨b, fun t i => u (t+i), hstep, hb,
    fun i _ => hu.comp (tendsto_add_atTop_nat i), fun i _ => ?_, ?_⟩
  · have hv' := map_close hh (a := fun t => a (t+i)) (b := fun t => b t i) (hclose i)
    simpa only [Function.comp_def, sub_add_sub_cancel, add_zero] using
      (hy.comp (tendsto_add_atTop_nat i)).add hv'
  · simpa only [Function.comp_def, sub_sub_sub_cancel_left, sub_zero] using
      (hp.comp (tendsto_add_atTop_nat k)).sub (hclose k)

end MovingHorizon

section DiscontinuousOutput

-- The jump map vanishes after two iterations. At the first step its difference
-- is the sum of the initial difference and the output difference.
private def jump (a : ℝ) : ℝ := if 1 < a then 1 else 0

private theorem jump_twice (a : ℝ) : jump (jump a) = 0 := by
  unfold jump
  split <;> norm_num

private theorem jump_iioss :
    IsIIOSS (fun a (_ : ℝ) => jump a) (fun a => jump a - a) := by
  have hid := (isClassKInf_linear (show (0 : ℝ) < 1 from one_pos)).toIsClassK
  refine ⟨_, _, _, isClassKL_exp (Real.exp_pos 1) one_pos, hid, hid, ?_⟩
  intro x z w u hx hz k
  simp only [one_mul]
  have hw : 0 ≤ historyNorm (fun i => w i - u i) k := norm_nonneg _
  have hy : 0 ≤ historyNorm (fun i => jump (x i) - x i - (jump (z i) - z i)) k :=
    norm_nonneg _
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact ((le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by norm_num))).trans
      (le_add_of_nonneg_right hw)).trans (le_add_of_nonneg_right hy)
  | succ k =>
    cases k with
    | zero =>
      have hβ : Real.exp 1 * ‖x 0 - z 0‖ * Real.exp (-1 * ((1 : ℕ) : ℝ)) =
          ‖x 0 - z 0‖ := by
        rw [Nat.cast_one, mul_one, mul_right_comm, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
      rw [hβ, hx, hz]
      have he : jump (x 0) - jump (z 0) =
          (x 0 - z 0) + (jump (x 0) - x 0 - (jump (z 0) - z 0)) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (le_add_of_nonneg_right hw)
        (le_history (fun i => jump (x i) - x i - (jump (z i) - z i)) Nat.zero_lt_one))
    | succ j =>
      simp only [hx, hz, jump_twice, sub_self, norm_zero]
      exact add_nonneg (add_nonneg (by positivity) hw) hy

/-- With a discontinuous output, ordinary i-IOSS and both arrival inequalities
alone permit persistent error. For a one-step horizon the true state stays at
zero, while every selected terminal estimate is one. The stage costs are
squares and the approximation obeys one-step dissipation at every state. -/
theorem discontinuous_output_counterexample :
    ∃ (f : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (Z : ℕ → ℝ → ℝ) (V : ℕ → ℝ)
      (z : ℕ → ℕ → ℝ), f 0 0 = 0 ∧ h 0 = 0 ∧ IsIIOSS f h ∧
      IsArrivalCost f h (fun u => u ^ 2) (fun v => v ^ 2) 0 (Z 0) Z V (fun _ => 1) ∧
      IsMovingHorizonEstimate f h (fun u => u ^ 2) (fun v => v ^ 2) 0 Z 1 z 0 V
        (fun _ => 1) := by
  let V (t : ℕ) := (1 - (1/2 : ℝ)^t) / 2
  let δ (t : ℕ) := V (t+1) - V t
  have hv (t : ℕ) : 0 ≤ V t ∧ V t ≤ 1/2 := by
    have h₁ : (1/2 : ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ : 0 < (1/2 : ℝ)^t := by positivity
    unfold V
    constructor <;> linarith
  have hd (t : ℕ) : 0 < δ t ∧ δ t ≤ 1/2 := by
    refine ⟨?_, sub_le_self _ (hv t).1 |>.trans (hv (t+1)).2⟩
    unfold δ V
    rw [pow_succ]
    linarith only [show 0 < (1/2 : ℝ)^t by positivity]
  let h (a : ℝ) := jump a - a
  let B (t : ℕ) (a : ℝ) := if 1 < a then V (t+1) else 1
  let Z (t : ℕ) (a : ℝ) := max (V t + (1/2) * ‖a - 1‖) (B t a - (h a)^2)
  have hz₀ (t : ℕ) : Z t 0 = 1 := by
    simp [Z, B, h, jump, not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1),
      max_eq_right (show V t + 2⁻¹ ≤ 1 by linarith [(hv t).2])]
  have hz₁ (t : ℕ) : Z t 1 = V t := by
    simp [Z, B, h, jump, max_eq_left (hv t).1]
  have hb (t : ℕ) (a : ℝ) : Z (t+1) (jump a) = B t a := by
    unfold jump B
    split
    · exact hz₁ _
    · exact hz₀ _
  have hl (t : ℕ) (a u : ℝ) : B t a ≤ Z t a + (u^2 + (0 - h a)^2) := by
    rw [zero_sub, neg_sq]
    have hm : B t a - (h a)^2 ≤ Z t a := le_max_right _ _
    linarith only [hm, sq_nonneg u]
  let z (t i : ℕ) := if i = t then 1 + δ t else if i = t+1 then (1 : ℝ) else 0
  have hj (t : ℕ) : jump (1 + δ t) = 1 := ite_eq_left (lt_add_of_pos_right _ (hd t).1)
  have he (t : ℕ) : Z t (1 + δ t) + (h (1 + δ t))^2 = V (t+1) := by
    have hi : V t + (1/2) * ‖1 + δ t - 1‖ ≤ B t (1 + δ t) - h (1 + δ t)^2 := by
      rw [add_sub_cancel_left, Real.norm_of_nonneg (hd t).1.le,
        show B t (1 + δ t) = V (t+1) from ite_eq_left (lt_add_of_pos_right _ (hd t).1)]
      unfold h
      rw [hj]
      nlinarith only [(hd t).1, (hd t).2, show δ t = V (t+1) - V t from rfl]
    unfold Z
    rw [max_eq_right hi, sub_add_cancel]
    exact ite_eq_left (lt_add_of_pos_right _ (hd t).1)
  refine ⟨fun a _ => jump a, h, Z, V, z, by simp [jump], by simp [h, jump],
    jump_iioss, ⟨fun _ => le_rfl, ?_, fun t => (hv t).1, _,
      isClassKInf_linear (show (0 : ℝ) < 1/2 by norm_num), fun _ _ => le_max_left _ _⟩,
    fun t => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro t a u
    rw [hb]
    exact hl _ _ _
  · intro i hi
    by_cases hit : i = t
    · subst i
      simp [z, hj]
    by_cases hit' : i = t+1
    · subst i
      simp [z, jump, show t+1+1 ≠ t by omega]
    simp [z, hit, hit', show i+1 ≠ t by omega, jump]
  · intro a u _
    have hm : V (t+1) ≤ B t (a t) := by
      unfold B
      split
      · exact le_rfl
      · linarith [(hv (t+1)).2]
    simpa [estimationCost, estimationStage, z, he] using hm.trans (hl t (a t) (u t))
  · simpa [estimationCost, estimationStage, z] using (he t).symm
  · simp [z]

end DiscontinuousOutput

end Estimates

end

end ControlPaperLib.Estimation
