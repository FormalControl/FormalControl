import ControlPaperLib.Stability.LyapunovAndISS
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Control Lyapunov functions and Sontag's universal feedback

The coefficients of the Lie derivative are computed in coordinates. The state and input
spaces carry the Pi norm, while the denominator in the feedback is a squared Euclidean norm.
-/

set_option autoImplicit false

namespace ControlPaperLib.Stability

open ControlPaperLib.Foundations Set Filter
open scoped Matrix Topology

noncomputable section

local notation "Vec" n:max => (Fin n → ℝ)

variable {n m : ℕ}

/-- Coordinates of a differential in the dual of the standard basis. -/
def clfGradient (DV : Vec n → Vec n →L[ℝ] ℝ) (x : Vec n) : Vec n :=
  fun i => DV x (Pi.single i 1)

theorem clfGradient_dotProduct (DV : Vec n → Vec n →L[ℝ] ℝ) (x v : Vec n) :
    clfGradient DV x ⬝ᵥ v = DV x v := by
  have hv : ∑ i, v i • (Pi.single i 1 : Vec n) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv => rhs; rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, clfGradient, mul_comm]

def clfDrift (DV : Vec n → Vec n →L[ℝ] ℝ) (f : Vec n → Vec n) (x : Vec n) : ℝ :=
  DV x (f x)

def clfControl (DV : Vec n → Vec n →L[ℝ] ℝ) (g : Vec n → Matrix (Fin n) (Fin m) ℝ)
    (x : Vec n) : Vec m :=
  (g x)ᵀ *ᵥ clfGradient DV x

variable {V : Vec n → ℝ} {DV : Vec n → Vec n →L[ℝ] ℝ}
  {f : Vec n → Vec n} {g : Vec n → Matrix (Fin n) (Fin m) ℝ}

theorem clf_lie_derivative (x : Vec n) (u : Vec m) :
    DV x (f x + g x *ᵥ u) = clfDrift DV f x + clfControl DV g x ⬝ᵥ u := by
  rw [map_add, clfDrift, clfControl, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    clfGradient_dotProduct]

/-- Positive definiteness and Artstein's strict decrease condition. Compactness of
sublevel sets is required separately for the global convergence theorem. -/
structure IsCLF (V : Vec n → ℝ) (DV : Vec n → Vec n →L[ℝ] ℝ)
    (f : Vec n → Vec n) (g : Vec n → Matrix (Fin n) (Fin m) ℝ) : Prop where
  deriv : ∀ x, HasFDerivAt V (DV x) x
  zero : V 0 = 0
  pos : ∀ x ≠ 0, 0 < V x
  artstein : ∀ x ≠ 0, clfControl DV g x = 0 → clfDrift DV f x < 0

theorem IsCLF.deriv_zero (h : IsCLF V DV f g) : DV 0 = 0 := by
  have hmin : IsLocalMin V 0 := Eventually.of_forall fun x => by
    by_cases hx : x = 0
    · exact le_of_eq (congrArg V hx.symm)
    · exact h.zero.le.trans (h.pos x hx).le
  exact hmin.hasFDerivAt_eq_zero (h.deriv 0)

variable {a : Vec n → ℝ} {b : Vec n → Vec m}

def sontagGain (a bSq : ℝ) : ℝ :=
  if bSq = 0 then 0 else (a + Real.sqrt (a ^ 2 + bSq ^ 2)) / bSq

def sontagFeedback (a : Vec n → ℝ) (b : Vec n → Vec m) (x : Vec n) : Vec m :=
  -(sontagGain (a x) (b x ⬝ᵥ b x)) • b x

/-- Exact dissipation, including points where every control has the same Lie derivative. -/
theorem sontagFeedback_strict_descent (h : ∀ x ≠ 0, b x = 0 → a x < 0)
    (x : Vec n) (hx : x ≠ 0) :
    a x + b x ⬝ᵥ sontagFeedback a b x =
      (if b x = 0 then a x else -Real.sqrt (a x ^ 2 + (b x ⬝ᵥ b x) ^ 2)) ∧
    a x + b x ⬝ᵥ sontagFeedback a b x < 0 := by
  classical
  by_cases hb : b x = 0
  · simp [hb, h x hx hb]
  have hβ := dotProduct_self_eq_zero.not.mpr hb
  rw [ite_eq_right hb, sontagFeedback, dotProduct_smul, smul_eq_mul, sontagGain, ite_eq_right hβ,
    neg_mul, div_mul_cancel₀ _ hβ, ← sub_eq_add_neg, sub_add_cancel_left]
  exact ⟨rfl, neg_lt_zero.mpr (Real.sqrt_pos_of_pos
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hβ)))⟩

/-- Artstein's condition is equivalent to pointwise feasibility of strict descent. -/
theorem isCLF_iff_exists_descent :
    (∀ x ≠ 0, b x = 0 → a x < 0) ↔
    (∀ x ≠ 0, ∃ u : Vec m, a x + b x ⬝ᵥ u < 0) := by
  constructor
  · exact fun h x hx => ⟨_, (sontagFeedback_strict_descent h x hx).2⟩
  · intro h x hx hb
    obtain ⟨u, hu⟩ := h x hx
    simpa [hb] using hu

theorem isCLF_iff_exists_control (hd : ∀ x, HasFDerivAt V (DV x) x)
    (h₀ : V 0 = 0) (hp : ∀ x ≠ 0, 0 < V x) :
    IsCLF V DV f g ↔ ∀ x ≠ 0, ∃ u : Vec m, DV x (f x + g x *ᵥ u) < 0 := by
  simp_rw [clf_lie_derivative]
  rw [← isCLF_iff_exists_descent]
  exact ⟨IsCLF.artstein, fun h => ⟨hd, h₀, hp, h⟩⟩

private theorem radical_gt {r β : ℝ} (h : β = 0 → r < 0) :
    r < Real.sqrt (r ^ 2 + β ^ 2) := by
  rcases lt_or_ge r 0 with hr | hr
  · exact hr.trans_le (Real.sqrt_nonneg _)
  exact (Real.lt_sqrt hr).mpr (lt_add_of_pos_right _
    (sq_pos_of_ne_zero fun he => hr.not_gt (h he)))

/-- Rationalization gives one smooth expression on the whole Artstein domain. -/
theorem sontagGain_eq_div (r β : ℝ) :
    sontagGain r β = β / (Real.sqrt (r ^ 2 + β ^ 2) - r) := by
  by_cases hβ : β = 0
  · simp [hβ, sontagGain]
  have hd := (sub_pos.mpr (radical_gt (r := r) (fun he => (hβ he).elim))).ne'
  rw [sontagGain, ite_eq_right hβ, div_eq_div_iff hβ hd]
  nlinarith only [Real.sq_sqrt (add_nonneg (sq_nonneg r) (sq_nonneg β))]

private def feedbackMap (p : ℝ × Vec m) : Vec m :=
  -(sontagGain p.1 (p.2 ⬝ᵥ p.2)) • p.2

private theorem feedbackMap_smooth {p : ℝ × Vec m} (h : p.2 = 0 → p.1 < 0)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k feedbackMap p := by
  let β : ℝ × Vec m → ℝ := fun q => q.2 ⬝ᵥ q.2
  have hβ : ContDiffAt ℝ k β p := by
    unfold β dotProduct
    apply ContDiffAt.sum
    intro i _
    have hi : ContDiffAt ℝ k (fun q : ℝ × Vec m => q.2 i) p :=
      (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).contDiffAt.comp p contDiffAt_snd
    exact hi.mul hi
  have hr : ContDiffAt ℝ k Prod.fst p := contDiffAt_fst
  have hgt := radical_gt (β := β p) (r := p.1) (fun he => h (dotProduct_self_eq_zero.mp he))
  have hpos : 0 < p.1 ^ 2 + β p ^ 2 := by
    by_cases he : β p = 0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
        (h (dotProduct_self_eq_zero.mp he)).ne) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero he)
  have hs := ((hr.pow 2).add (hβ.pow 2)).sqrt hpos.ne'
  unfold feedbackMap
  simp_rw [sontagGain_eq_div]
  exact (hβ.div (hs.sub hr) (sub_pos.mpr hgt).ne').neg.smul contDiffAt_snd

theorem sontagFeedback_contDiffOn_compl_zero {k : WithTop ℕ∞}
    (h : ∀ x ≠ 0, b x = 0 → a x < 0) (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) :
    ContDiffOn ℝ k (sontagFeedback a b) {0}ᶜ := by
  intro x hx
  have hs := feedbackMap_smooth (k := k) (p := (a x, b x)) (h x hx)
  exact (hs.comp x (ha.contDiffAt.prodMk hb.contDiffAt)).contDiffWithinAt

theorem sontagFeedback_continuousOn_compl_zero (h : ∀ x ≠ 0, b x = 0 → a x < 0)
    (ha : Continuous a) (hb : Continuous b) :
    ContinuousOn (sontagFeedback a b) {0}ᶜ := by
  intro x hx
  have hs := feedbackMap_smooth (k := 1) (p := (a x, b x)) (h x hx)
  exact (hs.continuousAt.comp (x := x) (ha.continuousAt.prodMk hb.continuousAt)).continuousWithinAt

theorem sontagFeedback_locallyLipschitzOn_compl_zero (h : ∀ x ≠ 0, b x = 0 → a x < 0)
    (ha : LocallyLipschitz a) (hb : LocallyLipschitz b) :
    LocallyLipschitzOn {0}ᶜ (sontagFeedback a b) := by
  intro x hx
  let j := fun y => (a y, b y)
  have hj : LocallyLipschitz j := ha.prodMk hb
  obtain ⟨K, s, hs, hK⟩ := hj x
  obtain ⟨L, t, ht, hL⟩ :=
    (feedbackMap_smooth (k := 1) (p := j x) (h x hx)).exists_lipschitzOnWith
  refine ⟨L * K, s ∩ j ⁻¹' t, mem_nhdsWithin_of_mem_nhds
    (inter_mem hs (hj.continuous.continuousAt.preimage_mem_nhds ht)), ?_⟩
  change LipschitzOnWith (L * K) (feedbackMap ∘ j) (s ∩ j ⁻¹' t)
  exact hL.comp (hK.mono (inter_subset_left (t := j ⁻¹' t))) (fun _ hy => hy.2)

/-- Coordinatewise matrix norm on the input field, matching the Pi norm on states. -/
theorem IsCLF.sontagFeedback_locallyLipschitzOn (h : IsCLF V DV f g)
    (hgrad : LocallyLipschitz (clfGradient DV)) (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz (fun x i j => g x i j)) :
    LocallyLipschitzOn {0}ᶜ (sontagFeedback (clfDrift DV f) (clfControl DV g)) := by
  apply sontagFeedback_locallyLipschitzOn_compl_zero h.artstein
  · have hd : ContDiff ℝ 1 (fun p : Vec n × Vec n => p.1 ⬝ᵥ p.2) := by
      unfold dotProduct
      apply ContDiff.sum
      intro i _
      have hi := contDiff_apply ℝ (n := 1) (fun _ : Fin n => ℝ) i
      exact (hi.comp contDiff_fst).mul (hi.comp contDiff_snd)
    have heq : clfDrift DV f = fun x => clfGradient DV x ⬝ᵥ f x :=
      funext fun x => (clfGradient_dotProduct DV x (f x)).symm
    rw [heq]
    have hl := hd.locallyLipschitz.comp (hgrad.prodMk hf)
    simpa only [Function.comp_def] using hl
  · have hd : ContDiff ℝ 1 (fun p : (Fin n → Vec m) × Vec n =>
        fun j => ∑ i, p.1 i j * p.2 i) := by
      apply contDiff_pi.mpr
      intro j
      apply ContDiff.sum
      intro i _
      have hi := contDiff_apply ℝ (n := 1) (fun _ : Fin n => Vec m) i
      have hj := contDiff_apply ℝ (n := 1) (fun _ : Fin m => ℝ) j
      have hv := contDiff_apply ℝ (n := 1) (fun _ : Fin n => ℝ) i
      exact (hj.comp (hi.comp contDiff_fst)).mul (hv.comp contDiff_snd)
    have hl := hd.locallyLipschitz.comp (hg.prodMk hgrad)
    simp only [Function.comp_def] at hl
    change LocallyLipschitz (fun x j => ∑ i, g x i j * clfGradient DV x i)
    exact hl

/-- Arbitrarily small strict descent controls exist sufficiently close to the origin. -/
def SmallControlProperty (a : Vec n → ℝ) (b : Vec n → Vec m) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
    ∃ u : Vec m, ‖u‖ < ε ∧ a x + b x ⬝ᵥ u < 0

/-- Given a strict Lyapunov function for a feedback, it is a CLF with small controls
if the feedback is continuous and vanishes at zero. The strict Lyapunov function
is an input to this implication, as in an application of a converse Lyapunov theorem. -/
theorem isCLF_and_scp_of_strict_feedback {k : Vec n → Vec m}
    (hk : ContinuousAt k 0) (hk₀ : k 0 = 0)
    (hd : ∀ x, HasFDerivAt V (DV x) x) (h₀ : V 0 = 0) (hp : ∀ x ≠ 0, 0 < V x)
    (hdec : ∀ x ≠ 0, DV x (f x + g x *ᵥ k x) < 0) :
    IsCLF V DV f g ∧ SmallControlProperty (clfDrift DV f) (clfControl DV g) := by
  refine ⟨(isCLF_iff_exists_control hd h₀ hp).mpr (fun x hx => ⟨k x, hdec x hx⟩), ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hk ε hε
  refine ⟨δ, hδ, fun x hx he => ⟨k x, ?_, ?_⟩⟩
  · simpa [hk₀] using hsmall (show dist x 0 < δ by simpa using he)
  · rw [← clf_lie_derivative]
    exact hdec x (norm_pos_iff.mp hx)

private theorem norm_sq_le_dot (v : Vec m) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply (Real.le_sqrt (norm_nonneg v) hn).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem abs_dot_le (v u : Vec m) :
    |v ⬝ᵥ u| ≤ m * ‖v‖ * ‖u‖ := by
  calc
    _ ≤ ∑ i, |v i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, ‖v‖ * ‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm u i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- A pointwise estimate in the Pi norm, uniform over all feasible competitors. -/
theorem norm_sontagFeedback_le {x : Vec n} {u : Vec m} (hu : a x + b x ⬝ᵥ u < 0) :
    ‖sontagFeedback a b x‖ ≤ 2 * m * ‖u‖ + ‖b x‖ := by
  by_cases hb : b x = 0
  · simp only [sontagFeedback, hb, smul_zero, norm_zero]
    positivity
  let β := b x ⬝ᵥ b x
  have hβ : 0 < β := (sq_pos_of_pos (norm_pos_iff.mpr hb)).trans_le (norm_sq_le_dot _)
  have hnum : 0 ≤ a x + Real.sqrt (a x ^ 2 + β ^ 2) := by
    have h := Real.abs_le_sqrt (le_add_of_nonneg_right (a := a x ^ 2) (sq_nonneg β))
    linarith only [(neg_le_abs (a x)).trans h]
  have hs : Real.sqrt (a x ^ 2 + β ^ 2) ≤ |a x| + β := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [sq_abs (a x), mul_nonneg (abs_nonneg (a x)) hβ.le]⟩
  have ha : a x + |a x| ≤ 2 * |b x ⬝ᵥ u| := by
    rcases le_total (a x) 0 with hn | hp
    · rw [abs_of_nonpos hn]
      linarith only [abs_nonneg (b x ⬝ᵥ u)]
    · rw [abs_of_nonneg hp]
      linarith only [hu, neg_le_abs (b x ⬝ᵥ u)]
  rw [sontagFeedback, norm_smul, norm_neg, Real.norm_eq_abs, sontagGain, ite_eq_right hβ.ne',
    abs_of_nonneg (div_nonneg hnum hβ.le), div_mul_eq_mul_div, div_le_iff₀ hβ]
  calc
    _ ≤ (2 * (m * ‖b x‖ * ‖u‖) + β) * ‖b x‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [ha, hs, abs_dot_le (b x) u]) (norm_nonneg _)
    _ = 2 * m * ‖u‖ * ‖b x‖ ^ 2 + ‖b x‖ * β := by ring
    _ ≤ 2 * m * ‖u‖ * β + ‖b x‖ * β :=
      add_le_add_left (mul_le_mul_of_nonneg_left (norm_sq_le_dot _) (by positivity)) _
    _ = _ := (add_mul _ _ _).symm

/-- The drift coefficient needs no regularity at zero for this implication. -/
theorem sontagFeedback_continuousAt_zero_of_scp (hscp : SmallControlProperty a b)
    (hb : ContinuousAt b 0) (hb₀ : b 0 = 0) :
    sontagFeedback a b 0 = 0 ∧ ContinuousAt (sontagFeedback a b) 0 := by
  have hzero : sontagFeedback a b 0 = 0 := by simp [sontagFeedback, hb₀]
  refine ⟨hzero, Metric.continuousAt_iff.mpr ?_⟩
  intro ε hε
  let η := ε / (2 * m + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hsmall⟩ := hscp η hη
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.mp hb η hη
  refine ⟨min δ ρ, lt_min hδ hρ, fun x hx => ?_⟩
  rw [hzero, dist_zero_right]
  by_cases hz : x = 0
  · simpa [hz, hzero] using hε
  obtain ⟨hd, hr⟩ := lt_min_iff.mp hx
  obtain ⟨u, hu, hdesc⟩ := hsmall x (norm_pos_iff.mpr hz) (by simpa using hd)
  have hbx : ‖b x‖ < η := by simpa [hb₀] using hnear hr
  calc
    _ ≤ _ := norm_sontagFeedback_le hdesc
    _ < 2 * m * η + η := add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hu.le (by positivity)) hbx
    _ = (2 * m + 1) * η := by ring
    _ = ε := mul_div_cancel₀ _ (by positivity : (2 * (m : ℝ) + 1) ≠ 0)

theorem sontagFeedback_continuousAt_zero_iff_scp (h : ∀ x ≠ 0, b x = 0 → a x < 0)
    (hb : ContinuousAt b 0) (hb₀ : b 0 = 0) :
    ContinuousAt (sontagFeedback a b) 0 ↔ SmallControlProperty a b := by
  refine ⟨?_, fun hs => (sontagFeedback_continuousAt_zero_of_scp hs hb hb₀).2⟩
  intro hc ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun x hx hd => ⟨sontagFeedback a b x, ?_,
    (sontagFeedback_strict_descent h x (norm_pos_iff.mp hx)).2⟩⟩
  have hzero : sontagFeedback a b 0 = 0 := by simp [sontagFeedback, hb₀]
  simpa [hzero] using hsmall (show dist x 0 < δ by simpa using hd)

theorem sontagFeedback_continuous (h : ∀ x ≠ 0, b x = 0 → a x < 0)
    (ha : Continuous a) (hb : Continuous b) (hb₀ : b 0 = 0) (hscp : SmallControlProperty a b) :
    Continuous (sontagFeedback a b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact (sontagFeedback_continuousAt_zero_of_scp hscp hb.continuousAt hb₀).2
  exact (sontagFeedback_continuousOn_compl_zero h ha hb).continuousAt
    (isOpen_compl_singleton.mem_nhds hx)

/-- The autonomous vector field obtained by substituting Sontag's feedback. -/
def sontagClosedLoop (DV : Vec n → Vec n →L[ℝ] ℝ) (f : Vec n → Vec n)
    (g : Vec n → Matrix (Fin n) (Fin m) ℝ) (x : Vec n) : Vec n :=
  f x + g x *ᵥ sontagFeedback (clfDrift DV f) (clfControl DV g) x

theorem IsCLF.coefficients_zero (h : IsCLF V DV f g) :
    clfDrift DV f 0 = 0 ∧ clfControl DV g 0 = 0 := by
  have hz : clfGradient DV 0 = 0 := by
    ext i
    simp [clfGradient, h.deriv_zero]
  simp [clfDrift, clfControl, hz, h.deriv_zero]

theorem IsCLF.sontagClosedLoop_zero (h : IsCLF V DV f g) (hf : f 0 = 0) :
    sontagClosedLoop DV f g 0 = 0 := by
  simp [sontagClosedLoop, sontagFeedback, h.coefficients_zero.2, hf]

/-- The same radical describes the dissipation even when the input coefficient vanishes. -/
theorem IsCLF.sontag_dissipation (h : IsCLF V DV f g) (x : Vec n) :
    DV x (sontagClosedLoop DV f g x) =
      -Real.sqrt (clfDrift DV f x ^ 2 + (clfControl DV g x ⬝ᵥ clfControl DV g x) ^ 2) := by
  rw [sontagClosedLoop, clf_lie_derivative]
  by_cases hx : x = 0
  · simp [hx, h.coefficients_zero.1, h.coefficients_zero.2]
  rw [(sontagFeedback_strict_descent h.artstein x hx).1]
  split
  · next he => simp [he, Real.sqrt_sq_eq_abs, abs_of_neg (h.artstein x hx he)]
  · rfl

private theorem small_sublevel {ε : ℝ} (hε : 0 < ε) (h : IsCLF V DV f g)
    (hc : IsCompact {z | V z ≤ 1}) :
    ∃ c > 0, ∀ z, V z < c → ‖z‖ < ε := by
  let K := {z | V z ≤ 1} ∩ {z : Vec n | ε ≤ ‖z‖}
  have hK : IsCompact K := hc.inter_right (isClosed_le continuous_const continuous_norm)
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun z => (h.deriv z).continuousAt
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hVc.continuousOn
    have hp : 0 < V z := h.pos z (norm_pos_iff.mp (hε.trans_le hz.2))
    exact ⟨V z, hp, fun y hy => lt_of_not_ge fun he =>
      hy.not_ge (isMinOn_iff.mp hmin y ⟨hy.le.trans hz.1, he⟩)⟩
  · exact ⟨1, one_pos, fun y hy => lt_of_not_ge fun he => hne ⟨y, hy.le, he⟩⟩

/-- Stability and convergence for every forward solution. No existence or uniqueness
of forward solutions is assumed in the stability assertion or deduced here. -/
theorem sontagFeedback_closedLoop_asymptotic_stability (h : IsCLF V DV f g)
    (ha : Continuous (clfDrift DV f)) (hb : Continuous (clfControl DV g))
    (hc : ∀ c : ℝ, IsCompact {z | V z ≤ c}) :
    IsLyapunovStable (sontagClosedLoop DV f g) ∧
    ∀ (x₀ : Vec n) (x : ℝ → Vec n), IsForwardSolutionIci (sontagClosedLoop DV f g) x₀ x →
      Tendsto (fun t => V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  let w := fun z => Real.sqrt (clfDrift DV f z ^ 2 +
    (clfControl DV g z ⬝ᵥ clfControl DV g z) ^ 2)
  have hflow (z : Vec n) : DV z (sontagClosedLoop DV f g z) ≤ -w z :=
    (h.sontag_dissipation z).le
  constructor
  · intro ε hε
    obtain ⟨c, hcp, hsmall⟩ := small_sublevel hε h (hc 1)
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (h.deriv 0).continuousAt c hcp
    refine ⟨δ, hδ, fun x₀ x hx₀ hx t ht => hsmall _ ?_⟩
    have hinit : V x₀ < c := by
      have hbound : |V x₀| < c := by
        simpa [Real.dist_eq, h.zero] using hnear (show dist x₀ 0 < δ by simpa using hx₀)
      exact (le_abs_self _).trans_lt hbound
    have hdec := exp_decay_on_Ici (V := fun s => V (x s)) (k := 0)
      (fun s hs => (h.deriv _).comp_hasDerivWithinAt s (hx.2 s hs))
      (fun s _ => (hflow _).trans (by rw [zero_mul]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)))
      t ht
    exact lt_of_le_of_lt (by simpa [hx.1] using hdec) hinit
  · have hdot : Continuous (fun z => clfControl DV g z ⬝ᵥ clfControl DV g z) := by
      unfold dotProduct
      apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp hb).mul ((continuous_apply i).comp hb)
    have hwc : Continuous w := ((ha.pow 2).add (hdot.pow 2)).sqrt
    have hw₀ : w 0 = 0 := by simp [w, h.coefficients_zero.1, h.coefficients_zero.2]
    have hw (z : Vec n) (hz : z ≠ 0) : 0 < w z := by
      have hd := (sontagFeedback_strict_descent h.artstein z hz).2
      rw [← clf_lie_derivative] at hd
      exact neg_lt_zero.mp ((h.sontag_dissipation z).symm.trans_lt hd)
    exact fun x₀ x hx => lyapunov_asymptotic_convergence_of_strict_descent
      h.deriv h.zero h.pos hwc hw₀ hw (hc (V x₀)) hflow hx

end

end ControlPaperLib.Stability
