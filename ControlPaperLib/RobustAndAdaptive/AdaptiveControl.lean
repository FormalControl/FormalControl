import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Foundations.GronwallAndComparison
import ControlPaperLib.Stability.BarbalatLemma
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Model-reference adaptive control and excitation on finite windows

The tracking and adaptation laws use the parameter error (estimate minus ideal
parameter). The identifier and the coupled tracking system have different
convergence hypotheses. All derivatives are taken on the forward half-line.
-/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open Matrix Filter Set MeasureTheory
open scoped Topology
open ControlPaperLib.Foundations ControlPaperLib.Stability

noncomputable section

variable {n m p : ℕ}

private def energy (v : Fin n → ℝ) : ℝ := v ⬝ᵥ v

private theorem energy_eq (v : Fin n → ℝ) : energy v = ∑ i, (v i)^2 := by
  simp only [energy, dotProduct, sq]

private theorem energy_nn (v : Fin n → ℝ) : 0 ≤ energy v :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (v i)

private theorem young (v w : Fin n → ℝ) :
    2 * (v ⬝ᵥ w) ≤ energy v + energy w := by
  have h := energy_nn (v - w)
  simp only [energy, sub_dotProduct, dotProduct_sub, dotProduct_comm w v] at h ⊢
  linarith

private theorem energy_add (v w : Fin n → ℝ) :
    energy (v + w) ≤ 2 * energy v + 2 * energy w := by
  have h := young v w
  simp only [energy, add_dotProduct, dotProduct_add, dotProduct_comm w v] at h ⊢
  linarith

private def frobSq (M : Matrix (Fin m) (Fin p) ℝ) : ℝ := ∑ i, ∑ j, (M i j)^2

private theorem frob_nn (M : Matrix (Fin m) (Fin p) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frob_transpose (M : Matrix (Fin m) (Fin p) ℝ) :
    frobSq Mᵀ = frobSq M := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

private theorem energy_mulVec (M : Matrix (Fin m) (Fin p) ℝ) (v : Fin p → ℝ) :
    energy (M *ᵥ v) ≤ frobSq M * energy v := by
  rw [energy_eq, energy_eq, frobSq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v

private theorem energy_neg_smul (γ : ℝ) (v : Fin p → ℝ) :
    energy (-(γ • v)) = γ^2 * energy v := by
  simp only [energy, neg_dotProduct, dotProduct_neg, mul_neg, neg_neg, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, sq, mul_assoc]

private theorem deriv_dot {x y : ℝ → Fin n → ℝ} {dx dy : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x dx (Ici 0) t) (hy : HasDerivWithinAt y dy (Ici 0) t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ y s) (dx ⬝ᵥ y t + x t ⬝ᵥ dy) (Ici 0) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_pi.mp hx i).mul (hasDerivWithinAt_pi.mp hy i)

private theorem deriv_energy {x : ℝ → Fin n → ℝ} {dx : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x dx (Ici 0) t) :
    HasDerivWithinAt (fun s => energy (x s)) (2 * (x t ⬝ᵥ dx)) (Ici 0) t := by
  rw [two_mul, ← dotProduct_comm dx (x t)] -- both terms agree by symmetry
  simpa only [energy, dotProduct_comm (x t) dx] using deriv_dot hx hx

private theorem deriv_mat (M : Matrix (Fin m) (Fin n) ℝ)
    {x : ℝ → Fin n → ℝ} {dx : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x dx (Ici 0) t) :
    HasDerivWithinAt (fun s => M *ᵥ x s) (M *ᵥ dx) (Ici 0) t :=
  hasDerivWithinAt_pi.mpr fun i => HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun j _ => (hasDerivWithinAt_pi.mp hx j).const_mul (M i j)

private theorem decreasing {V d : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hle : ∀ t ≥ 0, d t ≤ 0) : AntitoneOn V (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hle t (interior_subset ht))

private theorem of_energy_tendsto {x : ℝ → Fin n → ℝ}
    (h : Tendsto (fun t => energy (x t)) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with t ht
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  have hi : (x t i)^2 ≤ energy (x t) := by
    rw [energy_eq]
    exact Finset.single_le_sum (f := fun j => (x t j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_lt_of_sq_lt_sq (hi.trans_lt ht) hε.le

variable {A P Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {Φ : ℝ → Matrix (Fin m) (Fin p) ℝ} {γ c₁ c₂ q₀ : ℝ}
  {e : ℝ → Fin n → ℝ} {θ : ℝ → Fin p → ℝ}

/-- Composite energy of the tracking error and the parameter error. -/
def mracEnergy (P : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (e : Fin n → ℝ) (θ : Fin p → ℝ) :
    ℝ := e ⬝ᵥ (P *ᵥ e) + (1 / γ) * (θ ⬝ᵥ θ)

/-- The matched error system and its Lyapunov adaptation law. -/
def IsMRACSolution (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Φ : ℝ → Matrix (Fin m) (Fin p) ℝ) (γ : ℝ)
    (e : ℝ → Fin n → ℝ) (θ : ℝ → Fin p → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt e (A *ᵥ e t + B *ᵥ (Φ t *ᵥ θ t)) (Ici 0) t ∧
    HasDerivWithinAt θ (-(γ • ((Φ t)ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ e t))))) (Ici 0) t

/-- The two bilinear terms cancel exactly, leaving only tracking dissipation. -/
theorem mracEnergy_hasDerivWithinAt (h : SatisfiesContinuousLyapunov A P Q) (hγ : 0 < γ)
    {t : ℝ} (he : HasDerivWithinAt e (A *ᵥ e t + B *ᵥ (Φ t *ᵥ θ t)) (Ici 0) t)
    (hθ : HasDerivWithinAt θ (-(γ • ((Φ t)ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ e t))))) (Ici 0) t) :
    HasDerivWithinAt (fun s => mracEnergy P γ (e s) (θ s))
      (-(e t ⬝ᵥ (Q *ᵥ e t))) (Ici 0) t := by
  have hc (u : Fin n → ℝ) : e t ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ e t) := by
    simpa only [h.1] using dotProduct_transpose_mulVec P (e t) u
  have ha := (deriv_dot he (deriv_mat P he)).add ((deriv_energy hθ).const_mul (1 / γ))
  convert ha using 1 <;> try rfl
  rw [← h.2, neg_mulVec, dotProduct_neg, neg_neg, add_mulVec, dotProduct_add,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mulVec, hc, dotProduct_comm (Bᵀ *ᵥ (P *ᵥ e t)),
    dotProduct_comm (P *ᵥ e t)]
  field_simp
  ring


/-- Uniform bound on the squared Frobenius norm. -/
def BoundedRegressor (Φ : ℝ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ≥ 0, ∑ i, ∑ j, (Φ t i j)^2 ≤ M

section Tracking

variable (h : SatisfiesContinuousLyapunov A P Q) (hγ : 0 < γ)
  (hs : IsMRACSolution A P B Φ γ e θ)
  (hq : 0 < q₀) (hQ : ∀ v, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
  (hc : 0 < c₁) (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
    v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)

include h hγ hs hq hQ

/-- The Lyapunov certificate implies monotonicity on every forward interval. -/
theorem mrac_energy_nonincreasing :
    AntitoneOn (fun t => mracEnergy P γ (e t) (θ t)) (Ici 0) := by
  apply decreasing (d := fun t => -(e t ⬝ᵥ (Q *ᵥ e t)))
    (fun t ht => mracEnergy_hasDerivWithinAt h hγ (hs t ht).1 (hs t ht).2)
  exact fun t _ => neg_nonpos.mpr ((mul_nonneg hq.le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hQ (e t)))

include hP

/-- Both squared errors are bounded by one initial energy budget. -/
theorem mrac_errors_bounded : ∀ t ≥ 0,
    c₁ * ∑ i, (e t i)^2 + (1 / γ) * ∑ j, (θ t j)^2 ≤ mracEnergy P γ (e 0) (θ 0) := by
  intro t ht
  apply le_trans _ (mrac_energy_nonincreasing h hγ hs hq hQ self_mem_Ici ht ht)
  rw [← energy_eq (θ t)]
  exact add_le_add (hP (e t)).1 le_rfl

include hc

/-- Separate time-independent bounds for the tracking and parameter errors. -/
theorem mrac_signals_bounded :
    ∃ E R : ℝ, ∀ t ≥ 0, (∑ i, (e t i)^2) ≤ E ∧ (∑ j, (θ t j)^2) ≤ R := by
  let V := mracEnergy P γ (e 0) (θ 0)
  refine ⟨V / c₁, V / (1 / γ), fun t ht => ?_⟩
  have hb := mrac_errors_bounded h hγ hs hq hQ hP t ht
  have he := mul_nonneg hc.le (energy_nn (e t))
  have hθ := mul_nonneg (one_div_pos.mpr hγ).le (energy_nn (θ t))
  rw [energy_eq] at he hθ
  constructor
  · exact (le_div_iff₀' hc).mpr ((le_add_of_nonneg_right hθ).trans hb)
  · exact (le_div_iff₀' (one_div_pos.mpr hγ)).mpr ((le_add_of_nonneg_left he).trans hb)

variable (hb : BoundedRegressor Φ)
include hb

/-- A bounded regressor gives a uniform squared speed bound for the tracking error. -/
theorem mrac_tracking_derivative_bounded :
    ∃ D : ℝ, ∀ t ≥ 0, (∑ i, ((A *ᵥ e t + B *ᵥ (Φ t *ᵥ θ t)) i)^2) ≤ D := by
  obtain ⟨M, hM⟩ := hb
  have hm := (frob_nn (Φ 0)).trans (hM 0 le_rfl)
  obtain ⟨E, R, hER⟩ := mrac_signals_bounded h hγ hs hq hQ hc hP
  refine ⟨2 * (frobSq A * E) + 2 * (frobSq B * (M * R)), fun t ht => ?_⟩
  rw [← energy_eq]
  have ht' := hER t ht
  simp only [← energy_eq] at ht'
  have h₁ := (energy_mulVec A (e t)).trans
    (mul_le_mul_of_nonneg_left ht'.1 (frob_nn A))
  have h₂ := (energy_mulVec (Φ t) (θ t)).trans
    (mul_le_mul (hM t ht) ht'.2 (energy_nn _) hm)
  have h₃ := (energy_mulVec B (Φ t *ᵥ θ t)).trans
    (mul_le_mul_of_nonneg_left h₂ (frob_nn B))
  exact (energy_add _ _).trans (add_le_add (by gcongr) (by gcongr))

/-- Bounded speed and bounded error give uniform continuity of squared error. -/
theorem mrac_tracking_energy_uniformContinuousOn :
    UniformContinuousOn (fun t => ∑ i, (e t i)^2) (Ici 0) := by
  obtain ⟨E, _, hE⟩ := mrac_signals_bounded h hγ hs hq hQ hc hP
  obtain ⟨D, hD⟩ := mrac_tracking_derivative_bounded h hγ hs hq hQ hc hP hb
  let v (s : ℝ) := A *ᵥ e s + B *ᵥ (Φ s *ᵥ θ s)
  simp only [← energy_eq]
  refine uniformContinuousOn_of_bounded_deriv (f' := fun t => 2 * (e t ⬝ᵥ v t))
    (fun t ht => deriv_energy (hs t ht).1) ⟨E + D, fun t ht => ?_⟩
  have hle : energy (e t) + energy (v t) ≤ E + D := by
    rw [energy_eq, energy_eq]
    exact add_le_add (hE t ht).1 (hD t ht)
  have hlo := young (e t) (-(v t))
  simp only [energy, dotProduct_neg, neg_dotProduct, neg_neg] at hlo hle
  exact abs_le.mpr ⟨by linarith only [hlo, hle], (young _ _).trans hle⟩

/-- Barbalat's lemma applied to the dissipated tracking energy. -/
theorem mrac_tracking_error_tendsto_zero :
    Tendsto (fun t => ∑ i, (e t i)^2) atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) := by
  let V (t : ℝ) := mracEnergy P γ (e t) (θ t)
  have hV (t : ℝ) : 0 ≤ V t :=
    add_nonneg ((mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (hP (e t)).1) (mul_nonneg (one_div_pos.mpr hγ).le (energy_nn (θ t)))
  have hu := mrac_tracking_energy_uniformContinuousOn h hγ hs hq hQ hc hP hb
  have hlim : Tendsto (fun t => q₀ * ∑ i, (e t i)^2) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_descent (V := V) (d := fun t => -(e t ⬝ᵥ (Q *ᵥ e t)))
      ⟨0, fun t _ => hV t⟩ (fun t ht =>
        mracEnergy_hasDerivWithinAt h hγ (hs t ht).1 (hs t ht).2)
      (fun t _ => neg_le_neg (hQ (e t)))
      (fun _ _ => mul_nonneg hq.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      ((uniformContinuous_const_smul (X := ℝ) q₀).comp_uniformContinuousOn hu)
  have hz : Tendsto (fun t => ∑ i, (e t i)^2) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ hq.ne', zero_div] using hlim.div_const q₀
  exact ⟨hz, of_energy_tendsto (by simpa only [energy_eq] using hz)⟩

end Tracking


/-- A single window length and a positive lower bound valid for all starting
times and all *fixed* directions in parameter space. -/
def PersistentlyExciting (Φ : ℝ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∃ T > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ 0, ∀ v : Fin p → ℝ,
    α * (v ⬝ᵥ v) ≤ ∫ s in t..(t + T), (Φ s *ᵥ v) ⬝ᵥ (Φ s *ᵥ v)

-- A nonnegative function F pays for squared speed on the interval. Applying
-- Grönwall to the displacement squared plus F avoids integrating the derivative.
private theorem window_drift {x v : ℝ → Fin p → ℝ} {F d : ℝ → ℝ} {t T : ℝ}
    (ht : 0 ≤ t) (hx : ∀ s ≥ 0, HasDerivWithinAt x (v s) (Ici 0) s)
    (hF : ∀ s ∈ Icc t (t + T), HasDerivWithinAt F (d s) (Ici 0) s)
    (hn : ∀ s ∈ Icc t (t + T), 0 ≤ F s)
    (hv : ∀ s ∈ Icc t (t + T), energy (v s) ≤ -d s)
    {s : ℝ} (hs : s ∈ Icc t (t + T)) :
    energy (x s - x t) ≤ Real.exp T * F t := by
  let G (r : ℝ) := energy (x r - x t) + F r
  let D (r : ℝ) := 2 * ((x r - x t) ⬝ᵥ v r) + d r
  have hd (r : ℝ) (hr : r ∈ Icc t (t + T)) :
      HasDerivWithinAt G (D r) (Icc t (t + T)) r :=
    ((deriv_energy ((hx r (ht.trans hr.1)).sub_const (x t))).fun_add (hF r hr)).mono
      (fun _ h => ht.trans h.1)
  have hle (r : ℝ) (hr : r ∈ Icc t (t + T)) : D r ≤ 1 * G r := by
    dsimp only [G, D]
    linarith only [young (x r - x t) (v r), hv r hr, hn r hr]
  have h := exp_decay_on_Icc hd hle s hs
  have hzero : G t = F t := by simp [G, energy]
  rw [hzero, one_mul] at h
  exact (le_add_of_nonneg_right (hn s hs)).trans (h.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hs.2]))
      (hn t ⟨le_rfl, hs.1.trans hs.2⟩)))

-- Bound the response with the parameter frozen at the left endpoint by the
-- actual response and the displacement. The primitive g bounds twice the
-- actual response energy, including when the regressor is discontinuous.
private theorem frozen_window_bound {t T M R : ℝ} {g d : ℝ → ℝ}
    (ht : 0 ≤ t) (hT : 0 < T) (hM : ∀ s ≥ 0, frobSq (Φ s) ≤ M)
    (hR : ∀ s ∈ Icc t (t + T), energy (θ s - θ t) ≤ R)
    (hg : ∀ s ∈ Icc t (t + T), HasDerivWithinAt g (d s) (Ici 0) s)
    (hd : ∀ s ∈ Icc t (t + T), 2 * energy (Φ s *ᵥ θ s) ≤ d s)
    (hmono : g t ≤ g (t + T)) :
    (∫ s in t..(t + T), energy (Φ s *ᵥ θ t)) ≤ g (t + T) - g t + 2 * M * R * T := by
  have hab := (lt_add_of_pos_right t hT).le
  have hm := (frob_nn (Φ t)).trans (hM t ht)
  have hr := (energy_nn _).trans (hR t (left_mem_Icc.mpr hab))
  let f (s : ℝ) := energy (Φ s *ᵥ θ t)
  by_cases hi : IntervalIntegrable f volume t (t + T)
  · let G (s : ℝ) := g s + 2 * M * R * s
    have hG (s : ℝ) (hs : s ∈ Icc t (t + T)) :
        HasDerivWithinAt G (d s + 2 * M * R) (Ici 0) s := by
      simpa only [mul_one] using (hg s hs).fun_add
        (((hasDerivAt_id' s).const_mul (2 * M * R)).hasDerivWithinAt (s := Ici 0))
    have hle (s : ℝ) (hs : s ∈ Ioo t (t + T)) : f s ≤ d s + 2 * M * R := by
      have hs' := Ioo_subset_Icc_self hs
      have h₁ := (energy_mulVec (Φ s) (θ s - θ t)).trans
        (mul_le_mul (hM s (ht.trans hs'.1)) (hR s hs') (energy_nn _) hm)
      have h₂ := energy_add (Φ s *ᵥ θ s) (-(Φ s *ᵥ (θ s - θ t)))
      have hneg (z : Fin m → ℝ) : energy (-z) = energy z := by
        simp [energy]
      rw [hneg, mulVec_sub, ← sub_eq_add_neg, sub_sub_cancel] at h₂
      rw [mulVec_sub] at h₁
      unfold f
      linarith only [h₁, h₂, hd s hs']
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := G) (g' := fun s => d s + 2 * M * R) hab
      (fun s hs => (hG s hs).continuousWithinAt.mono (fun _ h => ht.trans h.1))
      (fun s hs => (hG s (Ioo_subset_Icc_self hs)).mono (fun _ h => (ht.trans hs.1.le).trans
        (le_of_lt h))) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi) hle
    exact h.trans_eq (by dsimp only [G]; ring)
  · rw [intervalIntegral.integral_undef hi]
    exact add_nonneg (sub_nonneg.mpr hmono) (by positivity)


/-- The gradient identifier uses the prediction error directly. -/
def IsGradientIdentifier (Φ : ℝ → Matrix (Fin m) (Fin p) ℝ) (γ : ℝ)
    (θ : ℝ → Fin p → ℝ) : Prop :=
  ∀ s ≥ 0, HasDerivWithinAt θ (-(γ • ((Φ s)ᵀ *ᵥ (Φ s *ᵥ θ s)))) (Ici 0) s

private theorem gradient_deriv (hx : IsGradientIdentifier Φ γ θ) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r => energy (θ r)) (-(2 * γ * energy (Φ s *ᵥ θ s))) (Ici 0) s := by
  simpa only [energy, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mulVec, mul_neg, mul_assoc] using deriv_energy (hx s hs)

private theorem gradient_window {M T t : ℝ}
    (hγ : 0 < γ) (hx : IsGradientIdentifier Φ γ θ)
    (hM : ∀ s ≥ 0, frobSq (Φ s) ≤ M) (hT : 0 < T) (ht : 0 ≤ t)
    (ha : AntitoneOn (fun r => energy (θ r)) (Ici 0)) :
    (∫ s in t..(t + T), energy (Φ s *ᵥ θ t)) ≤
      (1 / γ + 2 * M * Real.exp T * (γ * M) * T) * (energy (θ t) - energy (θ (t + T))) := by
  let V (s : ℝ) := energy (θ s)
  let Y (s : ℝ) := energy (Φ s *ᵥ θ s)
  let v (s : ℝ) := -(γ • ((Φ s)ᵀ *ᵥ (Φ s *ᵥ θ s)))
  let F (s : ℝ) := γ * M * (V s - V (t + T))
  have hm := (frob_nn (Φ t)).trans (hM t ht)
  have ht' := add_nonneg ht hT.le
  have hF (s : ℝ) (hs : s ∈ Icc t (t + T)) :
      HasDerivWithinAt F (γ * M * -(2 * γ * Y s)) (Ici 0) s :=
    ((gradient_deriv hx s (ht.trans hs.1)).sub_const (V (t + T))).const_mul _
  have hn (s : ℝ) (hs : s ∈ Icc t (t + T)) : 0 ≤ F s :=
    mul_nonneg (mul_nonneg hγ.le hm) (sub_nonneg.mpr (ha (ht.trans hs.1) ht' hs.2))
  have hv (s : ℝ) (hs : s ∈ Icc t (t + T)) :
      energy (v s) ≤ -(γ * M * -(2 * γ * Y s)) := by
    have hy : 0 ≤ Y s := energy_nn _
    have h := (energy_mulVec (Φ s)ᵀ (Φ s *ᵥ θ s)).trans
      (mul_le_mul_of_nonneg_right ((frob_transpose _).trans_le (hM s (ht.trans hs.1))) hy)
    unfold v
    rw [energy_neg_smul]
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg γ)).trans
    nlinarith only [mul_nonneg (sq_nonneg γ) (mul_nonneg hm hy)]
  have hR (s : ℝ) (hs : s ∈ Icc t (t + T)) : energy (θ s - θ t) ≤ Real.exp T * F t :=
    window_drift (v := v) (d := fun r => γ * M * -(2 * γ * Y r)) ht hx hF hn hv hs
  have hg (s : ℝ) (hs : s ∈ Icc t (t + T)) :
      HasDerivWithinAt (fun r => -(V r) / γ) (2 * Y s) (Ici 0) s := by
    have h := (gradient_deriv hx s (ht.trans hs.1)).neg.div_const γ
    rw [neg_neg, mul_right_comm, mul_div_cancel_right₀ _ hγ.ne'] at h
    exact h
  have hm' : -V t / γ ≤ -V (t + T) / γ :=
    div_le_div_of_nonneg_right (neg_le_neg (ha ht ht' (le_add_of_nonneg_right hT.le))) hγ.le
  exact (frozen_window_bound (d := fun r => 2 * Y r) ht hT hM hR hg
    (fun _ _ => le_rfl) hm').trans_eq (by dsimp only [F, V]; ring)

/-- PE implies geometric decay of squared parameter error, uniformly in the
initial time and solution. The bound holds throughout and beyond each window. -/
theorem gradient_identifier_exponential_decay_under_pe
    (hγ : 0 < γ) (hb : BoundedRegressor Φ) (hpe : PersistentlyExciting Φ) :
    ∃ T > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ θ, IsGradientIdentifier Φ γ θ →
      (∀ t ≥ 0, ∀ k : ℕ, ∀ s ≥ t + k * T, (θ s ⬝ᵥ θ s) ≤ ρ ^ k * (θ t ⬝ᵥ θ t)) ∧
      Tendsto θ atTop (𝓝 0) := by
  obtain ⟨T, hT, α, hα, hpe⟩ := hpe
  obtain ⟨M, hM⟩ := hb
  have hm := (frob_nn (Φ 0)).trans (hM 0 le_rfl)
  let C := 1 / γ + 2 * M * Real.exp T * (γ * M) * T
  have hC : 0 < C := by unfold C; positivity
  let ρ := C / (C + α)
  have hr : 0 < ρ := div_pos hC (add_pos hC hα)
  have hr' : ρ < 1 := (div_lt_one (add_pos hC hα)).mpr (lt_add_of_pos_right _ hα)
  refine ⟨T, hT, ρ, ⟨hr, hr'⟩, fun θ hx => ?_⟩
  let V (s : ℝ) := energy (θ s)
  have ha : AntitoneOn V (Ici 0) :=
    decreasing (d := fun s => -(2 * γ * energy (Φ s *ᵥ θ s))) (gradient_deriv hx)
      (fun s _ => neg_nonpos.mpr (mul_nonneg (by positivity) (energy_nn _)))
  have step (t : ℝ) (ht : 0 ≤ t) : V (t + T) ≤ ρ * V t := by
    have h : α * V t ≤ C * (V t - V (t + T)) :=
      (hpe t ht (θ t)).trans (gradient_window hγ hx hM hT ht ha)
    have hle : V (t + T) ≤ V t := ha ht (add_nonneg ht hT.le) (le_add_of_nonneg_right hT.le)
    unfold ρ
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (add_pos hC hα)).mpr
    linarith only [h, mul_le_mul_of_nonneg_left hle hα.le]
  have decay (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : V (t + k * T) ≤ ρ ^ k * V t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
      exact (step _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih hr.le)
  have bound (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (s : ℝ) (hs : t + k * T ≤ s) :
      V s ≤ ρ ^ k * V t := by
    have h0 : 0 ≤ t + k * T := by positivity
    exact (ha h0 (h0.trans hs) hs).trans (decay t ht k)
  refine ⟨bound, of_energy_tendsto ?_⟩
  have hlim : Tendsto (fun k : ℕ => ρ ^ k * V 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const (V 0)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (energy_nn _), ?_⟩
  intro b hb
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hb)).exists
  filter_upwards [eventually_ge_atTop (0 + k * T)] with t ht
  exact (bound 0 le_rfl k t ht).trans_lt hk


private theorem energy_tendsto {x : ℝ → Fin n → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun t => energy (x t)) atTop (𝓝 0) := by
  have h := tendsto_pi_nhds.mp hx
  simpa only [energy_eq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun i _ => (h i).pow 2)

-- If both speed and output vanish, then the frozen response vanishes over
-- each fixed-length window. PE turns this into convergence of the parameter.
private theorem pe_limit {v : ℝ → Fin p → ℝ}
    (hb : BoundedRegressor Φ) (hpe : PersistentlyExciting Φ)
    (hx : ∀ s ≥ 0, HasDerivWithinAt θ (v s) (Ici 0) s)
    (hv : Tendsto (fun s => energy (v s)) atTop (𝓝 0))
    (hy : Tendsto (fun s => energy (Φ s *ᵥ θ s)) atTop (𝓝 0)) :
    Tendsto θ atTop (𝓝 0) := by
  obtain ⟨T, hT, α, hα, hpe⟩ := hpe
  obtain ⟨M, hM⟩ := hb
  have hm := (frob_nn (Φ 0)).trans (hM 0 le_rfl)
  let C := 2 * T + 2 * M * Real.exp T * T * T
  have hC : 0 < C := by unfold C; positivity
  apply of_energy_tendsto
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (energy_nn _), ?_⟩
  intro ε hε
  let δ := α * (ε / 2) / C
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hv.eventually (gt_mem_nhds hδ)).and
    (hy.eventually (gt_mem_nhds hδ)))
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (0 : ℝ)] with t hta ht
  let F (s : ℝ) := δ * (t + T - s)
  have hF (s : ℝ) (_ : s ∈ Icc t (t + T)) : HasDerivWithinAt F (-δ) (Ici 0) s := by
    simpa only [mul_neg, mul_one] using
      (((hasDerivAt_id' s).const_sub (t + T)).const_mul δ).hasDerivWithinAt (s := Ici 0)
  have hd (s : ℝ) (hs : s ∈ Icc t (t + T)) : energy (θ s - θ t) ≤ Real.exp T * F t :=
    window_drift (d := fun _ => -δ) ht hx hF
      (fun _ hr => mul_nonneg hδ.le (sub_nonneg.mpr hr.2))
      (fun r hr => by rw [neg_neg]; exact (ha r (hta.trans hr.1)).1.le) hs
  have hg (s : ℝ) (_ : s ∈ Icc t (t + T)) :
      HasDerivWithinAt (fun r => 2 * δ * r) (2 * δ) (Ici 0) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2 * δ)).hasDerivWithinAt
      (s := Ici 0)
  have hbound := frozen_window_bound (d := fun _ => 2 * δ) ht hT hM hd hg
    (fun s hs => mul_le_mul_of_nonneg_left (ha s (hta.trans hs.1)).2.le (by norm_num))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT.le) (by positivity))
  apply (mul_lt_mul_iff_right₀ hα).mp
  calc
    α * energy (θ t) ≤ _ := (hpe t ht (θ t)).trans hbound
    _ = δ * C := by dsimp only [F, C]; ring
    _ = α * (ε / 2) := div_mul_cancel₀ _ hC.ne'
    _ < α * ε := mul_lt_mul_of_pos_left (half_lt_self hε) hα

/-- With full column rank of B, convergence of the tracking error and its
velocity forces parameter convergence under PE. No derivative of Φ is needed. -/
theorem mrac_parameter_convergence_under_pe
    (hs : IsMRACSolution A P B Φ γ e θ)
    (hb : BoundedRegressor Φ) (hpe : PersistentlyExciting Φ)
    (hB : Function.Injective B.mulVec) (he : Tendsto e atTop (𝓝 0))
    (hde : Tendsto (fun t => A *ᵥ e t + B *ᵥ (Φ t *ᵥ θ t)) atTop (𝓝 0)) :
    Tendsto θ atTop (𝓝 0) := by
  have hA : Tendsto (fun t => A *ᵥ e t) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def, mulVecLin_apply] using
      (A.mulVecLin.continuous_of_finiteDimensional.tendsto 0).comp he
  have hBy : Tendsto (fun t => B *ᵥ (Φ t *ᵥ θ t)) atTop (𝓝 0) := by
    simpa only [add_sub_cancel_left, sub_zero] using hde.sub hA
  obtain ⟨L, hL⟩ := B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hB)
  have hinv (w : Fin m → ℝ) : L (B *ᵥ w) = w := LinearMap.congr_fun hL w
  have hy : Tendsto (fun t => Φ t *ᵥ θ t) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def, hinv] using
      (L.continuous_of_finiteDimensional.tendsto 0).comp hBy
  let v (t : ℝ) := -(γ • ((Φ t)ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ e t))))
  refine pe_limit (v := v) hb hpe (fun s ht => (hs s ht).2) ?_ (energy_tendsto hy)
  obtain ⟨M, hM⟩ := hb
  have hw : Tendsto (fun t => Bᵀ *ᵥ (P *ᵥ e t)) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def, LinearMap.comp_apply, mulVecLin_apply] using
      ((Bᵀ.mulVecLin.comp P.mulVecLin).continuous_of_finiteDimensional.tendsto 0).comp he
  have hlim := ((energy_tendsto hw).const_mul M).const_mul (γ^2)
  simp only [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => energy_nn _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold v
  rw [energy_neg_smul]
  exact mul_le_mul_of_nonneg_left ((energy_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right ((frob_transpose _).trans_le (hM t ht)) (energy_nn _)))
    (sq_nonneg _)

end

end ControlPaperLib.RobustAndAdaptive
