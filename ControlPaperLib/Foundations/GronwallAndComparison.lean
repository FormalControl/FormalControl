import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential comparison for continuous, switched, and discrete trajectories -/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Set Filter
open scoped Topology

section ScalarComparison

variable {V d : ℝ → ℝ} {a b k lam c : ℝ}

private theorem affine_comparison_on_Icc
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, d t ≤ k * V t + c) :
    ∀ t ∈ Icc a b, V t ≤ gronwallBound (V a) k c (t - a) := by
  apply le_gronwallBound_of_liminf_deriv_right_le (fun t ht => (hd t ht).continuousWithinAt)
  · intro t ht r hr
    have hright := (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
    exact hright.liminf_right_slope_le hr
  · exact le_rfl
  · exact fun t ht => hbound t (Ico_subset_Icc_self ht)

/-- Exponential comparison with any real growth rate, including zero and negative rates. -/
theorem exp_decay_on_Icc
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, d t ≤ k * V t) :
    ∀ t ∈ Icc a b, V t ≤ Real.exp (k * (t - a)) * V a := by
  intro t ht
  have h := affine_comparison_on_Icc (c := 0) hd (by simpa using hbound) t ht
  simpa only [gronwallBound_ε0, mul_comm (V a)] using h

/-- Sharp affine comparison relative to the equilibrium value `c / lam`. -/
theorem exp_decay_with_bias_on_Icc (hlam : lam ≠ 0)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, d t ≤ -lam * V t + c) :
    ∀ t ∈ Icc a b, V t ≤ Real.exp (-lam * (t - a)) * V a +
      (c / lam) * (1 - Real.exp (-lam * (t - a))) := by
  intro t ht
  have h := affine_comparison_on_Icc hd hbound t ht
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hlam)] at h
  simp only [div_neg] at h
  linarith only [h]

private theorem affine_bound_le_uniform {q u s : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) :
    q * u + s * (1 - q) ≤ q * u + s := by
  linarith only [mul_nonneg hs hq]

/-- Uniform additive bias bound for positive damping and a nonnegative source. -/
theorem exp_decay_with_bias_le_on_Icc (hlam : 0 < lam) (hc : 0 ≤ c)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, d t ≤ -lam * V t + c) :
    ∀ t ∈ Icc a b, V t ≤ Real.exp (-lam * (t - a)) * V a + c / lam :=
  fun t ht => (exp_decay_with_bias_on_Icc hlam.ne' hd hbound t ht).trans
    (affine_bound_le_uniform (Real.exp_pos _).le (div_nonneg hc hlam.le))

/-- Lower exponential comparison for a scalar barrier along a trajectory. -/
theorem exp_lower_bound_on_Icc {γ : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, -γ * V t ≤ d t) :
    ∀ t ∈ Icc a b, Real.exp (-γ * (t - a)) * V a ≤ V t := by
  intro t ht
  have h := exp_decay_on_Icc (V := fun s => -V s) (d := fun s => -d s) (k := -γ)
    (fun s hs => (hd s hs).neg)
    (fun s hs => by simpa only [mul_neg] using neg_le_neg (hbound s hs)) t ht
  simpa only [mul_neg, neg_le_neg_iff] using h

/-- A barrier with nonnegative initial value remains nonnegative on the interval. -/
theorem nonneg_of_exp_lower_bound_on_Icc {γ : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, -γ * V t ≤ d t) (ha : 0 ≤ V a) :
    ∀ t ∈ Icc a b, 0 ≤ V t :=
  fun t ht => (mul_nonneg (Real.exp_pos _).le ha).trans (exp_lower_bound_on_Icc hd hbound t ht)

private theorem restrict_deriv_to_segment
    (hd : ∀ t ∈ Ici a, HasDerivWithinAt V (d t) (Ici a) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt V (d t) (Icc a b) t :=
  fun t ht => (hd t ht.1).mono Icc_subset_Ici_self

/-- Forward-time exponential comparison for any real growth rate. -/
theorem exp_decay_on_Ici
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hbound : ∀ t ∈ Ici 0, d t ≤ k * V t) :
    ∀ t ∈ Ici 0, V t ≤ Real.exp (k * t) * V 0 := by
  intro t ht
  simpa using exp_decay_on_Icc (restrict_deriv_to_segment hd)
    (fun s hs => hbound s hs.1) t (right_mem_Icc.mpr ht)

/-- Forward-time affine comparison with the sharp transient bias term. -/
theorem exp_decay_with_bias_on_Ici (hlam : lam ≠ 0)
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hbound : ∀ t ∈ Ici 0, d t ≤ -lam * V t + c) :
    ∀ t ∈ Ici 0, V t ≤ Real.exp (-lam * t) * V 0 + (c / lam) * (1 - Real.exp (-lam * t)) := by
  intro t ht
  simpa using exp_decay_with_bias_on_Icc hlam (restrict_deriv_to_segment hd)
    (fun s hs => hbound s hs.1) t (right_mem_Icc.mpr ht)

/-- Forward-time comparison with a uniform additive bias. -/
theorem exp_decay_with_bias_le_on_Ici (hlam : 0 < lam) (hc : 0 ≤ c)
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hbound : ∀ t ∈ Ici 0, d t ≤ -lam * V t + c) :
    ∀ t ∈ Ici 0, V t ≤ Real.exp (-lam * t) * V 0 + c / lam :=
  fun t ht => (exp_decay_with_bias_on_Ici hlam.ne' hd hbound t ht).trans
    (affine_bound_le_uniform (Real.exp_pos _).le (div_nonneg hc hlam.le))

/-- Forward-time lower comparison for a barrier. -/
theorem exp_lower_bound_on_Ici {γ : ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hbound : ∀ t ∈ Ici 0, -γ * V t ≤ d t) :
    ∀ t ∈ Ici 0, Real.exp (-γ * t) * V 0 ≤ V t := by
  intro t ht
  simpa using exp_lower_bound_on_Icc (restrict_deriv_to_segment hd)
    (fun s hs => hbound s hs.1) t (right_mem_Icc.mpr ht)

/-- Forward invariance of barrier nonnegativity. -/
theorem nonneg_of_exp_lower_bound_on_Ici {γ : ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt V (d t) (Ici 0) t)
    (hbound : ∀ t ∈ Ici 0, -γ * V t ≤ d t) (h0 : 0 ≤ V 0) :
    ∀ t ∈ Ici 0, 0 ≤ V t :=
  fun t ht => (mul_nonneg (Real.exp_pos _).le h0).trans (exp_lower_bound_on_Ici hd hbound t ht)

end ScalarComparison

section PiecewiseComparison

variable {tSeq : ℕ → ℝ} {lam μ c : ℝ}

/-- Chaining interval estimates multiplies the continuous decay by one jump factor per switch. -/
theorem piecewise_exp_decay_with_jump {V : ℕ → ℝ → ℝ} (h0 : tSeq 0 = 0)
    (htSeq : StrictMono tSeq) (hμ : 0 ≤ μ)
    (hflow : ∀ k, ∀ t ∈ Icc (tSeq k) (tSeq (k + 1)),
      V k t ≤ Real.exp (-lam * (t - tSeq k)) * V k (tSeq k))
    (hjump : ∀ k, V (k + 1) (tSeq (k + 1)) ≤ μ * V k (tSeq (k + 1))) :
    ∀ k, ∀ t ∈ Icc (tSeq k) (tSeq (k + 1)),
      V k t ≤ μ ^ k * Real.exp (-lam * t) * V 0 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa [h0] using hflow 0 t ht
  | succ k ih =>
    intro t ht
    have hs := (hjump k).trans <| mul_le_mul_of_nonneg_left
      (ih _ (right_mem_Icc.mpr (htSeq (Nat.lt_succ_self k)).le)) hμ
    have he : Real.exp (-lam * (t - tSeq (k + 1))) * Real.exp (-lam * tSeq (k + 1)) =
        Real.exp (-lam * t) := by rw [← Real.exp_add]; congr 1; ring
    calc
      V (k + 1) t ≤ _ := hflow (k + 1) t ht
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = μ ^ (k + 1) * Real.exp (-lam * t) * V 0 0 := by rw [← he, pow_succ]; ring

/-- Sharp affine decay across any finite number of intervals with a common equilibrium offset. -/
theorem piecewise_exp_decay_with_bias {V : ℝ → ℝ} (h0 : tSeq 0 = 0)
    (htSeq : StrictMono tSeq)
    (hflow : ∀ k, ∀ t ∈ Icc (tSeq k) (tSeq (k + 1)),
      V t ≤ Real.exp (-lam * (t - tSeq k)) * V (tSeq k) +
        (c / lam) * (1 - Real.exp (-lam * (t - tSeq k)))) :
    ∀ k, ∀ t ∈ Icc (tSeq k) (tSeq (k + 1)),
      V t ≤ Real.exp (-lam * t) * V 0 + (c / lam) * (1 - Real.exp (-lam * t)) := by
  intro k t ht
  have shifted := piecewise_exp_decay_with_jump (V := fun _ s => V s - c / lam)
    (lam := lam) (μ := 1) h0 htSeq zero_le_one
    (fun i s hs => by linarith only [hflow i s hs]) (fun _ => by simp) k t ht
  simp only [one_pow, one_mul] at shifted
  linarith only [shifted]

end PiecewiseComparison

/-- Drift from the initial state under an affine norm bound on the velocity. -/
theorem norm_sub_le_of_linear_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : ℝ → E} {a b M₀ K : ℝ} (hK : 0 < K)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, ‖v t‖ ≤ M₀ + K * ‖x t - x a‖) :
    ∀ t ∈ Icc a b, ‖x t - x a‖ ≤ (M₀ / K) * (Real.exp (K * (t - a)) - 1) := by
  have hcont : ContinuousOn x (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have hright : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => x s - x a) (v t) (Ici t) t :=
    fun t ht => ((hd t (Ico_subset_Icc_self ht)).sub_const (x a)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => x s - x a) (δ := 0)
    (hcont.fun_sub continuousOn_const) hright (by simp)
    (fun s hs => by simpa only [add_comm M₀] using hbound s (Ico_subset_Icc_self hs)) t ht
  simpa only [gronwallBound_of_K_ne_0 hK.ne', zero_mul, zero_add] using h

section DiscreteComparison

variable {J a v : ℕ → ℝ} {c ρ b : ℝ}

/-- The accumulated nonnegative stage costs are summable under Lyapunov descent. -/
theorem discrete_summable_of_lyapunov_descent (hJ : ∀ k, 0 ≤ J k) (hc : 0 < c)
    (ha : ∀ k, 0 ≤ a k) (hstep : ∀ k, J (k + 1) + c * a k ≤ J k) : Summable a := by
  have hbudget (n : ℕ) : J n + c * ∑ k ∈ Finset.range n, a k ≤ J 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, hstep n]
  apply summable_of_sum_range_le (c := J 0 / c) ha
  intro n
  apply (le_div_iff₀ hc).mpr
  linarith only [hbudget n, hJ n]

/-- Nonnegative stage costs converge to zero under Lyapunov descent. -/
theorem discrete_tendsto_zero_of_lyapunov_descent (hJ : ∀ k, 0 ≤ J k) (hc : 0 < c)
    (ha : ∀ k, 0 ≤ a k) (hstep : ∀ k, J (k + 1) + c * a k ≤ J k) :
    Tendsto a atTop (𝓝 0) :=
  (discrete_summable_of_lyapunov_descent hJ hc ha hstep).tendsto_atTop_zero

/-- Finite-step geometric comparison for a constant bias of either sign. -/
theorem discrete_geometric_decay_with_bias_finite (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hstep : ∀ k, v (k + 1) ≤ ρ * v k + b) :
    ∀ k, v k ≤ ρ ^ k * v 0 + (b / (1 - ρ)) * (1 - ρ ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hfix := div_mul_cancel₀ b (sub_ne_zero.mpr hρ₁.ne')
    have h := (hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hρ) (le_refl b))
    rw [pow_succ]
    linarith only [h, hfix]

/-- Uniform geometric bias bound for nonnegative forcing. -/
theorem discrete_geometric_decay_with_bias (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hb : 0 ≤ b)
    (hstep : ∀ k, v (k + 1) ≤ ρ * v k + b) :
    ∀ k, v k ≤ ρ ^ k * v 0 + b / (1 - ρ) :=
  fun k => (discrete_geometric_decay_with_bias_finite hρ hρ₁ hstep k).trans
    (affine_bound_le_uniform (pow_nonneg hρ _) (div_nonneg hb (sub_nonneg.mpr hρ₁.le)))

end DiscreteComparison

end ControlPaperLib.Foundations
