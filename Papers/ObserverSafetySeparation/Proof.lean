import Papers.ObserverSafetySeparation.Statement
import ControlPaperLib.Estimation.ObserversAndSeparation
import ControlPaperLib.Safety.ControlBarrierFunctions
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace Papers.ObserverSafetySeparation

open Set Filter ControlPaperLib.Foundations ControlPaperLib.DigitalImplementation
open ControlPaperLib.Estimation ControlPaperLib.Safety
open scoped Matrix Topology

private theorem quadratic_derivative {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {e : ℝ → Vec n} {v : Vec n} {t : ℝ} (hP : Pᵀ = P)
    (he : HasDerivWithinAt e v (Ici 0) t) :
    HasDerivWithinAt (fun s => e s ⬝ᵥ (P *ᵥ e s)) (2 * ((P *ᵥ e t) ⬝ᵥ v)) (Ici 0) t := by
  have hi := hasDerivWithinAt_pi.mp he
  have hp (i : Fin n) : HasDerivWithinAt (fun s => (P *ᵥ e s) i) ((P *ᵥ v) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  have hsym : v ⬝ᵥ (P *ᵥ e t) = e t ⬝ᵥ (P *ᵥ v) := by
    simpa only [hP] using Matrix.dotProduct_transpose_mulVec P v (e t)
  rw [two_mul, dotProduct_comm (P *ᵥ e t) v]
  nth_rw 2 [hsym]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hp i)

theorem observer_iss_error_bound_with_quantization_proved :
    observer_iss_error_bound_with_quantization := by
  intro n m A P C L x xhat v q vBar α₁ α₂ lam β e yMeas η F V
    _ hα₁ hα₂ hlam hβ hv hP hV hdiss hsol
  let radius := q.step / 2 + vBar
  have hη (t : ℝ) (ht : 0 ≤ t) : ‖η t‖ ≤ radius :=
    quantized_noisy_measurement_error_le (C := C) (x := x) (yMeas := yMeas)
      (v := v) (t := t) q rfl (hv t ht)
  have hdecay := exp_decay_with_bias_le_on_Ici hlam (mul_nonneg hβ (sq_nonneg radius))
    (fun t ht => quadratic_derivative hP (hsol.2 t ht))
    (fun t ht => (hdiss (e t) (η t)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hη t ht) 2) hβ)))
  have estimate (t : ℝ) (ht : 0 ≤ t) :
      α₁ * ‖e t‖ ^ 2 ≤ Real.exp (-lam * t) * α₂ * ‖e 0‖ ^ 2 + β / lam * radius ^ 2 := by
    apply (hV (e t)).1.trans
    apply (hdecay t ht).trans
    rw [mul_assoc (Real.exp _) α₂, div_mul_eq_mul_div]
    exact add_le_add (mul_le_mul_of_nonneg_left (hV (e 0)).2 (Real.exp_pos _).le) le_rfl
  refine ⟨fun t ht => ⟨hη t ht, estimate t ht⟩, ?_⟩
  intro e₀Bar hinit t ht
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀' hα₁).mpr
  apply (estimate t ht).trans
  have hexp : Real.exp (-lam * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
  rw [mul_assoc (Real.exp _) α₂]
  exact add_le_add ((mul_le_of_le_one_left (mul_nonneg hα₂.le (sq_nonneg _)) hexp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinit 2) hα₂.le)) le_rfl

-- Sum the speed estimates over all complete holds since the reference sample.
private theorem displacement_from_sample {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {sample : ℕ → ℝ} {M : ℝ} (hs : Monotone sample)
    (hstep : ∀ j, ∀ t ∈ Icc (sample j) (sample (j + 1)),
      ‖x t - x (sample j)‖ ≤ M * (t - sample j))
    {i j : ℕ} (hij : i ≤ j) :
    ∀ t ∈ Icc (sample j) (sample (j + 1)), ‖x t - x (sample i)‖ ≤ M * (t - sample i) := by
  induction j, hij using Nat.le_induction with
  | base => exact hstep i
  | succ j _ ih =>
    intro t ht
    have hprev := ih _ (right_mem_Icc.mpr (hs (Nat.le_succ j)))
    apply (norm_sub_le_norm_sub_add_norm_sub (x t) (x (sample (j + 1))) (x (sample i))).trans
    exact (add_le_add (hstep (j + 1) t ht) hprev).trans_eq (by ring)

theorem observer_based_cbf_safety_separation_with_dropouts_proved :
    observer_based_cbf_safety_separation_with_dropouts := by
  intro E _ _ s d received sat f k h Dh x xhat γ Lx Lu K M eBar sample held residual maxAge
    hdrop h₀ _ hLx hLu _ hM _ hD _ hres herr hcont hseg hmargin
  have hs : Monotone sample := fun _ _ hij =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) s.period_pos.le
  have hstep (j : ℕ) : ∀ t ∈ Icc (sample j) (sample (j + 1)),
      ‖x t - x (sample j)‖ ≤ M * (t - sample j) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hseg j t ht).1)
      (fun t ht => (hseg j t (Ico_subset_Icc_self ht)).2)
  refine periodic_cbf_invariance s (vf := f) (γ := γ)
    (held := fun j => held (lastReceivedIndex received j)) hD hcont ?_ ?_ h₀
  · intro j I t ht
    exact (hseg j t (Ico_subset_Icc_self ht)).1.mono Ico_subset_Icc_self
  intro j t ht
  let i := lastReceivedIndex received j
  have hnonneg (n : ℕ) : 0 ≤ sample n := mul_nonneg (Nat.cast_nonneg _) s.period_pos.le
  have hidx : sampleIndex s t = (j : ℤ) :=
    sampleIndex_const_on_Ico s j (by simpa using ht.1) (by simpa using ht.2)
  have hage : t - sample i ≤ maxAge := by
    simpa only [hidx, Int.toNat_natCast, i, sample, maxAge] using
      sampleTime_dropout_age_le s received d hdrop t ((hnonneg j).trans ht.1)
  have hdist : ‖x t - xhat (sample i)‖ ≤ M * maxAge + eBar := by
    have hmove := displacement_from_sample hs hstep (lastReceivedIndex_le received j)
      t (Ico_subset_Icc_self ht)
    exact (norm_sub_le_norm_sub_add_norm_sub (x t) (x (sample i)) (xhat (sample i))).trans
      (add_le_add (hmove.trans (mul_le_mul_of_nonneg_left hage hM)) (herr _ (hnonneg i)))
  -- Both residuals use the same saturated command from the last received packet.
  refine robust_cbf_residual_nonneg_of_lipschitz (vRef := held i) (dU := 0)
    hLx hLu ?_ ?_ hdist ?_
  · exact hres _ _ (held i) (held i) (clampSat_mem ..) (clampSat_mem ..)
  · rw [mul_zero, add_zero]
    exact hmargin i (received_lastReceivedIndex received hdrop.1 j)
  · change ‖held i - held i‖ ≤ 0
    simp

theorem observer_cbf_violation_under_insufficient_margin_counterexample_proved :
    observer_cbf_violation_under_insufficient_margin_counterexample := by
  unfold observer_cbf_violation_under_insufficient_margin_counterexample
  intro f h k x xhat u
  have he (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s / 2))
      (Real.exp (-t / 2) * (-1 / 2)) t := ((hasDerivAt_id' t).neg.div_const 2).exp
  have hx (t : ℝ) : HasDerivAt x (f (x t) (u t)) t := by
    have hd := (((he t).const_mul 2).const_add 1).sub
      ((hasDerivAt_id' t).neg.exp.const_mul 2)
    apply hd.congr_deriv
    dsimp [f, u, k, xhat, x]
    ring
  have herr (t : ℝ) : x t - xhat t = 1 / 2 * Real.exp (-t / 2) := sub_sub_cancel ..
  refine ⟨fun z => by dsimp [f, h, k]; ring, by norm_num [x], by norm_num [xhat, x],
    ?_, ?_, by norm_num [h, x], ?_, ?_, mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  · intro t _
    refine ⟨hx t, ?_, herr t⟩
    apply ((hx t).sub ((he t).const_mul (1 / 2))).congr_deriv
    dsimp [f, xhat]
    ring
  · simp only [herr]
    have hlim := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_def, mul_zero] using hlim.const_mul (1 / 2 : ℝ)
  · exact (hx 0).congr_deriv (by norm_num [f, u, k, xhat, x])
  · intro t ht
    have hlt := Real.exp_lt_exp.mpr (show -t < -t / 2 by linarith)
    dsimp only [h, x]
    linarith only [hlt]
  · dsimp only [h, x]
    rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring,
      show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

end Papers.ObserverSafetySeparation
