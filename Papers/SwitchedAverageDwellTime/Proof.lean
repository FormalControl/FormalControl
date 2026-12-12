import Papers.SwitchedAverageDwellTime.Statement
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.CertificateCheckers.MatrixCertificates
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

namespace Papers.SwitchedAverageDwellTime

open Set Filter ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators

theorem switched_average_dwell_time_exponential_stability_proved :
    switched_average_dwell_time_exponential_stability := by
  intro ι E _ _ f V α₁ α₂ μ lam N₀ τ h₁ h₂ hμ _ _ hτ hrate hb hjump hd tSeq mode x hx hadt
  exact ControlPaperLib.Stability.switched_adt_exponential_stability
    (vf := f) (V := V) (tSeq := tSeq) (mode := mode) (x := x)
    h₁ h₂ hμ hτ hrate hb hjump hd hx hadt

private noncomputable def shear (upper : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if upper then !![-1, 8 / 3; 0, -1] else !![-1, 0; 8 / 3, -1]

-- In each mode the driving coordinate has weight nine in the Lyapunov function.
private theorem shear_stable (upper : Bool) : ModeExponentialStability (shear upper) := by
  refine ⟨9, by norm_num, 1, by norm_num, ?_⟩
  intro a x hx t ht
  let i : Fin 2 := if upper then 0 else 1
  let j : Fin 2 := if upper then 1 else 0
  let V (z : Plane) := z i ^ 2 + 9 * z j ^ 2
  have bounds (z : Plane) : (∑ k, z k ^ 2) ≤ V z ∧ V z ≤ 9 * ∑ k, z k ^ 2 := by
    cases upper <;> simp [V, i, j, Fin.sum_univ_two] <;>
      constructor <;> nlinarith only [sq_nonneg (z 0), sq_nonneg (z 1)]
  let d (s : ℝ) := 2 * x s i * ((shear upper *ᵥ x s) i) +
    9 * (2 * x s j * ((shear upper *ᵥ x s) j))
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun r => V (x r)) (d s) (Ici 0) s := by
    have h := hasDerivWithinAt_pi.mp (hx.2 s hs)
    simpa [d, V] using ((h i).fun_pow 2).fun_add (((h j).fun_pow 2).const_mul 9)
  have hdec (s : ℝ) (_ : s ∈ Ici (0 : ℝ)) : d s ≤ -1 * V (x s) := by
    have hsq := sq_nonneg (3 * x s i - 8 * x s j)
    cases upper <;>
      norm_num [d, V, i, j, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hsq ⊢ <;>
      nlinarith only [hsq, sq_nonneg (x s 0), sq_nonneg (x s 1)]
  have he := exp_decay_on_Ici hd hdec t ht
  rw [hx.1] at he
  calc
    _ ≤ _ := (bounds (x t)).1.trans he
    _ ≤ _ := mul_le_mul_of_nonneg_left (bounds a).2 (Real.exp_pos _).le
    _ = _ := by ring

-- One unit of flow sends (1, 3) to (3, 1) times the gain, and conversely
-- for the transposed matrix. This also gives a lower bound between switches.
private noncomputable def gain : ℝ := 3 * Real.exp (-1)

private theorem gain_gt_one : 1 < gain := by
  rw [gain, Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
  exact Real.exp_one_lt_three

private noncomputable def shearArc (upper : Bool) (k : ℕ) (t : ℝ) : Plane :=
  let b := gain ^ k * Real.exp (k - t)
  let u := (1 + 8 * (t - k)) * b
  let v := 3 * b
  if upper then ![u, v] else ![v, u]

private theorem shearArc_deriv (upper : Bool) (k : ℕ) (t : ℝ) :
    HasDerivAt (shearArc upper k) (shear upper *ᵥ shearArc upper k t) t := by
  let b (s : ℝ) := gain ^ k * Real.exp (k - s)
  have hb : HasDerivAt b (-b t) t := by
    simpa [b] using (((hasDerivAt_id t).const_sub (k : ℝ)).exp.const_mul (gain ^ k))
  have hu := ((((hasDerivAt_id t).sub_const (k : ℝ)).const_mul 8).const_add 1).mul hb
  have hv := hb.const_mul 3
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  cases upper <;> constructor <;> first | apply hu.congr_deriv | apply hv.congr_deriv
  all_goals norm_num [b, shearArc, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

private theorem shearArc_join (upper : Bool) (k : ℕ) :
    shearArc (!upper) (k + 1) (↑(k + 1 : ℕ)) = shearArc upper k (↑(k + 1 : ℕ)) := by
  have he : (k : ℝ) - (↑k + 1) = -1 := by ring
  rw [funext_iff, Fin.forall_fin_two]
  cases upper <;> norm_num [shearArc, he, pow_succ, gain] <;> constructor <;> ring

private theorem shearArc_lower (upper : Bool) (k : ℕ) (t : ℝ) (ht : t ≤ (k : ℝ) + 1) :
    gain ^ k ≤ ∑ i, (shearArc upper k t i) ^ 2 := by
  let b := gain ^ k * Real.exp (k - t)
  have h₁ : 1 ≤ gain ^ k := one_le_pow₀ gain_gt_one.le
  have h₂ : gain ^ k ≤ 3 * b := by
    have he := Real.exp_le_exp.mpr (show -1 ≤ (k : ℝ) - t by linarith)
    have hfac : 1 ≤ 3 * Real.exp (k - t) :=
      gain_gt_one.le.trans (mul_le_mul_of_nonneg_left he (by norm_num))
    dsimp [b]
    linarith only [mul_le_mul_of_nonneg_left hfac (zero_le_one.trans h₁)]
  have hsq := h₂.trans (le_self_pow₀ (h₁.trans h₂) (by decide : (2 : ℕ) ≠ 0))
  cases upper <;> simp [shearArc, Fin.sum_univ_two]
  · exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem hurwitz_pair_fast_switching_instability_counterexample_proved :
    hurwitz_pair_fast_switching_instability_counterexample := by
  let mode : ℕ → Bool := Nat.rec true (fun _ p => !p)
  let x (t : ℝ) := shearArc (mode ⌊t⌋₊) ⌊t⌋₊ t
  have piece (k : ℕ) : EqOn x (shearArc (mode k) k) (Icc (k : ℝ) (↑(k + 1 : ℕ))) := by
    intro t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · have hk : ⌊t⌋₊ = k :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).mpr ⟨ht.1, by simpa using hlt⟩
      simp only [x, hk]
    · simp only [x, Nat.floor_natCast]
      exact shearArc_join (mode k) k
  have cont (n : ℕ) : ContinuousOn x (Icc 0 (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by simp : (n : ℝ) ≤ ↑(n + 1 : ℕ))]
      apply ih.union_of_isClosed _ isClosed_Icc isClosed_Icc
      apply ContinuousOn.congr _ (piece n)
      exact fun t _ => (shearArc_deriv _ _ t).continuousAt.continuousWithinAt
  refine ⟨shear true, shear false, shear_stable _, shear_stable _, 1, Nat.cast, mode,
    ![1, 3], x, zero_lt_one, fun k => (mul_one _).symm, fun _ => rfl, ?_, ?_,
    ⟨Nat.cast_zero, Nat.strictMono_cast, tendsto_natCast_atTop_atTop, ?_, ?_⟩, ?_⟩
  · intro hz
    have := congrFun hz 0
    norm_num at this
  · simp [x, mode, shearArc]
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact (cont n t ⟨ht, hn.le⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hn)))
  · intro k t ht
    apply ((shearArc_deriv (mode k) k t).hasDerivWithinAt.congr_of_mem
      (piece k) ht).congr_deriv
    rw [piece k ht]
    cases mode k <;> rfl
  · exact tendsto_atTop_mono (fun t => shearArc_lower (mode ⌊t⌋₊) ⌊t⌋₊ t
      (Nat.lt_floor_add_one t).le)
      ((tendsto_pow_atTop_atTop_of_one_lt gain_gt_one).comp tendsto_nat_floor_atTop)

section

attribute [local semireducible] Rat.add Rat.mul

private theorem converter_certificates (p : Bool) :
    (converterP p).verify = true ∧ (converterQ p).verify = true ∧
    (converterQ p).A = -((converterMatrix p)ᵀ * (converterP p).A +
      (converterP p).A * converterMatrix p) := by
  cases p <;> refine ⟨by decide, by decide, ratMatEq_sound ?_⟩ <;> decide

end

private noncomputable def converterEnergy (p : Bool) (z : Plane) : ℝ :=
  z ⬝ᵥ ((converterP p).realMatrix *ᵥ z)

private theorem converter_bounds (p q : Bool) (z : Plane) :
    (∑ i, (z i) ^ 2) ≤ converterEnergy p z ∧
    converterEnergy p z ≤ 2 * ∑ i, (z i) ^ 2 ∧
    converterEnergy q z ≤ 2 * converterEnergy p z ∧
    2 * converterEnergy p z ≤ z ⬝ᵥ ((converterQ p).realMatrix *ᵥ z) := by
  have bounds (r : Bool) : (∑ i, (z i) ^ 2) ≤ converterEnergy r z ∧
      converterEnergy r z ≤ 2 * ∑ i, (z i) ^ 2 ∧
      2 * converterEnergy r z ≤ z ⬝ᵥ ((converterQ r).realMatrix *ᵥ z) := by
    cases r <;>
      norm_num [converterEnergy, converterP, converterQ, diagonalCert, RatLDLT.realMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [sq_nonneg (z 0), sq_nonneg (z 1)]
  obtain ⟨hl, hu, hdec⟩ := bounds p
  exact ⟨hl, hu, (bounds q).2.1.trans (mul_le_mul_of_nonneg_left hl (by norm_num)), hdec⟩

-- Evaluate the Fréchet derivative along the line through z with velocity Fz.
private theorem converter_decay (p : Bool) (z : Plane) :
    ∃ D : Plane →L[ℝ] ℝ, HasFDerivAt (converterEnergy p) D z ∧
      D (ratMatReal (converterMatrix p) *ᵥ z) ≤ -2 * converterEnergy p z := by
  let F := ratMatReal (converterMatrix p)
  have heq : (converterQ p).realMatrix =
      -(Fᵀ * (converterP p).realMatrix + (converterP p).realMatrix * F) := by
    simpa only [ratMatReal_neg, ratMatReal_add, ratMatReal_mul, ratMatReal_transpose,
      ratMatReal_ldlt, F] using congrArg ratMatReal (converter_certificates p).2.2
  have hd : DifferentiableAt ℝ (converterEnergy p) z := by
    unfold converterEnergy Matrix.mulVec dotProduct
    fun_prop
  let u (s : ℝ) := z + s • (F *ᵥ z)
  have hu : HasDerivAt u (F *ᵥ z) 0 := by
    simpa [u] using (((hasDerivAt_id (0 : ℝ)).smul_const (F *ᵥ z)).const_add z)
  have h₀ : u 0 = z := by simp [u]
  have hline := RatLDLT.lyapunov_hasDerivAt _ _ F heq u 0 (by
    rw [h₀]
    exact hasDerivAt_pi.mp hu)
  have hD := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu h₀.symm).unique hline
  rw [h₀] at hD
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  rw [hD, neg_mul]
  exact neg_le_neg (converter_bounds p p z).2.2.2

theorem switched_power_converter_certified_adt_stability_proved :
    switched_power_converter_certified_adt_stability := by
  have hlog : Real.log 2 < 2 * (1 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨converter_certificates, converter_bounds, hlog, ?_⟩
  intro N₀ tSeq mode x hN hx hadt t ht
  -- Transport the trajectory to the Euclidean norm used by the energy bounds.
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let f (p : Bool) (z : EuclideanSpace ℝ (Fin 2)) :=
    e.symm (ratMatReal (converterMatrix p) *ᵥ e z)
  let V (p : Bool) := converterEnergy p ∘ e
  have hb (p : Bool) (z : EuclideanSpace ℝ (Fin 2)) :
      1 * ‖z‖ ^ 2 ≤ V p z ∧ V p z ≤ 2 * ‖z‖ ^ 2 := by
    rw [one_mul, EuclideanSpace.real_norm_sq_eq]
    exact ⟨(converter_bounds p p (e z)).1, (converter_bounds p p (e z)).2.1⟩
  have hjump (p q : Bool) (z : EuclideanSpace ℝ (Fin 2)) : V q z ≤ 2 * V p z :=
    (converter_bounds p q (e z)).2.2.1
  have hd (p : Bool) (z : EuclideanSpace ℝ (Fin 2)) :
      ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt (V p) D z ∧
        D (f p z) ≤ -2 * V p z := by
    obtain ⟨D, hD, hdec⟩ := converter_decay p (e z)
    exact ⟨_, hD.comp z e.hasFDerivAt, hdec⟩
  have hsol : IsSwitchedSolution f tSeq mode (e.symm ∘ x) := by
    obtain ⟨h₀, hmono, htop, hc, hdx⟩ := hx
    exact ⟨h₀, hmono, htop, e.symm.continuous.comp_continuousOn hc, fun k s hs =>
      e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hdx k s hs)⟩
  have h := (switched_average_dwell_time_exponential_stability_proved
    Bool (EuclideanSpace ℝ (Fin 2)) f V 1 2 2 2 N₀ 1 zero_lt_one (by norm_num)
    one_le_two (by norm_num) hN zero_lt_one hlog hb hjump hd tSeq mode _ hsol hadt).2 t ht
  simpa only [EuclideanSpace.real_norm_sq_eq, div_one, Function.comp_apply, e,
    PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp] using h

end Papers.SwitchedAverageDwellTime
