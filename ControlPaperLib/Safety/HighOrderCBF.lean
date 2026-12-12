import ControlPaperLib.Foundations.NagumoAndInvariance
import ControlPaperLib.Safety.ControlBarrierFunctions

/-! # High-order control barrier functions

The auxiliary functions follow Xiao and Belta's recursion on forward trajectories.
The last level is a pointwise constraint. Only the preceding levels need derivatives.
-/

set_option autoImplicit false

namespace ControlPaperLib.Safety

open Set Filter ControlPaperLib.Foundations
open scoped Matrix Topology

noncomputable section

/-- Extended class K on the whole real line, including negative barrier values. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  α 0 = 0 ∧ Continuous α ∧ StrictMono α

/-- The derivative form of the recursion `ψ_{k+1} = ψ'_k + α_k(ψ_k)`. -/
def IsHOCBFChain (r : ℕ) (α : Fin r → ℝ → ℝ) (ψ : Fin (r + 1) → ℝ → ℝ) : Prop :=
  ∀ k : Fin r, ∀ t ≥ 0, HasDerivWithinAt (ψ k.castSucc)
    (ψ k.succ t - α k (ψ k.castSucc t)) (Ici 0) t

/-- Linear gains give the factored exponential CBF recursion. -/
def IsLinearHOCBFChain (r : ℕ) (γ : Fin r → ℝ) (ψ : Fin (r + 1) → ℝ → ℝ) : Prop :=
  IsHOCBFChain r (fun k s => γ k * s) ψ

section Hierarchy

variable {r : ℕ} {α : Fin r → ℝ → ℝ} {γ : Fin r → ℝ} {ψ : Fin (r + 1) → ℝ → ℝ}

/-- A negative minimum on a compact time interval would have positive left derivative. -/
private theorem nonneg_of_extended_classK {a y z : ℝ → ℝ} (ha : IsExtendedClassK a)
    (hd : ∀ t ≥ 0, HasDerivWithinAt y (z t - a (y t)) (Ici 0) t)
    (hz : ∀ t ≥ 0, 0 ≤ z t) (h₀ : 0 ≤ y 0) : ∀ t ≥ 0, 0 ≤ y t := by
  intro t ht
  by_contra! hneg
  have hc : ContinuousOn y (Icc 0 t) :=
    fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc
  have hys : y s < 0 := (hmin (right_mem_Icc.mpr ht)).trans_lt hneg
  have hs₀ : 0 < s := hs.1.lt_of_ne fun e => hys.not_ge (e ▸ h₀)
  have hpos : 0 < z s - a (y s) :=
    sub_pos.mpr ((ha.2.2 hys).trans_le (ha.1.trans_le (hz s hs.1)))
  have hdleft := ((hd s hs.1).hasDerivAt (Ici_mem_nhds hs₀)).hasDerivWithinAt
    (s := Iio s)
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mp hdleft
  obtain ⟨u, hu, hsu⟩ := ((hsl.eventually_const_lt hpos).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT hs₀))).exists
  rw [slope_comm] at hu
  exact ((slope_pos_iff_of_le hsu.2.le).mp hu).not_ge
    (hmin ⟨hsu.1, hsu.2.le.trans hs.2⟩)

/-- Nonlinear gains require no Lipschitz hypothesis for preservation of the sign. -/
theorem hocbf_chain_nonneg_of_extended_classK (hα : ∀ k, IsExtendedClassK (α k))
    (hc : IsHOCBFChain r α ψ) (htop : ∀ t ≥ 0, 0 ≤ ψ (Fin.last r) t)
    (h₀ : ∀ k : Fin r, 0 ≤ ψ k.castSucc 0) :
    ∀ k : Fin (r + 1), ∀ t ≥ 0, 0 ≤ ψ k t :=
  Fin.reverseInduction htop fun k ih => nonneg_of_extended_classK (hα k) (hc k) ih (h₀ k)

/-- Descending exponential comparisons preserve every level, including the original
barrier at index zero. Sign preservation itself allows any real linear gains. -/
theorem hocbf_chain_nonneg (hc : IsLinearHOCBFChain r γ ψ)
    (htop : ∀ t ≥ 0, 0 ≤ ψ (Fin.last r) t) (h₀ : ∀ k : Fin r, 0 ≤ ψ k.castSucc 0) :
    ∀ k : Fin (r + 1), ∀ t ≥ 0, 0 ≤ ψ k t := by
  refine Fin.reverseInduction htop ?_
  intro k ih t ht
  apply (mul_nonneg (Real.exp_pos (-γ k * t)).le (h₀ k)).trans
  apply exp_lower_bound_on_Ici (γ := γ k) (hc k) _ t ht
  intro s hs
  change -γ k * ψ k.castSucc s ≤ ψ k.succ s - γ k * ψ k.castSucc s
  linarith only [ih s hs]

/-- Apply the factors `D + γ k` in order, with the right derivative at zero. -/
def ecbfOperator (γ : Fin r → ℝ) (y : ℝ → ℝ) : ℝ → ℝ :=
  (List.ofFn γ).foldl (fun f c t => derivWithin f (Ici 0) t + c * f t) y

private theorem ecbfOperator_succ {n : ℕ} (g : Fin (n + 1) → ℝ) (y : ℝ → ℝ) :
    ecbfOperator g y = fun t =>
      let w := ecbfOperator (fun i : Fin n => g i.castSucc) y
      derivWithin w (Ici 0) t + g (Fin.last n) * w t := by
  simp only [ecbfOperator, List.ofFn_succ' g, List.concat_eq_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- The final level is the iterated exponential CBF operator on the initial barrier. -/
theorem hocbf_chain_eq_ecbfOperator (hc : IsLinearHOCBFChain r γ ψ) :
    EqOn (ecbfOperator γ (ψ 0)) (ψ (Fin.last r)) (Ici 0) := by
  induction r with
  | zero => intro t _; rfl
  | succ n ih =>
    have hprev : IsLinearHOCBFChain n (fun i => γ i.castSucc) (fun i => ψ i.castSucc) :=
      fun i t ht => hc i.castSucc t ht
    have he := ih hprev
    rw [Fin.castSucc_zero] at he
    intro t ht
    rw [ecbfOperator_succ]
    have hd := (hc (Fin.last n) t ht).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (self_mem_nhdsWithin)) (he ht)
    dsimp only
    rw [hd.derivWithin (uniqueDiffOn_Ici _ _ ht), he ht, sub_add_cancel, Fin.succ_last]

/-- The characteristic polynomial evaluated at `s` is the multiplier of `exp (s t)`. -/
theorem ecbfOperator_exp (γ : Fin r → ℝ) (s : ℝ) :
    EqOn (ecbfOperator γ (fun t => Real.exp (s * t)))
      (fun t => (∏ i, (s + γ i)) * Real.exp (s * t)) (Ici 0) := by
  induction r with
  | zero => intro t _; simp [ecbfOperator]
  | succ n ih =>
    intro t ht
    let g := fun i : Fin n => γ i.castSucc
    have he := ih g
    have hd : HasDerivAt (fun u => Real.exp (s * u)) (Real.exp (s * t) * s) t := by
      simpa using ((hasDerivAt_id t).const_mul s).exp
    have hw := (hd.const_mul (∏ i, (s + g i))).hasDerivWithinAt.congr_of_eventuallyEq
      (he.eventuallyEq_of_mem self_mem_nhdsWithin) (he ht)
    rw [ecbfOperator_succ, Fin.prod_univ_castSucc]
    dsimp only
    rw [hw.derivWithin (uniqueDiffOn_Ici _ _ ht), he ht]
    dsimp only [g]
    ring

end Hierarchy


/-- Scalar second-order comparison, shared by the state-space and position barriers. -/
private theorem order2_comparison {y w q : ℝ → ℝ} {γ₀ γ₁ : ℝ}
    (hy : ∀ t ≥ 0, HasDerivWithinAt y (w t) (Ici 0) t)
    (hw : ∀ t ≥ 0, HasDerivWithinAt w (q t) (Ici 0) t)
    (h₀ : 0 ≤ y 0) (h₁ : 0 ≤ w 0 + γ₀ * y 0)
    (h₂ : ∀ t ≥ 0, 0 ≤ q t + (γ₀ + γ₁) * w t + γ₀ * γ₁ * y t) :
    ∀ t ≥ 0, 0 ≤ y t ∧ 0 ≤ w t + γ₀ * y t := by
  let ψ : Fin 3 → ℝ → ℝ := ![y, fun t => w t + γ₀ * y t,
    fun t => q t + (γ₀ + γ₁) * w t + γ₀ * γ₁ * y t]
  have hc : IsLinearHOCBFChain 2 ![γ₀, γ₁] ψ := by
    unfold IsLinearHOCBFChain IsHOCBFChain
    rw [Fin.forall_fin_two]
    constructor
    · intro t ht
      change HasDerivWithinAt y (w t + γ₀ * y t - γ₀ * y t) (Ici 0) t
      rw [add_sub_cancel_right]
      exact hy t ht
    · intro t ht
      change HasDerivWithinAt (fun s => w s + γ₀ * y s)
        (q t + (γ₀ + γ₁) * w t + γ₀ * γ₁ * y t - γ₁ * (w t + γ₀ * y t)) (Ici 0) t
      convert (hw t ht).fun_add ((hy t ht).const_mul γ₀) using 1
      ring
  have hs := hocbf_chain_nonneg hc h₂ (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)
  exact fun t ht => ⟨hs 0 t ht, hs 1 t ht⟩

section ControlAffine

variable {n m : ℕ} (sys : ControlAffineSystem n m)

/-- The row of input Lie derivatives, obtained by applying the differential to
each column of the control matrix. -/
def hocbfInputRow (D : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ := fun j => D x ((sys.g x)ᵀ j)

private theorem differential_dynamics (D : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    D x (sys.dynamics x u) = D x (sys.f x) + hocbfInputRow sys D x ⬝ᵥ u := by
  have hm : sys.g x *ᵥ u = ∑ j, u j • (sys.g x)ᵀ j := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, mul_comm]
  rw [ControlAffineSystem.dynamics, map_add, hm, map_sum]
  simp only [map_smul, smul_eq_mul, hocbfInputRow, dotProduct, mul_comm]

/-- For relative degree `r+1`, write the last state barrier as `H + R ∘ J`, with
`H = L_f^r h` and `J` the vector of lower drift derivatives. If every column of
`g` annihilates the lower derivatives, the input coefficient is exactly `L_g H`.
The nonlinear correction and the last gain only affect the drift term. -/
theorem hocbf_residual_affine {r : ℕ} {H : (Fin n → ℝ) → ℝ}
    {J : (Fin n → ℝ) → Fin r → ℝ} {R : (Fin r → ℝ) → ℝ}
    {DH : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    {DJ : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)} {DR : (Fin r → ℝ) →L[ℝ] ℝ}
    (x : Fin n → ℝ) (u : Fin m → ℝ) (a : ℝ → ℝ)
    (hH : HasFDerivAt H (DH x) x) (hJ : HasFDerivAt J DJ x)
    (hR : HasFDerivAt R DR (J x)) (hrel : ∀ j, DJ ((sys.g x)ᵀ j) = 0) :
    let b := H + R ∘ J
    fderiv ℝ b x (sys.dynamics x u) + a (b x) =
      hocbfInputRow sys DH x ⬝ᵥ u + (fderiv ℝ b x (sys.f x) + a (b x)) := by
  have hD := hH.add (hR.comp x hJ)
  have hzero : hocbfInputRow sys (fun _ => DR.comp DJ) x = 0 := by
    ext j
    simp [hocbfInputRow, hrel]
  dsimp only
  rw [hD.fderiv, add_apply, add_apply,
    differential_dynamics, differential_dynamics sys (fun _ => DR.comp DJ) x u, hzero,
    zero_dotProduct]
  ring

variable (h : (Fin n → ℝ) → ℝ) (Dh DLfh : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (γ₀ γ₁ : ℝ)

/-- Drift part of the second-order exponential CBF constraint. -/
def hocbfOrder2Drift (x : Fin n → ℝ) : ℝ :=
  DLfh x (sys.f x) + (γ₀ + γ₁) * Dh x (sys.f x) + γ₀ * γ₁ * h x

/-- The two initial state constraints for relative degree two. -/
def hocbfOrder2Set : Set (Fin n → ℝ) :=
  {x | 0 ≤ h x} ∩ {x | 0 ≤ Dh x (sys.f x) + γ₀ * h x}

variable {sys h Dh DLfh γ₀ γ₁}

/-- With `L_g h = 0`, the derivative of `h` is `L_f h` and the derivative of
`L_f h` is `L_f² h + L_g L_f h · u`. The affine constraint preserves both levels. -/
theorem hocbf_order2_forward_invariance {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hLf : ∀ z, HasFDerivAt (fun w => Dh w (sys.f w)) (DLfh z) z)
    (hrel : ∀ z, hocbfInputRow sys Dh z = 0)
    (hx : IsControlledSolutionIci sys.dynamics u x₀ x)
    (hinit : x₀ ∈ hocbfOrder2Set sys h Dh γ₀)
    (hr : ∀ t ≥ 0, 0 ≤ hocbfInputRow sys DLfh (x t) ⬝ᵥ u t +
      hocbfOrder2Drift sys h Dh DLfh γ₀ γ₁ (x t)) :
    ∀ t ≥ 0, x t ∈ hocbfOrder2Set sys h Dh γ₀ := by
  rw [← hx.1] at hinit
  apply order2_comparison (y := fun t => h (x t)) (w := fun t => Dh (x t) (sys.f (x t)))
    (q := fun t => DLfh (x t) (sys.dynamics (x t) (u t))) (γ₀ := γ₀) (γ₁ := γ₁)
    _ _ hinit.1 hinit.2
  · intro t ht
    rw [differential_dynamics]
    have hb := hr t ht
    unfold hocbfOrder2Drift at hb
    linarith only [hb]
  · intro t ht
    have hd := (hh (x t)).comp_hasDerivWithinAt t (hx.2 t ht)
    rw [differential_dynamics, hrel, zero_dotProduct, add_zero] at hd
    exact hd
  · exact fun t ht => (hLf _).comp_hasDerivWithinAt t (hx.2 t ht)


/-- Project the nominal feedback onto the single second-order affine constraint. -/
def hocbfOrder2SafetyFilter (sys : ControlAffineSystem n m) (h : (Fin n → ℝ) → ℝ)
    (Dh DLfh : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (γ₀ γ₁ : ℝ)
    (nom : (Fin n → ℝ) → Fin m → ℝ) (z : Fin n → ℝ) : Fin m → ℝ :=
  halfSpaceSafetyFilter (hocbfInputRow sys DLfh z)
    (hocbfOrder2Drift sys h Dh DLfh γ₀ γ₁ z) (nom z)

/-- With nonzero decoupling row and unrestricted inputs, the projected feedback
is pointwise feasible, minimizes the squared correction, and preserves both
superlevel sets along every forward solution of the resulting closed loop. -/
theorem hocbf_order2_safety_filter_feasible
    (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hLf : ∀ z, HasFDerivAt (fun w => Dh w (sys.f w)) (DLfh z) z)
    (hrel : ∀ z, hocbfInputRow sys Dh z = 0)
    (hrow : ∀ z, hocbfInputRow sys DLfh z ≠ 0)
    (γ₀ γ₁ : ℝ) (nom : (Fin n → ℝ) → Fin m → ℝ) :
    let a := hocbfInputRow sys DLfh
    let b := hocbfOrder2Drift sys h Dh DLfh γ₀ γ₁
    let κ := hocbfOrder2SafetyFilter sys h Dh DLfh γ₀ γ₁ nom
    (∀ z, 0 ≤ a z ⬝ᵥ κ z + b z) ∧
    (∀ z v, 0 ≤ a z ⬝ᵥ v + b z →
      (∑ i, (κ z i - nom z i)^2) ≤ ∑ i, (v i - nom z i)^2) ∧
    IsForwardInvariant (fun z => sys.dynamics z (κ z)) (hocbfOrder2Set sys h Dh γ₀) := by
  intro a b κ
  have hf (z) : 0 ≤ a z ⬝ᵥ κ z + b z := halfSpaceSafetyFilter_feasible (hrow z)
  refine ⟨hf, fun z v hv => halfSpaceSafetyFilter_minimal_norm (hrow z) v hv, ?_⟩
  intro x₀ hinit x hx
  exact hocbf_order2_forward_invariance (u := κ ∘ x) (γ₁ := γ₁)
    hh hLf hrel hx hinit (fun t _ => hf (x t))

end ControlAffine

section DoubleIntegrator

variable {p v u : ℝ → ℝ} {pMax γ₀ γ₁ : ℝ}

/-- Position barrier for `p' = v`, `v' = u`. Applies to all real gains `γ₀, γ₁`
(in particular all positive gains). The velocity bound is the first auxiliary
superlevel condition. -/
theorem double_integrator_hocbf_position
    (hp : ∀ t ≥ 0, HasDerivWithinAt p (v t) (Ici 0) t)
    (hv : ∀ t ≥ 0, HasDerivWithinAt v (u t) (Ici 0) t)
    (h₀ : p 0 ≤ pMax) (h₁ : 0 ≤ -v 0 + γ₀ * (pMax - p 0))
    (hu : ∀ t ≥ 0, u t ≤ (γ₀ + γ₁) * (-v t) + γ₀ * γ₁ * (pMax - p t)) :
    ∀ t ≥ 0, p t ≤ pMax ∧ v t ≤ γ₀ * (pMax - p t) := by
  have hs := order2_comparison (y := fun s => pMax - p s) (w := fun s => -v s)
    (q := fun s => -u s) (γ₀ := γ₀) (γ₁ := γ₁) (fun t ht => (hp t ht).const_sub pMax)
    (fun t ht => (hv t ht).neg) (sub_nonneg.mpr h₀) h₁ (fun t ht => by linarith only [hu t ht])
  intro t ht
  obtain ⟨hpos, hvel⟩ := hs t ht
  exact ⟨sub_nonneg.mp hpos, by linarith only [hvel]⟩

/-- For position limit zero, initial position `-1`, speed `4`, and unit gains,
the first auxiliary value is `-3`. Even the strongest braking allowed by
`u ≥ -7` forces a violation by time `1/2`. -/
theorem double_integrator_braking_violation
    (hp : ∀ t ≥ 0, HasDerivWithinAt p (v t) (Ici 0) t)
    (hv : ∀ t ≥ 0, HasDerivWithinAt v (u t) (Ici 0) t)
    (hp₀ : p 0 = -1) (hv₀ : v 0 = 4) (hu : ∀ t ≥ 0, -7 ≤ u t) :
    1 / 8 ≤ p (1 / 2) := by
  have hvlow : ∀ t ≥ 0, 0 ≤ v t + 7 * t - 4 := by
    apply nonneg_of_exp_lower_bound_on_Ici (γ := 0) (d := fun t => u t + 7 * 1)
    · exact fun t ht => ((hv t ht).fun_add
        ((hasDerivWithinAt_id t (Ici 0)).const_mul 7)).sub_const 4
    · intro t ht
      linarith only [hu t ht]
    · norm_num [hv₀]
  have hpLow : ∀ t ≥ 0, 0 ≤ p t + 7 / 2 * t ^ 2 - 4 * t + 1 := by
    apply nonneg_of_exp_lower_bound_on_Ici (γ := 0)
      (d := fun t => v t + 7 / 2 * (2 * t) - 4 * 1)
    · intro t ht
      have hid := hasDerivWithinAt_id t (Ici (0 : ℝ))
      have hsq : HasDerivWithinAt (fun s => s ^ 2) (2 * t) (Ici 0) t := by
        simpa [pow_two, two_mul] using hid.fun_mul hid
      exact (((hp t ht).fun_add (hsq.const_mul (7 / 2))).fun_sub (hid.const_mul 4)).add_const 1
    · intro t ht
      linarith only [hvlow t ht]
    · norm_num [hp₀]
  linarith only [hpLow (1 / 2) (by norm_num)]


/-- An explicit trajectory with `|u| ≤ 7` satisfies the unit-gain terminal
constraint with equality for all forward times. It starts strictly inside
the position limit zero, violates the auxiliary initial condition, and exits. -/
theorem double_integrator_hocbf_counterexample :
    let p := fun t : ℝ => (3 * t - 1) * Real.exp (-t)
    let v := fun t : ℝ => (4 - 3 * t) * Real.exp (-t)
    let u := fun t : ℝ => (3 * t - 7) * Real.exp (-t)
    (∀ t ≥ 0, HasDerivWithinAt p (v t) (Ici 0) t) ∧
    (∀ t ≥ 0, HasDerivWithinAt v (u t) (Ici 0) t) ∧
    (∀ t ≥ 0, |u t| ≤ 7) ∧
    (∀ t ≥ 0, u t = (1 + 1) * (-v t) + 1 * 1 * (0 - p t)) ∧
    p 0 < 0 ∧ -v 0 + 1 * (0 - p 0) < 0 ∧ 0 < p (1 / 2) := by
  intro p v u
  have hp (t : ℝ) (_ : 0 ≤ t) : HasDerivWithinAt p (v t) (Ici 0) t := by
    have hid := hasDerivAt_id' t
    convert ((((hid.const_mul 3).sub_const 1).fun_mul hid.neg.exp).hasDerivWithinAt
      (s := Ici 0)) using 1
    dsimp only [v, Pi.neg_apply]
    ring
  have hv (t : ℝ) (_ : 0 ≤ t) : HasDerivWithinAt v (u t) (Ici 0) t := by
    have hid := hasDerivAt_id' t
    convert ((((hid.const_mul 3).const_sub 4).fun_mul hid.neg.exp).hasDerivWithinAt
      (s := Ici 0)) using 1
    dsimp only [u, Pi.neg_apply]
    ring
  have hu (t : ℝ) (ht : 0 ≤ t) : |u t| ≤ 7 := by
    rw [show u t = (3 * t - 7) / Real.exp t by simp [u, Real.exp_neg, div_eq_mul_inv],
      abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _), abs_le]
    constructor <;> linarith only [ht, Real.add_one_le_exp t]
  refine ⟨hp, hv, hu, fun t _ => ?_, by norm_num [p], by norm_num [p, v], ?_⟩
  · dsimp only [u, v, p]
    ring
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
      (double_integrator_braking_violation hp hv (by norm_num [p]) (by norm_num [v])
        (fun t ht => (abs_le.mp (hu t ht)).1))

end DoubleIntegrator

end

end ControlPaperLib.Safety
