import ControlPaperLib.Composition.Dissipativity
import ControlPaperLib.Foundations.LinearControl
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Finite-horizon L₂ gain, Hamilton–Jacobi inequalities and feedback

The half-supply convention uses storage V and initial bias 2 V(x₀). In the full-supply
convention the storage is doubled, giving the coefficient 1/(4γ²) in the HJI.
The feedback estimates apply to any trajectories satisfying the port equations.

Reference: A. van der Schaft, L₂-Gain and Passivity Techniques in Nonlinear Control (2017).
-/

set_option autoImplicit false

namespace ControlPaperLib.Composition

open ControlPaperLib.Foundations Matrix MeasureTheory Set
open scoped Matrix

noncomputable section

variable {n m p : ℕ} {γ bias : ℝ} {w : ℝ → Fin m → ℝ} {y : ℝ → Fin p → ℝ}

/-- Integrability of the squared Euclidean norm on each forward time interval. -/
def HasLocallyIntegrableEnergy (u : ℝ → Fin m → ℝ) : Prop :=
  ∀ T ≥ 0, IntervalIntegrable (fun t => u t ⬝ᵥ u t) volume 0 T

theorem hasLocallyIntegrableEnergy_of_continuousOn (hw : ContinuousOn w (Ici 0)) :
    HasLocallyIntegrableEnergy w := by
  intro T hT
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  have hc := continuousOn_pi.mp (hw.mono (Icc_subset_Ici_self (a := T)))
  exact continuousOn_finsetSum _ fun i _ => (hc i).fun_mul (hc i)

/-- Energy gain with an additive allowance for initial storage. -/
def HasFiniteL2Gain (γ bias : ℝ) (w : ℝ → Fin m → ℝ) (y : ℝ → Fin p → ℝ) : Prop :=
  ∀ T ≥ 0, (∫ t in (0 : ℝ)..T, y t ⬝ᵥ y t) ≤
    γ ^ 2 * (∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t) + bias

section Dissipation

variable {V : ℝ → ℝ}

/-- For transitions indexed by a control segment, the storage condition for the
integrated L₂ supply is exactly the energy inequality with terminal storage. -/
theorem isStorageFunction_l2_iff {X U : Type*} (f : X → U → X) (S : X → ℝ)
    (T : X → U → ℝ) (w : X → U → ℝ → Fin m → ℝ) (y : X → U → ℝ → Fin p → ℝ)
    (hw : ∀ z u, IntervalIntegrable (fun t => w z u t ⬝ᵥ w z u t) volume 0 (T z u))
    (hy : ∀ z u, IntervalIntegrable (fun t => y z u t ⬝ᵥ y z u t) volume 0 (T z u)) :
    IsStorageFunction f (fun z u => ∫ t in (0 : ℝ)..T z u,
      γ ^ 2 * (w z u t ⬝ᵥ w z u t) - y z u t ⬝ᵥ y z u t) S ↔
    (∀ z, 0 ≤ S z) ∧ ∀ z u, S (f z u) + (∫ t in (0 : ℝ)..T z u, y z u t ⬝ᵥ y z u t) ≤
      S z + γ ^ 2 * (∫ t in (0 : ℝ)..T z u, w z u t ⬝ᵥ w z u t) := by
  simp only [IsStorageFunction]
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun u => ?_
  rw [intervalIntegral.integral_sub ((hw z u).const_mul (γ ^ 2)) (hy z u),
    intervalIntegral.integral_const_mul]
  constructor <;> intro h <;> linarith only [h]

/-- Full supply rate, retaining both endpoint storage values. -/
theorem l2_dissipation_integral (hw : HasLocallyIntegrableEnergy w)
    (hy : HasLocallyIntegrableEnergy y)
    (hd : SatisfiesDissipation V (fun t => γ ^ 2 * (w t ⬝ᵥ w t) - y t ⬝ᵥ y t))
    {T : ℝ} (hT : 0 ≤ T) :
    V T - V 0 ≤ γ ^ 2 * (∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t) -
      ∫ t in (0 : ℝ)..T, y t ⬝ᵥ y t := by
  have hi := (hw T hT).const_mul (γ ^ 2)
  have h := hd.sub_le_integral le_rfl hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hi.sub (hy T hT)))
  rwa [intervalIntegral.integral_sub hi (hy T hT), intervalIntegral.integral_const_mul] at h

theorem l2Gain_bound_of_hji_dissipation (hw : HasLocallyIntegrableEnergy w)
    (hy : HasLocallyIntegrableEnergy y) (hV : ∀ t ≥ 0, 0 ≤ V t)
    (hd : SatisfiesDissipation V (fun t => γ ^ 2 * (w t ⬝ᵥ w t) - y t ⬝ᵥ y t)) :
    HasFiniteL2Gain γ (V 0) w y := by
  intro T hT
  linarith only [l2_dissipation_integral hw hy hd hT, hV T hT]

theorem l2Gain_bound_of_dissipation (hw : HasLocallyIntegrableEnergy w)
    (hy : HasLocallyIntegrableEnergy y) (hV : ∀ t ≥ 0, 0 ≤ V t)
    (hd : SatisfiesDissipation V
      (fun t => (1 / 2 : ℝ) * (γ ^ 2 * (w t ⬝ᵥ w t) - y t ⬝ᵥ y t))) :
    HasFiniteL2Gain γ (2 * V 0) w y := by
  apply l2Gain_bound_of_hji_dissipation (V := fun t => 2 * V t) hw hy
    (fun t ht => mul_nonneg (by norm_num) (hV t ht))
  intro t ht
  obtain ⟨d, hd', hle⟩ := hd t ht
  exact ⟨_, hd'.const_mul 2, by linarith only [hle]⟩

end Dissipation

private theorem energy_nonneg (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Complete the square in the input using the residual z - γ²u. -/
private theorem input_bound (hγ : 0 < γ) (z u : Fin m → ℝ) :
    2 * (z ⬝ᵥ u) ≤ (1 / γ ^ 2) * (z ⬝ᵥ z) + γ ^ 2 * (u ⬝ᵥ u) := by
  have hs := energy_nonneg (z - γ ^ 2 • u)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm u z] at hs
  field_simp
  linarith only [hs]

section Nonlinear

variable {f gradV : (Fin n → ℝ) → Fin n → ℝ}
  {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : (Fin n → ℝ) → Fin p → ℝ}
  {V : (Fin n → ℝ) → ℝ} {x : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}

/-- The gradient represents the Fréchet derivative in the coordinate pairing. -/
def HasStorageGradient (V : (Fin n → ℝ) → ℝ) (gradV : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ z, ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt V L z ∧ ∀ v, L v = gradV z ⬝ᵥ v

theorem nonlinear_hji_dissipation (hγ : 0 < γ) (hgrad : HasStorageGradient V gradV)
    (hji : ∀ z, gradV z ⬝ᵥ f z + (1 / (2 * γ ^ 2)) *
      (((g z)ᵀ *ᵥ gradV z) ⬝ᵥ ((g z)ᵀ *ᵥ gradV z)) + 1 / 2 * (h z ⬝ᵥ h z) ≤ 0)
    (hx : IsControlledSolutionIci (fun z u => f z + g z *ᵥ u) w x₀ x) :
    SatisfiesDissipation (V ∘ x)
      (fun t => (1 / 2 : ℝ) * (γ ^ 2 * (w t ⬝ᵥ w t) - h (x t) ⬝ᵥ h (x t))) := by
  intro t ht
  obtain ⟨L, hL, hpair⟩ := hgrad (x t)
  refine ⟨_, hL.comp_hasDerivWithinAt t (hx.2 t ht), ?_⟩
  rw [hpair, dotProduct_add, ← dotProduct_transpose_mulVec (g (x t)), dotProduct_comm (w t)]
  have hj := hji (x t)
  rw [show 1 / (2 * γ ^ 2) = (1 / 2 : ℝ) * (1 / γ ^ 2) by ring] at hj
  linarith only [hj, input_bound hγ ((g (x t))ᵀ *ᵥ gradV (x t)) (w t)]

theorem nonlinear_hji_l2Gain (hγ : 0 < γ) (hV : ∀ z, 0 ≤ V z)
    (hgrad : HasStorageGradient V gradV)
    (hji : ∀ z, gradV z ⬝ᵥ f z + (1 / (2 * γ ^ 2)) *
      (((g z)ᵀ *ᵥ gradV z) ⬝ᵥ ((g z)ᵀ *ᵥ gradV z)) + 1 / 2 * (h z ⬝ᵥ h z) ≤ 0)
    (hx : IsControlledSolutionIci (fun z u => f z + g z *ᵥ u) w x₀ x)
    (hw : HasLocallyIntegrableEnergy w) (hy : HasLocallyIntegrableEnergy (h ∘ x)) :
    HasFiniteL2Gain γ (2 * V (x 0)) w (h ∘ x) :=
  l2Gain_bound_of_dissipation (V := V ∘ x) hw hy (fun t _ => hV (x t))
    (nonlinear_hji_dissipation hγ hgrad hji hx)

/-- Full-supply HJI at zero initial storage, obtained by halving the storage. -/
theorem nonlinear_hji_l2Gain_zero (hγ : 0 < γ) (hV : ∀ z, 0 ≤ V z) (hzero : V 0 = 0)
    (hgrad : HasStorageGradient V gradV)
    (hji : ∀ z, gradV z ⬝ᵥ f z + (1 / (4 * γ ^ 2)) *
      (((g z)ᵀ *ᵥ gradV z) ⬝ᵥ ((g z)ᵀ *ᵥ gradV z)) + h z ⬝ᵥ h z ≤ 0)
    (hx : IsControlledSolutionIci (fun z u => f z + g z *ᵥ u) w 0 x)
    (hw : HasLocallyIntegrableEnergy w) (hy : HasLocallyIntegrableEnergy (h ∘ x)) :
    HasFiniteL2Gain γ 0 w (h ∘ x) := by
  have hhalf : HasStorageGradient (fun z => 1 / 2 * V z) (fun z => (1 / 2 : ℝ) • gradV z) := by
    intro z
    obtain ⟨L, hL, hpair⟩ := hgrad z
    refine ⟨_, hL.const_mul (1 / 2), fun v => ?_⟩
    rw [smul_dotProduct, ← hpair]
    rfl
  have hgain := nonlinear_hji_l2Gain hγ (fun z => mul_nonneg (by norm_num) (hV z))
    hhalf (f := f) (g := g) (h := h) (by
      intro z
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hj := hji z
      rw [show 1 / (4 * γ ^ 2) = (1 / 2 : ℝ) * (1 / (2 * γ ^ 2)) by ring] at hj
      linarith only [hj]) hx hw hy
  simpa only [hx.1, hzero, mul_zero] using hgain

end Nonlinear

section Linear

variable {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin p) (Fin n) ℝ} {x : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ}

private theorem symmetric_pairing (hP : Pᵀ = P) (v z : Fin n → ℝ) :
    v ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ v) := by
  simpa only [hP] using dotProduct_transpose_mulVec P v z

private theorem input_pairing (hP : Pᵀ = P) (z : Fin n → ℝ) (u : Fin m → ℝ) :
    z ⬝ᵥ (P *ᵥ (B *ᵥ u)) = (Bᵀ *ᵥ (P *ᵥ z)) ⬝ᵥ u := by
  rw [symmetric_pairing hP, dotProduct_comm (B *ᵥ u), ← dotProduct_transpose_mulVec,
    dotProduct_comm u]

/-- Eliminate the input in the bounded real inequality. Equality in the square
completion is attained at u = γ⁻² Bᵀ P z. -/
theorem brl_riccati_iff (hγ : 0 < γ) (hP : Pᵀ = P) :
    (∀ z, z ⬝ᵥ ((Aᵀ * P + P * A + (1 / γ ^ 2) • (P * B * Bᵀ * P) + Cᵀ * C) *ᵥ z) ≤ 0) ↔
    ∀ z u, 2 * (z ⬝ᵥ (P *ᵥ (A *ᵥ z + B *ᵥ u))) + (C *ᵥ z) ⬝ᵥ (C *ᵥ z) -
      γ ^ 2 * (u ⬝ᵥ u) ≤ 0 := by
  refine forall_congr' fun z => ?_
  simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec A, dotProduct_transpose_mulVec C,
    input_pairing (B := B) hP, dotProduct_comm (P *ᵥ z) (A *ᵥ z),
    symmetric_pairing hP (A *ᵥ z) z]
  constructor
  · intro hr u
    linarith only [hr, input_bound hγ (Bᵀ *ᵥ (P *ᵥ z)) u]
  · intro hl
    have ho := hl ((1 / γ ^ 2) • (Bᵀ *ᵥ (P *ᵥ z)))
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at ho
    field_simp at ho ⊢
    linarith only [ho]

private theorem quadratic_derivative (hP : Pᵀ = P) {v : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v (Ici 0) t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (2 * (x t ⬝ᵥ (P *ᵥ v))) (Ici 0) t := by
  have hi := hasDerivWithinAt_pi.mp hx
  have hPx (i : Fin n) :
      HasDerivWithinAt (fun s => (P *ᵥ x s) i) ((P *ᵥ v) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  rw [two_mul]
  nth_rw 1 [symmetric_pairing hP (x t) v]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hPx i)

/-- With the full supply rate the initial bias equals the quadratic storage. -/
theorem linear_brl_l2Gain_initial_storage (hP : Pᵀ = P) (hpos : ∀ z, 0 ≤ z ⬝ᵥ (P *ᵥ z))
    (hlmi : ∀ z u, 2 * (z ⬝ᵥ (P *ᵥ (A *ᵥ z + B *ᵥ u))) + (C *ᵥ z) ⬝ᵥ (C *ᵥ z) -
      γ ^ 2 * (u ⬝ᵥ u) ≤ 0)
    (hx : IsControlledSolutionIci (fun z u => A *ᵥ z + B *ᵥ u) w x₀ x)
    (hw : HasLocallyIntegrableEnergy w) :
    HasFiniteL2Gain γ (x 0 ⬝ᵥ (P *ᵥ x 0)) w (fun t => C *ᵥ x t) := by
  have hc : ContinuousOn x (Ici 0) := fun t ht => (hx.2 t ht).continuousWithinAt
  apply l2Gain_bound_of_hji_dissipation (V := fun t => x t ⬝ᵥ (P *ᵥ x t)) hw _
    (fun t _ => hpos (x t))
  · intro t ht
    exact ⟨_, quadratic_derivative hP (hx.2 t ht), by linarith only [hlmi (x t) (w t)]⟩
  · apply hasLocallyIntegrableEnergy_of_continuousOn
    exact continuousOn_pi.mpr fun i => continuousOn_finsetSum Finset.univ fun j _ =>
      (continuousOn_const (c := C i j)).fun_mul (continuousOn_pi.mp hc j)

theorem linear_brl_l2Gain (_hγ : 0 < γ) (hP : Pᵀ = P) (hpos : ∀ z, 0 ≤ z ⬝ᵥ (P *ᵥ z))
    (hlmi : ∀ z u, 2 * (z ⬝ᵥ (P *ᵥ (A *ᵥ z + B *ᵥ u))) + (C *ᵥ z) ⬝ᵥ (C *ᵥ z) -
      γ ^ 2 * (u ⬝ᵥ u) ≤ 0)
    (hx : IsControlledSolutionIci (fun z u => A *ᵥ z + B *ᵥ u) w x₀ x)
    (hw : HasLocallyIntegrableEnergy w) :
    HasFiniteL2Gain γ (2 * (x 0 ⬝ᵥ (P *ᵥ x 0))) w (fun t => C *ᵥ x t) := by
  intro T hT
  exact (linear_brl_l2Gain_initial_storage hP hpos hlmi hx hw T hT).trans
    (add_le_add_right (by linarith only [hpos (x 0)]) _)

theorem linear_brl_l2Gain_of_riccati (hγ : 0 < γ) (hP : Pᵀ = P)
    (hpos : ∀ z, 0 ≤ z ⬝ᵥ (P *ᵥ z))
    (hr : ∀ z, z ⬝ᵥ ((Aᵀ * P + P * A + (1 / γ ^ 2) • (P * B * Bᵀ * P) + Cᵀ * C) *ᵥ z) ≤ 0)
    (hx : IsControlledSolutionIci (fun z u => A *ᵥ z + B *ᵥ u) w x₀ x)
    (hw : HasLocallyIntegrableEnergy w) :
    HasFiniteL2Gain γ (2 * (x 0 ⬝ᵥ (P *ᵥ x 0))) w (fun t => C *ᵥ x t) :=
  linear_brl_l2Gain hγ hP hpos ((brl_riccati_iff hγ hP).mp hr) hx hw

end Linear

section Feedback

/-- Euclidean L₂ norm on the interval from zero to T, for T ≥ 0. -/
def finiteL2Norm (u : ℝ → Fin m → ℝ) (T : ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t)

private theorem integral_energy_nonneg (u : ℝ → Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t :=
  intervalIntegral.integral_nonneg hT fun _ _ => energy_nonneg _

theorem HasFiniteL2Gain.norm_le (hg : HasFiniteL2Gain γ bias w y) (hγ : 0 ≤ γ)
    {T : ℝ} (hT : 0 ≤ T) :
    finiteL2Norm y T ≤ γ * finiteL2Norm w T + Real.sqrt bias := by
  have hb : 0 ≤ bias := by simpa using hg 0 le_rfl
  unfold finiteL2Norm
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (hg T hT).trans ?_⟩
  rw [add_sq, mul_pow, Real.sq_sqrt (integral_energy_nonneg w hT), Real.sq_sqrt hb]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private theorem sqrt_triangle_of_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ s, 0 ≤ a * (s * s) + (c - a - b) * s + b) :
    Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hcross : c - a - b ≤ 2 * Real.sqrt a * Real.sqrt b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith only [hd]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [hcross]

/-- Integrate the nonnegative square of s r + v for arbitrary real s.
The discriminant argument also covers vanishing energy of either summand. -/
theorem finiteL2Norm_le_add {r v : ℝ → Fin m → ℝ} (hw : HasLocallyIntegrableEnergy w)
    (hr : HasLocallyIntegrableEnergy r) (hv : HasLocallyIntegrableEnergy v)
    (heq : ∀ t ≥ 0, w t = r t + v t) {T : ℝ} (hT : 0 ≤ T) :
    finiteL2Norm w T ≤ finiteL2Norm r T + finiteL2Norm v T := by
  apply sqrt_triangle_of_quadratic (integral_energy_nonneg r hT) (integral_energy_nonneg v hT)
  intro s
  have hi := ((hw T hT).sub (hr T hT)).sub (hv T hT)
  have hk := (hr T hT).mul_const (s * s)
  rw [← intervalIntegral.integral_sub (hw T hT) (hr T hT),
    ← intervalIntegral.integral_sub ((hw T hT).sub (hr T hT)) (hv T hT),
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add hk (hi.mul_const s),
    ← intervalIntegral.integral_add (hk.add (hi.mul_const s)) (hv T hT)]
  apply intervalIntegral.integral_nonneg hT
  intro t ht
  rw [heq t ht.1]
  have hs := energy_nonneg (s • r t + v t)
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hs ⊢
  linarith only [hs]

private theorem eliminate_feedback {a b u v r s c d : ℝ} (ha : 0 ≤ a) (hab : a * b < 1)
    (hu : u ≤ a * (r + v) + c) (hv : v ≤ b * (s + u) + d) :
    u ≤ 1 / (1 - a * b) * (a * r + a * b * s + c + a * d) := by
  rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hab)]
  linarith only [hu, mul_le_mul_of_nonneg_left hv ha]

/-- Small gain for a pair of interconnected trajectories of possibly different
port dimensions. The gain product controls both outputs on every finite horizon. -/
theorem l2_small_gain_feedback {γ₁ γ₂ b₁ b₂ : ℝ} {r₁ w₁ y₂ : ℝ → Fin m → ℝ}
    {r₂ w₂ y₁ : ℝ → Fin p → ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hloop : γ₁ * γ₂ < 1)
    (hg₁ : HasFiniteL2Gain γ₁ b₁ w₁ y₁) (hg₂ : HasFiniteL2Gain γ₂ b₂ w₂ y₂)
    (hw₁ : HasLocallyIntegrableEnergy w₁) (hw₂ : HasLocallyIntegrableEnergy w₂)
    (hr₁ : HasLocallyIntegrableEnergy r₁) (hr₂ : HasLocallyIntegrableEnergy r₂)
    (hy₁ : HasLocallyIntegrableEnergy y₁) (hy₂ : HasLocallyIntegrableEnergy y₂)
    (heq₁ : ∀ t ≥ 0, w₁ t = r₁ t + y₂ t) (heq₂ : ∀ t ≥ 0, w₂ t = r₂ t + y₁ t)
    {T : ℝ} (hT : 0 ≤ T) :
    finiteL2Norm y₁ T ≤ 1 / (1 - γ₁ * γ₂) *
      (γ₁ * finiteL2Norm r₁ T + γ₁ * γ₂ * finiteL2Norm r₂ T + Real.sqrt b₁ + γ₁ * Real.sqrt b₂) ∧
    finiteL2Norm y₂ T ≤ 1 / (1 - γ₁ * γ₂) *
      (γ₂ * finiteL2Norm r₂ T + γ₂ * γ₁ * finiteL2Norm r₁ T + Real.sqrt b₂ + γ₂ * Real.sqrt b₁) := by
  have h₁ := (hg₁.norm_le hγ₁ hT).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (finiteL2Norm_le_add hw₁ hr₁ hy₂ heq₁ hT) hγ₁) _)
  have h₂ := (hg₂.norm_le hγ₂ hT).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (finiteL2Norm_le_add hw₂ hr₂ hy₁ heq₂ hT) hγ₂) _)
  refine ⟨eliminate_feedback hγ₁ hloop h₁ h₂, ?_⟩
  rw [mul_comm γ₁ γ₂] at hloop ⊢
  exact eliminate_feedback hγ₂ hloop h₂ h₁

end Feedback

end
end ControlPaperLib.Composition
