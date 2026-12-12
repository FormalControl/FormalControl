import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Foundations.GronwallAndComparison
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Quadratic certificates for uncertainty, sector nonlinearities, and disturbances -/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open ControlPaperLib.Foundations Matrix Set
open scoped BigOperators

noncomputable section

variable {n m N : ℕ}

/-- A nonnegative multiplier transfers a sublevel constraint. -/
theorem s_procedure_sufficient {X : Type*} {f g : X → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ∀ x, f x ≤ τ * g x) (x : X) (hx : g x ≤ 0) : f x ≤ 0 :=
  (h x).trans (mul_nonpos_of_nonneg_of_nonpos hτ hx)

/-- The quadratic S-procedure, with both constraints written as superlevel sets. -/
theorem s_procedure_quadratic {M N : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ∀ x, 0 ≤ x ⬝ᵥ ((M - τ • N) *ᵥ x))
    (x : Fin n → ℝ) (hx : 0 ≤ x ⬝ᵥ (N *ᵥ x)) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hle := h x
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle
  exact (mul_nonneg hτ hx).trans (sub_nonneg.mp hle)

/-- Ordering quadratic forms reverses inclusion of their equal-level ellipsoids. -/
theorem ellipsoid_subset_of_matrix_le {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (h : ∀ x, x ⬝ᵥ (P₁ *ᵥ x) ≤ x ⬝ᵥ (P₂ *ᵥ x)) :
    {x | x ⬝ᵥ (P₂ *ᵥ x) ≤ r} ⊆ {x | x ⬝ᵥ (P₁ *ᵥ x) ≤ r} :=
  fun x hx => (h x).trans hx

def IsConvexCombination (α : Fin N → ℝ) : Prop := (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

def polytopicMatrix (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : Fin N → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ∑ i, α i • A i

variable {P : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
  {c₁ c₂ q₀ : ℝ}

private theorem energy_deriv (hsym : Pᵀ = P) {s : ℝ} {v : Fin n → ℝ}
    (hx : HasDerivWithinAt x v (Ici 0) s) :
    HasDerivWithinAt (fun t => x t ⬝ᵥ (P *ᵥ x t)) (2 * (x s ⬝ᵥ (P *ᵥ v))) (Ici 0) s := by
  have hi := hasDerivWithinAt_pi.mp hx
  have hP (i : Fin n) : HasDerivWithinAt (fun t => (P *ᵥ x t) i) ((P *ᵥ v) i) (Ici 0) s :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  have hcross := dotProduct_transpose_mulVec P v (x s)
  rw [hsym] at hcross
  rw [two_mul]
  conv in (x s ⬝ᵥ (P *ᵥ v)) + _ => lhs; rw [← hcross]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hP i)

private theorem lyapunov_rate (hc₂ : 0 < c₂) (hq : 0 ≤ q₀) {V E : ℝ}
    (hu : V ≤ c₂ * E) : q₀ / c₂ * V ≤ q₀ * E := by
  calc
    _ ≤ q₀ / c₂ * (c₂ * E) := mul_le_mul_of_nonneg_left hu (div_nonneg hq hc₂.le)
    _ = _ := by field_simp

private theorem quadratic_decay (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : 0 < q₀) (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
      v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    {v : ℝ → Fin n → ℝ} (hinit : x 0 = a)
    (hd : ∀ s ≥ 0, HasDerivWithinAt x (v s) (Ici 0) s)
    (hdiss : ∀ s ≥ 0, 2 * (x s ⬝ᵥ (P *ᵥ v s)) ≤ -q₀ * ∑ i, (x s i)^2)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (a i)^2 := by
  have h := exp_decay_on_Ici (k := -(q₀ / c₂)) (fun s hs => energy_deriv hsym (hd s hs))
    (fun s hs => by linarith only [hdiss s hs, lyapunov_rate hc₂ hq.le (hP (x s)).2]) t ht
  rw [hinit] at h
  have hb := (hP (x t)).1.trans (h.trans (mul_le_mul_of_nonneg_left (hP a).2 (Real.exp_pos _).le))
  calc
    _ ≤ (Real.exp (-(q₀ / c₂) * t) * (c₂ * ∑ i, (a i)^2)) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by simpa only [mul_comm c₁] using hb)
    _ = _ := by ring

private theorem lyapunov_form (hsym : Pᵀ = P) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((-(Aᵀ * P + P * A)) *ᵥ v) = -(2 * (v ⬝ᵥ (P *ᵥ (A *ᵥ v)))) := by
  have hcross := dotProduct_transpose_mulVec P (A *ᵥ v) v
  rw [hsym] at hcross
  simp only [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ v) (A *ᵥ v), hcross, two_mul]

/-- A common vertex certificate applies to arbitrary time-varying convex weights. -/
theorem polytopic_continuous_lyapunov_stability
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {α : ℝ → Fin N → ℝ}
    (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀)
    (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hA : ∀ i v, q₀ * ∑ j, (v j)^2 ≤ v ⬝ᵥ ((-((A i)ᵀ * P + P * A i)) *ᵥ v))
    (hα : ∀ t ≥ 0, IsConvexCombination (α t))
    (hx : IsControlledSolutionIci (fun v u => polytopicMatrix A u *ᵥ v) α a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, (x t j)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ j, (a j)^2 := by
  apply quadratic_decay hsym hc₁ hc₂ hq hP hx.1 hx.2 _ ht
  intro s hs
  have hi (i : Fin N) := hA i (x s)
  simp only [lyapunov_form hsym] at hi
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hi i) ((hα s hs).1 i)
  simp only [← Finset.sum_mul, (hα s hs).2, one_mul] at hb
  simp only [polytopicMatrix, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  linarith only [show q₀ * ∑ j, (x s j)^2 ≤
      -(2 * ∑ i, α s i * (x s ⬝ᵥ (P *ᵥ (A i *ᵥ x s)))) from hb.trans_eq (by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl
        intro i _; ring)]

/-- A positive semidefinite storage makes the common vertex contraction convex in the update. -/
theorem polytopic_discrete_contraction {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {α : Fin N → ℝ} {ρ : ℝ} (hP : P.PosSemidef) (_hρ : 0 ≤ ρ)
    (hA : ∀ i v, (A i *ᵥ v) ⬝ᵥ (P *ᵥ (A i *ᵥ v)) ≤ ρ^2 * (v ⬝ᵥ (P *ᵥ v)))
    (hα : IsConvexCombination α) (v : Fin n → ℝ) :
    (polytopicMatrix A α *ᵥ v) ⬝ᵥ (P *ᵥ (polytopicMatrix A α *ᵥ v)) ≤
      ρ^2 * (v ⬝ᵥ (P *ᵥ v)) := by
  let u (i : Fin N) := A i *ᵥ v
  let z := ∑ i, α i • u i
  have hi (i : Fin N) : 0 ≤ (u i - z) ⬝ᵥ (P *ᵥ (u i - z)) := by
    simpa using hP.dotProduct_mulVec_nonneg (u i - z)
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub] at hi
  have h (i : Fin N) : u i ⬝ᵥ (P *ᵥ z) + z ⬝ᵥ (P *ᵥ u i) - z ⬝ᵥ (P *ᵥ z) ≤
      ρ^2 * (v ⬝ᵥ (P *ᵥ v)) := by linarith only [hi i, hA i v]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hα.1 i)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hα.2, one_mul] at hb
  have hleft : ∑ i, α i * (u i ⬝ᵥ (P *ᵥ z)) = z ⬝ᵥ (P *ᵥ z) := by
    simpa only [smul_dotProduct, smul_eq_mul] using
      (sum_dotProduct Finset.univ (fun i => α i • u i) (P *ᵥ z)).symm
  have hright : ∑ i, α i * (z ⬝ᵥ (P *ᵥ u i)) = z ⬝ᵥ (P *ᵥ z) := by
    conv_rhs => arg 2; rw [show z = ∑ i, α i • u i from rfl, mulVec_sum]
    simp only [mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hleft, hright] at hb
  have hz : polytopicMatrix A α *ᵥ v = z := by simp only [polytopicMatrix, sum_mulVec, smul_mulVec, z, u]
  rw [hz]
  linarith only [hb]

def InSector (φ : ℝ → ℝ) (k₁ k₂ : ℝ) : Prop :=
  ∀ σ, 0 ≤ (φ σ - k₁ * σ) * (k₂ * σ - φ σ)

/-- The origin condition completes the ratio characterization on nonzero inputs. -/
theorem inSector_iff_ratio {φ : ℝ → ℝ} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
    InSector φ k₁ k₂ ↔ φ 0 = 0 ∧ ∀ σ ≠ 0, k₁ * σ^2 ≤ σ * φ σ ∧ σ * φ σ ≤ k₂ * σ^2 := by
  have hratio (σ : ℝ) (hs : σ ≠ 0) :
      0 ≤ (φ σ - k₁ * σ) * (k₂ * σ - φ σ) ↔
        k₁ * σ^2 ≤ σ * φ σ ∧ σ * φ σ ≤ k₂ * σ^2 := by
    rw [← sub_mul_sub_nonpos_iff _ (mul_le_mul_of_nonneg_right hk (sq_nonneg σ))]
    have he : (σ * φ σ - k₁ * σ^2) * (σ * φ σ - k₂ * σ^2) =
        -(((φ σ - k₁ * σ) * (k₂ * σ - φ σ)) * σ^2) := by ring
    rw [he, neg_nonpos, mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero hs)]
  constructor
  · intro h
    have hz := h 0
    simp only [mul_zero, sub_zero, zero_sub, mul_neg, neg_nonneg] at hz
    exact ⟨by nlinarith, fun σ hs => (hratio σ hs).mp (h σ)⟩
  · rintro ⟨hzero, h⟩ σ
    by_cases hs : σ = 0
    · simp [hs, hzero]
    · exact (hratio σ hs).mpr (h σ hs)

/-- Time-domain circle criterion for a scalar sector nonlinearity in positive feedback. -/
theorem circle_criterion_exponential_stability {A : Matrix (Fin n) (Fin n) ℝ}
    {b c : Fin n → ℝ} {φ : ℝ → ℝ} {k₁ k₂ τ : ℝ} (hφ : InSector φ k₁ k₂)
    (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀) (hτ : 0 ≤ τ)
    (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hLMI : ∀ v w, 2 * (v ⬝ᵥ (P *ᵥ (A *ᵥ v + w • b))) +
      2 * τ * ((w - k₁ * (c ⬝ᵥ v)) * (k₂ * (c ⬝ᵥ v) - w)) ≤ -q₀ * ∑ i, (v i)^2)
    (hx : IsForwardSolutionIci (fun v => A *ᵥ v + φ (c ⬝ᵥ v) • b) a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (a i)^2 := by
  apply quadratic_decay hsym hc₁ hc₂ hq hP hx.1 hx.2 _ ht
  intro s _
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hτ) (hφ _))).trans
    (hLMI (x s) (φ (c ⬝ᵥ x s)))

private theorem cross_term_bound (H : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ)
    (u : Fin m → ℝ) {D : ℝ} (hq : 0 < q₀) (hu : ∑ j, (u j)^2 ≤ D^2) :
    2 * (v ⬝ᵥ (H *ᵥ u)) ≤
      (q₀ / 2) * (∑ i, (v i)^2) + (2 / q₀) * (∑ i, ∑ j, (H i j)^2) * D^2 := by
  have young (i : Fin n) : 2 * (v i * (H *ᵥ u) i) ≤
      q₀ / 2 * (v i)^2 + (2 / q₀) * ((H *ᵥ u) i)^2 := by
    apply (mul_le_mul_iff_of_pos_left hq).mp
    field_simp
    nlinarith only [sq_nonneg (q₀ * v i - 2 * (H *ᵥ u) i)]
  have hrow (i : Fin n) : ((H *ᵥ u) i)^2 ≤ (∑ j, (H i j)^2) * D^2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (H i) u).trans
      (mul_le_mul_of_nonneg_left hu (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hyoung := Finset.sum_le_sum (s := Finset.univ) fun i _ => young i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hyoung
  rw [← Finset.sum_mul] at hsum
  exact hyoung.trans (by
    rw [mul_assoc (2 / q₀)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) hq.le)) _)

/-- A bounded input yields an explicit squared-state bound using the squared Frobenius
norm of the storage-weighted input matrix. -/
theorem linear_disturbance_ultimate_bound {A Q : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {d : ℝ → Fin m → ℝ} {D : ℝ}
    (h : SatisfiesContinuousLyapunov A P Q) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀)
    (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (hd : ∀ s ≥ 0, ∑ j, (d s j)^2 ≤ D^2)
    (hx : IsControlledSolutionIci (fun v u => A *ᵥ v + B *ᵥ u) d a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / (2 * c₂)) * t) * (∑ i, (a i)^2) +
      4 * c₂ * (∑ i, ∑ j, ((P * B) i j)^2) * D^2 / (c₁ * q₀^2) := by
  let F := ∑ i, ∑ j, ((P * B) i j)^2
  let bias := (2 / q₀) * F * D^2
  have hbias : 0 ≤ bias := by dsimp [bias, F]; positivity
  let lam := q₀ / (2 * c₂)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hbound (s : ℝ) (hs : s ∈ Ici 0) :
      2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ d s))) ≤ -lam * (x s ⬝ᵥ (P *ᵥ x s)) + bias := by
    have hlin := hQ (x s)
    rw [← h.2, lyapunov_form h.1] at hlin
    have hcross := cross_term_bound (P * B) (x s) (d s) hq (hd s hs)
    change _ ≤ _ + bias at hcross
    have hrate := lyapunov_rate hc₂ (q₀ := q₀ / 2) (half_pos hq).le (hP (x s)).2
    have he : q₀ / 2 / c₂ = lam := by dsimp [lam]; ring
    rw [he] at hrate
    rw [mulVec_add, dotProduct_add, mulVec_mulVec (d s) P B]
    linarith only [hlin, hcross, hrate]
  have hV := exp_decay_with_bias_le_on_Ici hlam hbias
    (fun s hs => energy_deriv h.1 (hx.2 s hs)) hbound t ht
  rw [hx.1] at hV
  have hb := (hP (x t)).1.trans (hV.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hP a).2 (Real.exp_pos _).le) _))
  calc
    _ ≤ (Real.exp (-lam * t) * (c₂ * ∑ i, (a i)^2) + bias / lam) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by simpa only [mul_comm c₁] using hb)
    _ = _ := by dsimp [bias, F, lam]; field_simp; ring

end

end ControlPaperLib.RobustAndAdaptive
