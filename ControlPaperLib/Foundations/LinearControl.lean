import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

/-! # Linear time-invariant systems and quadratic control certificates -/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Matrix Set
open scoped BigOperators

noncomputable section

variable {n m p : ℕ}

/-- State, input, output, and feedthrough matrices of a real LTI system. -/
structure LTISystem (n m p : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  C : Matrix (Fin p) (Fin n) ℝ
  D : Matrix (Fin p) (Fin m) ℝ

namespace LTISystem

variable (sys : LTISystem n m p)

def stateFeedback (K : Matrix (Fin m) (Fin n) ℝ) := sys.A + sys.B * K

def observerMatrix (L : Matrix (Fin n) (Fin p) ℝ) := sys.A - L * sys.C

/-- Feedback through the state-dependent output, with no feedthrough loop. -/
def outputFeedback (K : Matrix (Fin m) (Fin p) ℝ) := sys.A + sys.B * K * sys.C

def dual : LTISystem n p m := ⟨sys.Aᵀ, sys.Cᵀ, sys.Bᵀ, sys.Dᵀ⟩

theorem observerMatrix_dual_transpose (L : Matrix (Fin n) (Fin p) ℝ) :
    (sys.observerMatrix L)ᵀ = sys.dual.stateFeedback (-Lᵀ) := by
  simp [observerMatrix, stateFeedback, dual, sub_eq_add_neg]

end LTISystem

section Gramians

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)

/-- Columns indexed by time and input component, with time increasing from zero. -/
def controllabilityMatrix : Matrix (Fin n) (Fin N × Fin m) ℝ :=
  fun i col => (A ^ (col.1 : ℕ) * B) i col.2

/-- Rows indexed by observation time and output component. -/
def observabilityMatrix : Matrix (Fin N × Fin p) (Fin n) ℝ :=
  fun row j => (C * A ^ (row.1 : ℕ)) row.2 j

def controllabilityGramian : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ Finset.range N, (A ^ k * B) * (A ^ k * B)ᵀ

def observabilityGramian : Matrix (Fin n) (Fin n) ℝ :=
  ∑ k ∈ Finset.range N, (C * A ^ k)ᵀ * (C * A ^ k)

theorem controllabilityGramian_transpose :
    (controllabilityGramian A B N)ᵀ = controllabilityGramian A B N := by
  simp [controllabilityGramian, transpose_sum, transpose_mul]

theorem observabilityGramian_transpose :
    (observabilityGramian A C N)ᵀ = observabilityGramian A C N := by
  simp [observabilityGramian, transpose_sum, transpose_mul]

theorem observabilityGramian_eq_dual_controllabilityGramian :
    observabilityGramian A C N = controllabilityGramian Aᵀ Cᵀ N := by
  simp [observabilityGramian, controllabilityGramian, transpose_mul, transpose_pow]

private theorem observability_energy (v : Fin n → ℝ) :
    v ⬝ᵥ (observabilityGramian A C N *ᵥ v) =
      ∑ k ∈ Finset.range N, (C *ᵥ (A ^ k *ᵥ v)) ⬝ᵥ (C *ᵥ (A ^ k *ᵥ v)) := by
  simp only [observabilityGramian, sum_mulVec, dotProduct_sum, ← mulVec_mulVec,
    dotProduct_transpose_mulVec]

private theorem self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem observabilityGramian_quadratic_nonneg (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (observabilityGramian A C N *ᵥ v) := by
  rw [observability_energy]
  exact Finset.sum_nonneg fun _ _ => self_nonneg _

theorem controllabilityGramian_quadratic_nonneg (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (controllabilityGramian A B N *ᵥ v) := by
  simpa only [observabilityGramian_eq_dual_controllabilityGramian, transpose_transpose]
    using observabilityGramian_quadratic_nonneg Aᵀ Bᵀ N v

theorem observabilityGramian_posDef_iff_observable :
    (∀ v : Fin n → ℝ, v ≠ 0 → ∃ k < N, C *ᵥ (A ^ k *ᵥ v) ≠ 0) ↔
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (observabilityGramian A C N *ᵥ v) := by
  have hpos (w : Fin p → ℝ) : 0 < w ⬝ᵥ w ↔ w ≠ 0 := by
    rw [(self_nonneg w).lt_iff_ne', ne_eq, dotProduct_self_eq_zero]
  simp only [observability_energy, Finset.sum_pos_iff_of_nonneg (fun _ _ => self_nonneg _),
    hpos, Finset.mem_range]

theorem controllabilityGramian_posDef_iff_no_unobservable_dual :
    (∀ v : Fin n → ℝ, v ≠ 0 → ∃ k < N, Bᵀ *ᵥ (Aᵀ ^ k *ᵥ v) ≠ 0) ↔
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (controllabilityGramian A B N *ᵥ v) := by
  simpa only [observabilityGramian_eq_dual_controllabilityGramian, transpose_transpose]
    using observabilityGramian_posDef_iff_observable Aᵀ Bᵀ N

theorem discrete_gramian_stein_identity :
    A * controllabilityGramian A B N * Aᵀ - controllabilityGramian A B N =
      (A ^ N * B) * (A ^ N * B)ᵀ - B * Bᵀ := by
  let G (k : ℕ) := (A ^ k * B) * (A ^ k * B)ᵀ
  have shift (k : ℕ) : A * G k * Aᵀ = G (k + 1) := by
    simp only [G, pow_succ', transpose_mul, Matrix.mul_assoc]
  change A * (∑ k ∈ Finset.range N, G k) * Aᵀ - _ = G N - _
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [shift]
  have h := (Finset.sum_range_succ' G N).symm.trans (Finset.sum_range_succ G N)
  have h0 : G 0 = B * Bᵀ := by simp [G]
  rw [h0] at h
  unfold controllabilityGramian
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using h)

end Gramians

section Lyapunov

variable {A P Q : Matrix (Fin n) (Fin n) ℝ}

def SatisfiesContinuousLyapunov (A P Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Pᵀ = P ∧ -(Aᵀ * P + P * A) = Q

def SatisfiesDiscreteLyapunov (A P Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Pᵀ = P ∧ P - Aᵀ * P * A = Q

private theorem energy_hasDerivWithinAt {x : ℝ → Fin n → ℝ} {t : ℝ}
    (h : SatisfiesContinuousLyapunov A P Q)
    (hx : HasDerivWithinAt x (A *ᵥ x t) (Ici 0) t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (-(x t ⬝ᵥ (Q *ᵥ x t))) (Ici 0) t := by
  have hi := hasDerivWithinAt_pi.mp hx
  have hP (i : Fin n) : HasDerivWithinAt (fun s => (P *ᵥ x s) i)
      ((P *ᵥ (A *ᵥ x t)) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  rw [← h.2, neg_mulVec, dotProduct_neg, neg_neg, add_mulVec, dotProduct_add,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm (P *ᵥ x t) (A *ᵥ x t)]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hP i)

variable {c₁ c₂ q₀ : ℝ}

private theorem upper_constant_pos (hn : n ≠ 0) (hc₁ : 0 < c₁)
    (hP : ∀ v : Fin n → ℝ, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
      v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2) : 0 < c₂ := by
  have h := hP (fun _ => 1)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hle := h.1.trans h.2
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hle
  exact hc₁.trans_le ((mul_le_mul_iff_left₀ hn').mp hle)

private theorem dissipation_bound (hc₂ : 0 < c₂) (hq : 0 ≤ q₀)
    {V E R : ℝ} (hu : V ≤ c₂ * E) (hl : q₀ * E ≤ R) : (q₀ / c₂) * V ≤ R := by
  calc
    _ ≤ (q₀ / c₂) * (c₂ * E) := mul_le_mul_of_nonneg_left hu (div_nonneg hq hc₂.le)
    _ = q₀ * E := by field_simp
    _ ≤ R := hl

theorem continuous_lyapunov_exp_decay (h : SatisfiesContinuousLyapunov A P Q)
    (hc₁ : 0 < c₁) (hq : 0 < q₀)
    (hP : ∀ v : Fin n → ℝ, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
      v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v : Fin n → ℝ, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
    {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsForwardSolutionIci (fun z => A *ᵥ z) a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (a i)^2 := by
  by_cases hn : n = 0
  · subst n
    simp
  let r := q₀ / c₂
  let V (s : ℝ) := x s ⬝ᵥ (P *ᵥ x s)
  let R (s : ℝ) := x s ⬝ᵥ (Q *ᵥ x s)
  have hc₂ := upper_constant_pos hn hc₁ hP
  have hd (s : ℝ) (hs : s ∈ Ici 0) :
      HasDerivWithinAt (fun u => Real.exp (r * u) * V u)
        (Real.exp (r * s) * r * V s + Real.exp (r * s) * (-R s)) (Ici 0) s := by
    have he : HasDerivAt (fun u => Real.exp (r * u)) (Real.exp (r * s) * r) s := by
      simpa using ((hasDerivAt_id s).const_mul r).exp
    exact he.hasDerivWithinAt.mul (energy_hasDerivWithinAt h (hx.2 s hs))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s _ => by
      have hdiss := dissipation_bound hc₂ hq.le (hP (x s)).2 (hQ (x s))
      change r * V s ≤ R s at hdiss
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (r*s)).le (sub_nonpos.mpr hdiss)])
  have hmono := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul] at hmono
  have hV : V t ≤ Real.exp (-(r * t)) * (a ⬝ᵥ (P *ᵥ a)) := by
    rw [Real.exp_neg, ← div_eq_inv_mul]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simpa [V, hx.1, mul_comm] using hmono
  have hb := (hP (x t)).1.trans (hV.trans (mul_le_mul_of_nonneg_left (hP a).2
    (Real.exp_pos _).le))
  calc
    _ ≤ (Real.exp (-(r*t)) * (c₂ * ∑ i, (a i)^2)) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by simpa only [mul_comm c₁] using hb)
    _ = _ := by dsimp [r]; rw [neg_mul]; ring

theorem discrete_lyapunov_geometric_decay (h : SatisfiesDiscreteLyapunov A P Q)
    (hc₁ : 0 < c₁) (hq : 0 < q₀)
    (hP : ∀ v : Fin n → ℝ, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
      v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v : Fin n → ℝ, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (x : ℕ → Fin n → ℝ) (hx : ∀ k, x (k+1) = A *ᵥ x k) :
    (∀ k, x (k+1) ⬝ᵥ (P *ᵥ x (k+1)) ≤ (1 - q₀ / c₂) * (x k ⬝ᵥ (P *ᵥ x k))) ∧
    (∀ k, x k ⬝ᵥ (P *ᵥ x k) ≤ (1 - q₀ / c₂)^k * (x 0 ⬝ᵥ (P *ᵥ x 0))) ∧
    ∀ k, ∑ i, (x k i)^2 ≤ (c₂ / c₁) * (1 - q₀ / c₂)^k * ∑ i, (x 0 i)^2 := by
  by_cases hn : n = 0
  · subst n
    simp [dotProduct]
  have hc₂ := upper_constant_pos hn hc₁ hP
  let V (v : Fin n → ℝ) := v ⬝ᵥ (P *ᵥ v)
  let r := 1 - q₀ / c₂
  have step (v : Fin n → ℝ) : V (A *ᵥ v) ≤ r * V v := by
    have hb := dissipation_bound hc₂ hq.le (hP v).2 (hQ v)
    rw [← h.2, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ (A *ᵥ v))] at hb
    dsimp [V, r]
    linarith
  have hnn (v : Fin n → ℝ) : 0 ≤ V v :=
    (mul_nonneg hc₁.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hP v).1
  have hv : 0 < V (fun _ => 1) := by
    apply lt_of_lt_of_le _ (hP _).1
    simpa using mul_pos hc₁ (Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hn))
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left ((hnn _).trans (step (fun _ => 1))) hv
  have hs (k : ℕ) : V (x (k+1)) ≤ r * V (x k) := hx k ▸ step (x k)
  have hg (k : ℕ) : V (x k) ≤ r^k * V (x 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hs k).trans (by simpa [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left ih hr)
  refine ⟨hs, hg, fun k => ?_⟩
  have hb := (hP (x k)).1.trans ((hg k).trans (mul_le_mul_of_nonneg_left (hP (x 0)).2
    (pow_nonneg hr k)))
  calc
    _ ≤ (r^k * (c₂ * ∑ i, (x 0 i)^2)) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by simpa only [mul_comm c₁] using hb)
    _ = _ := by dsimp [r]; ring

end Lyapunov

section SchurComplement

variable {A Ainv : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin m) (Fin m) ℝ}

private theorem schur_complete_square (hA : Aᵀ = A) (hright : A * Ainv = 1)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (C *ᵥ y) =
    (x + Ainv *ᵥ (B *ᵥ y)) ⬝ᵥ (A *ᵥ (x + Ainv *ᵥ (B *ᵥ y))) +
      y ⬝ᵥ ((C - Bᵀ * Ainv * B) *ᵥ y) := by
  let u := Ainv *ᵥ (B *ᵥ y)
  have hu : A *ᵥ u = B *ᵥ y := by simp [u, mulVec_mulVec, ← Matrix.mul_assoc, hright]
  have hcross : u ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    simpa only [hA, hu] using dotProduct_transpose_mulVec A u x
  change _ = (x + u) ⬝ᵥ (A *ᵥ (x + u)) + _
  simp only [mulVec_add, hu, add_dotProduct, dotProduct_add, hcross, sub_mulVec,
    dotProduct_sub, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  dsimp only [u]
  ring

private theorem quadratic_nonneg_of_pos
    (h : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h x hx).le

theorem schurComplement_psd_iff (hA : Aᵀ = A)
    (hinv : A * Ainv = 1 ∧ Ainv * A = 1 ∧ Ainvᵀ = Ainv)
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) (_hC : Cᵀ = C) :
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      0 ≤ x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (C *ᵥ y)) ↔
    ∀ y : Fin m → ℝ, 0 ≤ y ⬝ᵥ ((C - Bᵀ * Ainv * B) *ᵥ y) := by
  simp only [schur_complete_square hA hinv.1]
  constructor
  · intro h y
    simpa using h (-(Ainv *ᵥ (B *ᵥ y))) y
  · intro h x y
    exact add_nonneg (quadratic_nonneg_of_pos hpos _) (h y)

theorem schurComplement_pd_iff (hA : Aᵀ = A)
    (hinv : A * Ainv = 1 ∧ Ainv * A = 1 ∧ Ainvᵀ = Ainv)
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) (_hC : Cᵀ = C) :
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ), (x,y) ≠ (0,0) →
      0 < x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (C *ᵥ y)) ↔
    ∀ y : Fin m → ℝ, y ≠ 0 → 0 < y ⬝ᵥ ((C - Bᵀ * Ainv * B) *ᵥ y) := by
  simp only [schur_complete_square hA hinv.1]
  constructor
  · intro h y hy
    simpa using h (-(Ainv *ᵥ (B *ᵥ y))) y (fun heq => hy (congrArg Prod.snd heq))
  · intro h x y hxy
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := fun heq => hxy (by rw [heq])
      simpa using hpos x hx
    · exact add_pos_of_nonneg_of_pos (quadratic_nonneg_of_pos hpos _) (h y hy)

end SchurComplement

end

end ControlPaperLib.Foundations
