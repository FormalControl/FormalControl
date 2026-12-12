import ControlPaperLib.Foundations.LinearControl
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-! # Hurwitz stability of real polynomials

Real monic factorization reduces coefficient positivity (Stodola's theorem, arbitrary degree)
and the exact degree 1–4 Routh–Hurwitz / Liénard–Chipart criteria to linear and quadratic
factors, together with the Lyapunov characteristic-polynomial criterion.

Scope note: arbitrary-degree Hurwitz matrix leading principal minors and the general-degree
Liénard–Chipart criterion remain open in the Foundation Catalog and are not proved here.
-/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Polynomial

/-- A nonzero real polynomial whose complex roots lie in the open left half-plane. -/
def IsHurwitzPoly (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.re < 0

theorem isHurwitzPoly_mul_iff {p q : ℝ[X]} :
    IsHurwitzPoly (p * q) ↔ IsHurwitzPoly p ∧ IsHurwitzPoly q := by
  simp only [IsHurwitzPoly, mul_ne_zero_iff, Polynomial.map_mul, IsRoot, eval_mul, mul_eq_zero]
  exact ⟨fun ⟨⟨hp, hq⟩, h⟩ =>
    ⟨⟨hp, fun z hz => h z (.inl hz)⟩, hq, fun z hz => h z (.inr hz)⟩,
    fun ⟨⟨hp, fp⟩, hq, fq⟩ => ⟨⟨hp, hq⟩, fun z hz => hz.elim (fp z) (fq z)⟩⟩

theorem routhHurwitz_deg1 (a₀ : ℝ) : IsHurwitzPoly (X + C a₀) ↔ 0 < a₀ := by
  simp [IsHurwitzPoly, (isMonicOfDegree_X_add_one a₀).ne_zero, IsRoot, eq_neg_iff_add_eq_zero.symm]

private theorem quadratic_root (a b : ℝ) (z : ℂ) :
    ((X ^ 2 + C a * X + C b).map (algebraMap ℝ ℂ)).IsRoot z ↔
      z ^ 2 + ↑a * z + ↑b = 0 := by
  simp [IsRoot]

theorem routhHurwitz_deg2 (a₁ a₀ : ℝ) :
    IsHurwitzPoly (X ^ 2 + C a₁ * X + C a₀) ↔ 0 < a₁ ∧ 0 < a₀ := by
  have hm := isMonicOfDegree_add_add_two a₁ a₀
  constructor
  · intro h
    have hd : ((X ^ 2 + C a₁ * X + C a₀).map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [degree_eq_natDegree (hm.monic.map _).ne_zero, hm.monic.natDegree_map, hm.natDegree_eq]
      norm_num
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
    have hx := h.2 z hz
    rw [quadratic_root] at hz
    have hy := h.2 (-↑a₁ - z) (by
      rw [quadratic_root]
      convert hz using 1
      ring)
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hy
    have hr := congrArg Complex.re hz
    simp [pow_two] at hr
    exact ⟨by linarith, by nlinarith only [hr, mul_pos_of_neg_of_neg hx hy, sq_nonneg z.im]⟩
  · rintro ⟨ha, hb⟩
    refine ⟨hm.ne_zero, fun z hz => ?_⟩
    rw [quadratic_root] at hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp [pow_two] at hr hi
    by_contra! hx
    have him : z.im = 0 := by
      have he : (2 * z.re + a₁) * z.im = 0 := by linarith
      exact (mul_eq_zero.mp he).resolve_left (by positivity)
    rw [him] at hr
    nlinarith [mul_nonneg ha.le hx]

private theorem coeff_pos_mul {p q : ℝ[X]} {m n k : ℕ}
    (hm : p.natDegree = m) (hn : q.natDegree = n)
    (hp : ∀ i ≤ m, 0 < p.coeff i) (hq : ∀ j ≤ n, 0 < q.coeff j)
    (hk : k ≤ m + n) : 0 < (p * q).coeff k := by
  have nonneg {f : ℝ[X]} {d : ℕ} (hd : f.natDegree = d)
      (hf : ∀ i ≤ d, 0 < f.coeff i) (i : ℕ) : 0 ≤ f.coeff i := by
    rcases le_or_gt i d with hi | hi
    · exact (hf i hi).le
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  rw [coeff_mul]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (nonneg hm hp _) (nonneg hn hq _))
    ⟨(min k m, k - min k m), Finset.mem_antidiagonal.mpr ?_, mul_pos (hp _ ?_) (hq _ ?_)⟩
  all_goals dsimp; omega

private theorem coeff_pos_of_degree {n : ℕ} {p : ℝ[X]}
    (hm : IsMonicOfDegree p n) (h : IsHurwitzPoly p) : ∀ k ≤ n, 0 < p.coeff k := by
  induction n using Nat.twoStepInduction generalizing p with
  | zero =>
    rw [isMonicOfDegree_zero_iff.mp hm]
    simp
  | one =>
    obtain ⟨a, rfl⟩ := isMonicOfDegree_one_iff.mp hm
    have ha := (routhHurwitz_deg1 a).mp h
    intro k hk
    interval_cases k <;> simp [ha]
  | more n ih _ =>
    obtain ⟨f, g, hf, hg, rfl⟩ := hm.eq_isMonicOfDegree_two_mul_isMonicOfDegree
    obtain ⟨hf', hg'⟩ := isHurwitzPoly_mul_iff.mp h
    have hpos : ∀ i ≤ 2, 0 < f.coeff i := by
      obtain ⟨a, b, rfl⟩ := isMonicOfDegree_two_iff.mp hf
      obtain ⟨ha, hb⟩ := (routhHurwitz_deg2 a b).mp hf'
      intro i hi
      interval_cases i <;> simp [coeff_X_pow, coeff_C, ha, hb]
    intro k hk
    exact coeff_pos_mul hf.natDegree_eq hg.natDegree_eq hpos (ih hg hg') (by omega)

/-- Stodola's necessary condition, including the constant and leading coefficients. -/
theorem isHurwitzPoly_coeff_pos_of_monic {p : ℝ[X]} (hm : p.Monic) (h : IsHurwitzPoly p)
    {k : ℕ} (hk : k ≤ p.natDegree) : 0 < p.coeff k :=
  coeff_pos_of_degree ⟨rfl, hm⟩ h k hk

private theorem cubic_criterion (p q r : ℝ) :
    ((0 < p ∧ 0 < q) ∧ 0 < r) ↔
      0 < p + r ∧ 0 < q + p * r ∧ 0 < q * r ∧ q * r < (p + r) * (q + p * r) := by
  have he : (p + r) * (q + p * r) - q * r = p * (q + p * r + r ^ 2) := by ring
  rw [← sub_pos (b := q * r), he]
  constructor
  · rintro ⟨⟨hp, hq⟩, hr⟩
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  · rintro ⟨_, h₁, h₀, hd⟩
    have hp := pos_of_mul_pos_left hd (add_nonneg h₁.le (sq_nonneg r))
    rcases mul_pos_iff.mp h₀ with ⟨hq, hr⟩ | ⟨hq, hr⟩
    · exact ⟨⟨hp, hq⟩, hr⟩
    · exact absurd h₁ (not_lt.mpr (add_nonpos hq.le (mul_nonpos_of_nonneg_of_nonpos hp.le hr.le)))

/-- The cubic Routh–Hurwitz criterion. -/
theorem routhHurwitz_deg3 (a₂ a₁ a₀ : ℝ) :
    IsHurwitzPoly (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔
      0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ := by
  have hm : IsMonicOfDegree (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) (1 + 2) := by
    apply IsMonicOfDegree.add_right
    · apply IsMonicOfDegree.add_right
      · apply (isMonicOfDegree_X_pow ℝ 3).add_right
        exact (natDegree_C_mul_le ..).trans_lt (by simp)
      · exact (natDegree_C_mul_le ..).trans_lt (by simp)
    · simp
  obtain ⟨f, g, hf, hg, h⟩ := hm.eq_isMonicOfDegree_two_mul_isMonicOfDegree
  obtain ⟨p, q, rfl⟩ := isMonicOfDegree_two_iff.mp hf
  obtain ⟨r, rfl⟩ := isMonicOfDegree_one_iff.mp hg
  have he : X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      X ^ 3 + C (p + r) * X ^ 2 + C (q + p * r) * X + C (q * r) := by
    rw [h]
    simp only [map_add, map_mul]
    ring
  have h₂ := congrArg (fun f : ℝ[X] => f.coeff 2) he
  have h₁ := congrArg (fun f : ℝ[X] => f.coeff 1) he
  have h₀ := congrArg (fun f : ℝ[X] => f.coeff 0) he
  norm_num only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    ite_true, ite_false, zero_add, add_zero] at h₂ h₁ h₀
  rw [h, isHurwitzPoly_mul_iff, routhHurwitz_deg2, routhHurwitz_deg1, h₂, h₁, h₀]
  exact cubic_criterion p q r

private theorem quartic_criterion (p q r s : ℝ) :
    ((0 < p ∧ 0 < q) ∧ 0 < r ∧ 0 < s) ↔
      0 < p + r ∧ 0 < q + s + p * r ∧ 0 < p * s + r * q ∧ 0 < q * s ∧
      (p * s + r * q) ^ 2 + (p + r) ^ 2 * (q * s) <
        (p + r) * (q + s + p * r) * (p * s + r * q) := by
  have he : (p + r) * (q + s + p * r) * (p * s + r * q) -
      ((p * s + r * q) ^ 2 + (p + r) ^ 2 * (q * s)) =
      p * r * ((q - s) ^ 2 + (p + r) * (p * s + r * q)) := by ring
  rw [← sub_pos (b := (p * s + r * q) ^ 2 + (p + r) ^ 2 * (q * s)), he]
  constructor
  · rintro ⟨⟨hp, hq⟩, hr, hs⟩
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  · rintro ⟨h₃, _, h₁, h₀, hd⟩
    have hpr := pos_of_mul_pos_left hd (add_nonneg (sq_nonneg _) (mul_pos h₃ h₁).le)
    obtain ⟨hp, hr⟩ := (mul_pos_iff.mp hpr).resolve_right
      (fun ⟨hp, hr⟩ => (not_lt.mpr (add_nonpos hp.le hr.le)) h₃)
    rcases mul_pos_iff.mp h₀ with ⟨hq, hs⟩ | ⟨hq, hs⟩
    · exact ⟨⟨hp, hq⟩, hr, hs⟩
    · exact absurd h₁ (not_lt.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hs.le)
        (mul_nonpos_of_nonneg_of_nonpos hr.le hq.le)))

/-- Quartic Liénard–Chipart criterion using coefficient positivity and the third Hurwitz minor. -/
theorem routhHurwitz_deg4 (a₃ a₂ a₁ a₀ : ℝ) :
    IsHurwitzPoly (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  have hm : IsMonicOfDegree (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀)
      (2 + 2) := by
    apply IsMonicOfDegree.add_right
    · apply IsMonicOfDegree.add_right
      · apply IsMonicOfDegree.add_right
        · apply (isMonicOfDegree_X_pow ℝ 4).add_right
          exact (natDegree_C_mul_le ..).trans_lt (by simp)
        · exact (natDegree_C_mul_le ..).trans_lt (by simp)
      · exact (natDegree_C_mul_le ..).trans_lt (by simp)
    · simp
  obtain ⟨f, g, hf, hg, h⟩ := hm.eq_isMonicOfDegree_two_mul_isMonicOfDegree
  obtain ⟨p, q, rfl⟩ := isMonicOfDegree_two_iff.mp hf
  obtain ⟨r, s, rfl⟩ := isMonicOfDegree_two_iff.mp hg
  have he : X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      X ^ 4 + C (p + r) * X ^ 3 + C (q + s + p * r) * X ^ 2 +
        C (p * s + r * q) * X + C (q * s) := by
    rw [h]
    simp only [map_add, map_mul]
    ring
  have h₃ := congrArg (fun f : ℝ[X] => f.coeff 3) he
  have h₂ := congrArg (fun f : ℝ[X] => f.coeff 2) he
  have h₁ := congrArg (fun f : ℝ[X] => f.coeff 1) he
  have h₀ := congrArg (fun f : ℝ[X] => f.coeff 0) he
  norm_num only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    ite_true, ite_false, zero_add, add_zero] at h₃ h₂ h₁ h₀
  rw [h, isHurwitzPoly_mul_iff, routhHurwitz_deg2, routhHurwitz_deg2, h₃, h₂, h₁, h₀]
  exact quartic_criterion p q r s

open Matrix

variable {ι : Type*} [Fintype ι]

private theorem energy_pair_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {x y : ι → ℝ} (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) := by
  rcases hne with hx | hy
  · simpa using add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hx)
      (hM.posSemidef.dotProduct_mulVec_nonneg y)
  · simpa using add_pos_of_nonneg_of_pos (hM.posSemidef.dotProduct_mulVec_nonneg x)
      (hM.dotProduct_mulVec_pos hy)

/-- A strict continuous-time Lyapunov certificate puts every characteristic root
in the open left half-plane. The real and imaginary parts of an eigenvector
contribute two real quadratic forms whose mixed terms cancel. -/
theorem isHurwitzPoly_charpoly_of_lyapunov [DecidableEq ι] {A P : Matrix ι ι ℝ}
    (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef) : IsHurwitzPoly A.charpoly := by
  refine ⟨A.charpoly_monic.ne_zero, fun z hz => ?_⟩
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have he := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at he
  let x := fun i => (v i).re
  let y := fun i => (v i).im
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hv.2
    funext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hx : A *ᵥ x = z.re • x - z.im • y := by
    funext i
    simpa [x, y, mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun he i)
  have hy : A *ᵥ y = z.re • y + z.im • x := by
    funext i
    simpa [x, y, mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun he i)
  have hp := energy_pair_pos hP hne
  have hq := energy_pair_pos hQ hne
  simp only [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, hx, hy, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hq
  by_contra! hz'
  have hnonneg := mul_nonneg hz' hp.le
  rw [dotProduct_comm (P *ᵥ x) x, dotProduct_comm (P *ᵥ y) y,
    dotProduct_comm (P *ᵥ x) y, dotProduct_comm (P *ᵥ y) x] at hq
  linarith only [hq, hnonneg]

end ControlPaperLib.Foundations
