import ControlPaperLib.CertificateCheckers.Core
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact rational certificates for quadratic bounds, Lyapunov inequalities and Schur complements. -/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open scoped BigOperators Matrix

variable {n m k : ℕ}

/-- Compare every entry of two rational matrices, including rectangular ones. -/
def ratMatEq (A B : Matrix (Fin n) (Fin m) ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange m).all fun j => decide (A i j = B i j)

theorem ratMatEq_sound {A B : Matrix (Fin n) (Fin m) ℚ} (h : ratMatEq A B = true) :
    A = B := by
  ext i j
  exact (show ∀ i j, A i j = B i j by simpa [ratMatEq] using h) i j

def ratMatReal (A : Matrix (Fin n) (Fin m) ℚ) : Matrix (Fin n) (Fin m) ℝ := A.map Rat.cast

theorem ratMatEq_real_sound {A B : Matrix (Fin n) (Fin m) ℚ} (h : ratMatEq A B = true) :
    ratMatReal A = ratMatReal B := congrArg ratMatReal (ratMatEq_sound h)

@[simp] theorem ratMatReal_add (A B : Matrix (Fin n) (Fin m) ℚ) :
    ratMatReal (A + B) = ratMatReal A + ratMatReal B := by ext; simp [ratMatReal]

@[simp] theorem ratMatReal_sub (A B : Matrix (Fin n) (Fin m) ℚ) :
    ratMatReal (A - B) = ratMatReal A - ratMatReal B := by ext; simp [ratMatReal]

@[simp] theorem ratMatReal_neg (A : Matrix (Fin n) (Fin m) ℚ) :
    ratMatReal (-A) = -ratMatReal A := by ext; simp [ratMatReal]

@[simp] theorem ratMatReal_mul (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) :
    ratMatReal (A * B) = ratMatReal A * ratMatReal B := by ext; simp [ratMatReal, Matrix.mul_apply]

@[simp] theorem ratMatReal_transpose (A : Matrix (Fin n) (Fin m) ℚ) :
    ratMatReal Aᵀ = (ratMatReal A)ᵀ := rfl

@[simp] theorem ratMatReal_smul (q : ℚ) (A : Matrix (Fin n) (Fin m) ℚ) :
    ratMatReal (q • A) = (q : ℝ) • ratMatReal A := by ext; simp [ratMatReal, smul_eq_mul]

@[simp] theorem ratMatReal_one : ratMatReal (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [ratMatReal, Matrix.one_apply, h]

@[simp] theorem ratMatReal_ldlt (c : RatLDLT n) : ratMatReal c.A = c.realMatrix := rfl

/-- A verified rational LDLᵀ factorization gives a real positive definite matrix. -/
theorem RatLDLT.realMatrix_posDef (c : RatLDLT n) (h : c.verify = true) : c.realMatrix.PosDef := by
  have hf : ∀ i j, c.A i j = ∑ k, c.L i k * c.d k * c.L j k := by
    simpa [RatLDLT.matchesFactorization] using (Bool.and_eq_true_iff.mp h).2
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change (c.A j i : ℝ) = (c.A i j : ℝ)
    rw [hf j i, hf i j]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  · intro x hx
    simpa [dotProduct, Matrix.mulVec, RatLDLT.realMatrix, Finset.mul_sum] using
      c.quadForm_pos_of_ne_zero h x hx

structure RatRayleighCert (n : ℕ) where
  P : Matrix (Fin n) (Fin n) ℚ
  lamMin : ℚ
  lamMax : ℚ
  lowerCert : RatLDLT n
  upperCert : RatLDLT n

namespace RatRayleighCert

variable (c : RatRayleighCert n)

def verify : Bool :=
  c.lowerCert.verify && c.upperCert.verify &&
    ratMatEq c.lowerCert.A (c.P - c.lamMin • 1) &&
    ratMatEq c.upperCert.A (c.lamMax • 1 - c.P)

theorem sound_strict (h : c.verify = true) (x : Fin n → ℝ) (hx : x ≠ 0) :
    (c.lamMin : ℝ) * ∑ i, (x i)^2 < x ⬝ᵥ (ratMatReal c.P *ᵥ x) ∧
    x ⬝ᵥ (ratMatReal c.P *ᵥ x) < (c.lamMax : ℝ) * ∑ i, (x i)^2 := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hu⟩, el⟩, eu⟩ := h
  have lower := (c.lowerCert.realMatrix_posDef hl).dotProduct_mulVec_pos hx
  have upper := (c.upperCert.realMatrix_posDef hu).dotProduct_mulVec_pos hx
  change 0 < star x ⬝ᵥ (ratMatReal c.lowerCert.A *ᵥ x) at lower
  change 0 < star x ⬝ᵥ (ratMatReal c.upperCert.A *ᵥ x) at upper
  rw [ratMatEq_real_sound el] at lower
  rw [ratMatEq_real_sound eu] at upper
  have self_dot : x ⬝ᵥ x = ∑ i, (x i)^2 := by simp [dotProduct, sq]
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, self_dot] using And.intro lower upper

theorem sound (h : c.verify = true) (x : Fin n → ℝ) :
    (c.lamMin : ℝ) * ∑ i, (x i)^2 ≤ x ⬝ᵥ (ratMatReal c.P *ᵥ x) ∧
    x ⬝ᵥ (ratMatReal c.P *ᵥ x) ≤ (c.lamMax : ℝ) * ∑ i, (x i)^2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨hl, hu⟩ := c.sound_strict h x hx
    exact ⟨hl.le, hu.le⟩

end RatRayleighCert

structure RatContinuousLyapunovCert (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  pCert : RatLDLT n
  qCert : RatLDLT n

namespace RatContinuousLyapunovCert

variable (c : RatContinuousLyapunovCert n)

def verify : Bool :=
  c.pCert.verify && c.qCert.verify && ratMatEq (-(c.Aᵀ * c.pCert.A + c.pCert.A * c.A)) c.qCert.A

theorem sound (h : c.verify = true) :
    c.pCert.realMatrixᵀ = c.pCert.realMatrix ∧
    -(ratMatReal c.A)ᵀ * c.pCert.realMatrix - c.pCert.realMatrix * ratMatReal c.A =
      c.qCert.realMatrix ∧
    (∀ x ≠ 0, 0 < x ⬝ᵥ (c.pCert.realMatrix *ᵥ x)) ∧
    (∀ x ≠ 0, 0 < x ⬝ᵥ (c.qCert.realMatrix *ᵥ x)) := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨hp, hq⟩, he⟩ := h
  have p := c.pCert.realMatrix_posDef hp
  have q := c.qCert.realMatrix_posDef hq
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using p.isHermitian.eq
  · simpa only [ratMatReal_neg, ratMatReal_add, ratMatReal_mul, ratMatReal_transpose,
      ratMatReal_ldlt, neg_add, neg_mul, sub_eq_add_neg] using ratMatEq_real_sound he
  · simpa using p.dotProduct_mulVec_pos hx
  · simpa using q.dotProduct_mulVec_pos hx

end RatContinuousLyapunovCert

structure RatDiscreteContractionCert (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  rho : ℚ
  pCert : RatLDLT n
  qCert : RatLDLT n

namespace RatDiscreteContractionCert

variable (c : RatDiscreteContractionCert n)

def verify : Bool :=
  decide (0 ≤ c.rho) && decide (c.rho < 1) && c.pCert.verify && c.qCert.verify &&
    ratMatEq ((c.rho * c.rho) • c.pCert.A - c.Aᵀ * c.pCert.A * c.A) c.qCert.A

theorem sound_stein (h : c.verify = true) :
    0 ≤ (c.rho : ℝ) ∧ (c.rho : ℝ) < 1 ∧
    c.pCert.realMatrix.PosDef ∧ c.qCert.realMatrix.PosDef ∧
    (c.rho : ℝ)^2 • c.pCert.realMatrix - (ratMatReal c.A)ᵀ * c.pCert.realMatrix * ratMatReal c.A =
      c.qCert.realMatrix := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hp⟩, hq⟩, he⟩ := h
  refine ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, c.pCert.realMatrix_posDef hp,
    c.qCert.realMatrix_posDef hq, ?_⟩
  simpa [sq] using ratMatEq_real_sound he

theorem sound (h : c.verify = true) :
    0 ≤ (c.rho : ℝ) ∧ (c.rho : ℝ) < 1 ∧
    ∀ x, (ratMatReal c.A *ᵥ x) ⬝ᵥ (c.pCert.realMatrix *ᵥ (ratMatReal c.A *ᵥ x)) ≤
      (c.rho : ℝ)^2 * (x ⬝ᵥ (c.pCert.realMatrix *ᵥ x)) := by
  obtain ⟨hlo, hhi, _, hq, he⟩ := c.sound_stein h
  refine ⟨hlo, hhi, fun x => ?_⟩
  have hn := hq.posSemidef.dotProduct_mulVec_nonneg x
  rw [← he, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    star_trivial x, dotProduct_comm (c.pCert.realMatrix *ᵥ _)] at hn
  exact sub_nonneg.mp hn

end RatDiscreteContractionCert

/-- For the symmetric block matrix with diagonal blocks A, D and upper-right block B,
the witness X solves A X = B. The two factorizations certify A and D - Bᵀ X. -/
structure RatSchurComplementCert (n m : ℕ) where
  aCert : RatLDLT n
  B : Matrix (Fin n) (Fin m) ℚ
  D : Matrix (Fin m) (Fin m) ℚ
  X : Matrix (Fin n) (Fin m) ℚ
  schurCert : RatLDLT m

namespace RatSchurComplementCert

variable (c : RatSchurComplementCert n m)

def verify : Bool :=
  c.aCert.verify && c.schurCert.verify && ratMatEq (c.aCert.A * c.X) c.B &&
    ratMatEq (c.D - c.Bᵀ * c.X) c.schurCert.A

theorem sound (h : c.verify = true) :
    c.aCert.realMatrix.PosDef ∧ c.schurCert.realMatrix.PosDef ∧
    ratMatReal c.D - (ratMatReal c.B)ᵀ * c.aCert.realMatrix⁻¹ * ratMatReal c.B =
      c.schurCert.realMatrix ∧
    (Matrix.fromBlocks c.aCert.realMatrix (ratMatReal c.B) (ratMatReal c.B)ᵀ
      (ratMatReal c.D)).PosDef := by
  classical
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hs⟩, hx⟩, he⟩ := h
  have pivot := c.aCert.realMatrix_posDef ha
  have schur := c.schurCert.realMatrix_posDef hs
  let := pivot.isUnit.invertible
  have solve : c.aCert.realMatrix * ratMatReal c.X = ratMatReal c.B := by
    simpa only [ratMatReal_mul, ratMatReal_ldlt] using ratMatEq_real_sound hx
  have inverse_solve : c.aCert.realMatrix⁻¹ * ratMatReal c.B = ratMatReal c.X := by
    rw [← solve, Matrix.inv_mul_cancel_left_of_invertible]
  have complement : ratMatReal c.D - (ratMatReal c.B)ᵀ * c.aCert.realMatrix⁻¹ * ratMatReal c.B =
      c.schurCert.realMatrix := by
    rw [Matrix.mul_assoc, inverse_solve]
    simpa only [ratMatReal_sub, ratMatReal_mul, ratMatReal_transpose, ratMatReal_ldlt] using
      ratMatEq_real_sound he
  refine ⟨pivot, schur, complement, ?_⟩
  have psd := (Matrix.PosDef.fromBlocks₁₁ (ratMatReal c.B) (ratMatReal c.D) pivot).2
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, complement] using schur.posSemidef)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at psd
  apply psd.posDef_iff_isUnit.mpr
  let : Invertible (ratMatReal c.D - (ratMatReal c.B)ᵀ * ⅟c.aCert.realMatrix * ratMatReal c.B) := by
    rw [Matrix.invOf_eq_nonsing_inv, complement]
    exact schur.isUnit.invertible
  let := Matrix.fromBlocks₁₁Invertible c.aCert.realMatrix (ratMatReal c.B) (ratMatReal c.B)ᵀ
    (ratMatReal c.D)
  exact isUnit_of_invertible _

end RatSchurComplementCert

section

attribute [local semireducible] Rat.add Rat.mul Rat.inv Rat.sub

private def scaledIdentityCert (q : ℚ) : RatLDLT 2 :=
  ⟨q • 1, 1, fun _ => q⟩

-- I lies strictly between 0 and 2 I on nonzero vectors.
example : (RatRayleighCert.mk (n := 2) 1 0 2 (scaledIdentityCert 1)
    (scaledIdentityCert 1)).verify = true := by decide

-- A = I/2, P = I and ρ = 3/4 give Q = (5/16) I.
example : (RatDiscreteContractionCert.mk (n := 2) ((1/2 : ℚ) • 1) (3/4)
    (scaledIdentityCert 1) (scaledIdentityCert (5/16))).verify = true := by decide

end

end ControlPaperLib.CertificateCheckers
