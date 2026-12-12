import ControlPaperLib.CertificateCheckers.MatrixCertificates
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Matrix.Order

/-! Exact rational Gram certificates and polynomial inequalities on semialgebraic sets. -/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open scoped BigOperators Matrix
open MvPolynomial

variable {n m k : ℕ}

/-- The same rational data as a strict LDLᵀ certificate, allowing zero pivots. -/
structure RatLDLTPSD (m : ℕ) extends RatLDLT m

namespace RatLDLTPSD

variable (c : RatLDLTPSD m)

def verify : Bool :=
  c.isUnitLower && decide (∀ i, 0 ≤ c.d i) && c.matchesFactorization

theorem factorization (h : c.verify = true) :
    c.A = c.L * Matrix.diagonal c.d * c.Lᵀ := by
  have hf : ∀ i j, c.A i j = ∑ k, c.L i k * c.d k * c.L j k := by
    simpa [RatLDLT.matchesFactorization] using (Bool.and_eq_true_iff.mp h).2
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hf]

theorem posSemidef (h : c.verify = true) : (ratMatReal c.A).PosSemidef := by
  have hd : ∀ i, 0 ≤ c.d i :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have hD : (ratMatReal (Matrix.diagonal c.d)).PosSemidef := by
    rw [ratMatReal, Matrix.diagonal_map Rat.cast_zero, Matrix.posSemidef_diagonal_iff]
    exact fun i => Rat.cast_nonneg.mpr (hd i)
  rw [c.factorization h, ratMatReal_mul, ratMatReal_mul, ratMatReal_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (ratMatReal c.L)

end RatLDLTPSD

theorem RatLDLT.verify_psd (c : RatLDLT m) (h : c.verify = true) :
    (RatLDLTPSD.mk c).verify = true := by
  simp only [RatLDLT.verify, RatLDLT.isDiagPos, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨h.1.1, decide_eq_true (fun i => (h.1.2 i).le)⟩, h.2⟩

/-- The Gram polynomial, with the same formula over the rational and real coefficient rings. -/
noncomputable def gramPoly {R : Type*} [CommSemiring R]
    (basis : Fin m → MvPolynomial (Fin n) R) (G : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin n) R :=
  ∑ i, ∑ j, C (G i j) * basis i * basis j

/-- For a fixed monomial family the Gram equations are linear in the entries of G.
Each coefficient collects all ordered pairs with the indicated exponent sum. -/
theorem eq_gramPoly_iff_coeff {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) (e : Fin m → Fin n →₀ ℕ)
    (G : Matrix (Fin m) (Fin m) R) :
    p = gramPoly (fun i => monomial (e i) 1) G ↔
      ∀ a, p.coeff a = ∑ i, ∑ j, if e i + e j = a then G i j else 0 := by
  have h (a : Fin n →₀ ℕ) :
      (gramPoly (fun i => monomial (e i) 1) G).coeff a =
        ∑ i, ∑ j, if e i + e j = a then G i j else 0 := by
    simp only [gramPoly, coeff_sum, C_mul_monomial, monomial_mul_monomial, mul_one,
      coeff_monomial]
  exact ⟨fun hp a => hp.symm ▸ h a, fun hp => MvPolynomial.ext _ _ fun a =>
    (hp a).trans (h a).symm⟩

/-- All symmetric Gram representations form an affine subspace before imposing PSD. -/
def gramAffineSubspace {R : Type*} [CommRing R] (p : MvPolynomial (Fin n) R)
    (basis : Fin m → MvPolynomial (Fin n) R) : AffineSubspace R (Matrix (Fin m) (Fin m) R) where
  carrier := {G | G.IsSymm ∧ p = gramPoly basis G}
  smul_vsub_vadd_mem' r A B D hA hB hD := by
    refine ⟨((hA.1.sub hB.1).smul r).add hD.1, ?_⟩
    change p = gramPoly basis (r • (A - B) + D)
    have he : gramPoly basis (r • (A - B) + D) =
        C r * (gramPoly basis A - gramPoly basis B) + gramPoly basis D := by
      simp only [gramPoly, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        map_add, map_mul, map_sub, add_mul, mul_sub, sub_mul, mul_assoc, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [he, ← hA.2, ← hB.2, ← hD.2, sub_self, mul_zero, zero_add]

theorem mem_gramAffineSubspace_iff {R : Type*} [CommRing R] (p : MvPolynomial (Fin n) R)
    (e : Fin m → Fin n →₀ ℕ) (G : Matrix (Fin m) (Fin m) R) :
    G ∈ gramAffineSubspace p (fun i => monomial (e i) 1) ↔
      G.IsSymm ∧ ∀ a, p.coeff a = ∑ i, ∑ j, if e i + e j = a then G i j else 0 :=
  and_congr_right' (eq_gramPoly_iff_coeff p e G)

private theorem gramPoly_transpose_mul (basis : Fin m → MvPolynomial (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) :
    gramPoly basis (Bᵀ * B) = ∑ r, (∑ i, C (B r i) * basis i) ^ 2 := by
  simp only [gramPoly, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
    Finset.sum_mul]
  calc
    _ = ∑ i, ∑ r, ∑ j, C (B r i) * C (B r j) * basis i * basis j := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring

open scoped MatrixOrder in
theorem gramPoly_isSumSq (basis : Fin m → MvPolynomial (Fin n) ℝ)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef) : IsSumSq (gramPoly basis G) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    gramPoly_transpose_mul]
  exact IsSumSq.sum_sq _ _

private theorem exists_fin_sum_sq {p : MvPolynomial (Fin n) ℝ} (h : IsSumSq p) :
    ∃ k, ∃ f : Fin k → MvPolynomial (Fin n) ℝ, p = ∑ r, f r ^ 2 := by
  induction h with
  | zero => exact ⟨0, 0, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨k, f, rfl⟩ := ih
    exact ⟨k + 1, Fin.cons a f, by simp [Fin.sum_univ_succ, sq]⟩

/-- Real SOS is equivalent to a real PSD Gram representation in some finite monomial
family. No rationality of a Gram matrix is inferred from a real SOS decomposition. -/
theorem isSumSq_iff_exists_gramPoly (p : MvPolynomial (Fin n) ℝ) :
    IsSumSq p ↔ ∃ m, ∃ e : Fin m → Fin n →₀ ℕ, ∃ G : Matrix (Fin m) (Fin m) ℝ,
      G.PosSemidef ∧ p = gramPoly (fun i => monomial (e i) 1) G := by
  classical
  constructor
  · intro h
    obtain ⟨k, f, hp⟩ := exists_fin_sum_sq h
    let s := Finset.univ.biUnion fun r => (f r).support
    let E := (Fintype.equivFin ↥s).symm
    let e := fun i => (E i).val
    let B : Matrix (Fin k) (Fin (Fintype.card ↥s)) ℝ := fun r i => (f r).coeff (e i)
    refine ⟨_, e, Bᵀ * B, ?_, ?_⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    rw [hp, gramPoly_transpose_mul]
    refine Finset.sum_congr rfl fun r _ => congrArg (· ^ 2) ?_
    simp only [B, C_mul_monomial, mul_one, e]
    rw [E.sum_comp (fun a : ↥s => monomial a.val ((f r).coeff a.val)),
      Finset.sum_coe_sort s (fun a => monomial a ((f r).coeff a))]
    refine (f r).as_sum.trans (Finset.sum_subset ?_ ?_)
    · exact fun a ha => Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ha⟩
    · intro a _ ha
      rw [notMem_support_iff.mp ha, monomial_zero]
  · rintro ⟨m, e, G, hG, rfl⟩
    exact gramPoly_isSumSq _ hG

section Rational

variable {p : MvPolynomial (Fin n) ℚ}
    (basis : Fin m → MvPolynomial (Fin n) ℚ)

/-- Evaluation after extending the coefficients along the canonical map ℚ → ℝ. -/
theorem gramPoly_eval_eq_quadForm (G : Matrix (Fin m) (Fin m) ℚ) (x : Fin n → ℝ) :
    eval x (MvPolynomial.map (Rat.castHom ℝ) (gramPoly basis G)) =
      (fun i => eval x (MvPolynomial.map (Rat.castHom ℝ) (basis i))) ⬝ᵥ
        (ratMatReal G *ᵥ fun i => eval x (MvPolynomial.map (Rat.castHom ℝ) (basis i))) := by
  simp only [gramPoly, map_sum, map_mul, map_C, eval_C, dotProduct, Matrix.mulVec,
    ratMatReal, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.coe_castHom, mul_comm (G i j : ℝ), mul_assoc]

theorem ratGramSOS_isSumSq (c : RatLDLTPSD m) (hp : p = gramPoly basis c.A)
    (hc : c.verify = true) : IsSumSq (MvPolynomial.map (Rat.castHom ℝ) p) := by
  rw [hp]
  simp only [gramPoly, map_sum, map_mul, map_C]
  exact gramPoly_isSumSq (fun i => MvPolynomial.map (Rat.castHom ℝ) (basis i))
    (c.posSemidef hc)

theorem ratGramSOS_nonneg (c : RatLDLTPSD m) (hp : p = gramPoly basis c.A)
    (hc : c.verify = true) (x : Fin n → ℝ) :
    0 ≤ eval x (MvPolynomial.map (Rat.castHom ℝ) p) := by
  rw [hp, gramPoly_eval_eq_quadForm]
  simpa only [star_trivial] using (c.posSemidef hc).dotProduct_mulVec_nonneg
    (fun i => eval x (MvPolynomial.map (Rat.castHom ℝ) (basis i)))

theorem ratGramSOS_pos_of_ne_zero (c : RatLDLT m) (hp : p = gramPoly basis c.A)
    (hc : c.verify = true) (x : Fin n → ℝ)
    (hx : (fun i => eval x (MvPolynomial.map (Rat.castHom ℝ) (basis i))) ≠ 0) :
    0 < eval x (MvPolynomial.map (Rat.castHom ℝ) p) := by
  rw [hp, gramPoly_eval_eq_quadForm, ratMatReal_ldlt]
  simpa only [star_trivial] using (c.realMatrix_posDef hc).dotProduct_mulVec_pos hx

/-- Each multiplier can have its own basis size, including the empty basis for zero. -/
def HasRatGramSOS (p : MvPolynomial (Fin n) ℚ) : Prop :=
  ∃ m, ∃ b : Fin m → MvPolynomial (Fin n) ℚ, ∃ c : RatLDLTPSD m,
    p = gramPoly b c.A ∧ c.verify = true

theorem HasRatGramSOS.nonneg (h : HasRatGramSOS p) (x : Fin n → ℝ) :
    0 ≤ eval x (MvPolynomial.map (Rat.castHom ℝ) p) := by
  obtain ⟨_, b, c, hp, hc⟩ := h
  exact ratGramSOS_nonneg b c hp hc x

/-- A verified SOS remainder and verified SOS multipliers certify the inequality
on the common nonnegative region of the constraint polynomials. -/
theorem sos_nonneg_on_semialgebraic_set (s₀ : MvPolynomial (Fin n) ℚ)
    (s g : Fin k → MvPolynomial (Fin n) ℚ)
    (hp : p = s₀ + ∑ j, s j * g j) (h₀ : HasRatGramSOS s₀) (hs : ∀ j, HasRatGramSOS (s j))
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ eval x (MvPolynomial.map (Rat.castHom ℝ) (g j))) :
    0 ≤ eval x (MvPolynomial.map (Rat.castHom ℝ) p) := by
  rw [hp]
  simp only [map_add, map_sum, map_mul]
  exact add_nonneg (h₀.nonneg x) (Finset.sum_nonneg fun j _ =>
    mul_nonneg ((hs j).nonneg x) (hx j))

end Rational

/-- Formal Lie derivative of a rational polynomial along a polynomial field. -/
noncomputable def polyLieDerivative (V : MvPolynomial (Fin n) ℚ)
    (f : Fin n → MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  ∑ i, pderiv i V * f i

/-- The formal polynomial computes the actual time derivative along any solution. -/
theorem polyLieDerivative_hasDerivAt (V : MvPolynomial (Fin n) ℚ)
    (f : Fin n → MvPolynomial (Fin n) ℚ) (u : ℝ → Fin n → ℝ) (t : ℝ)
    (hu : ∀ i, HasDerivAt (fun s => u s i)
      (eval (u t) (MvPolynomial.map (Rat.castHom ℝ) (f i))) t) :
    HasDerivAt (fun s => eval (u s) (MvPolynomial.map (Rat.castHom ℝ) V))
      (eval (u t) (MvPolynomial.map (Rat.castHom ℝ) (polyLieDerivative V f))) t := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [polyLieDerivative, hasDerivAt_const]
  | add p q hp hq =>
    simp only [polyLieDerivative, map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have hmul : polyLieDerivative (p * X j) f =
        polyLieDerivative p f * X j + p * f j := by
      simp only [polyLieDerivative, pderiv_mul, pderiv_X, Pi.single_apply,
        add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
      · simp [mul_ite, ite_mul]
    simp only [hmul, map_add, map_mul, map_X, eval_X]
    exact hp.mul (hu j)

/-- On the sublevel set V ≤ ρ, the SOS multiplier σ certifies strict decay away
from zero. Both positivity and decay have the quadratic margin ε ∑ᵢ xᵢ².
These are the algebraic Lyapunov inequalities, independent of solution existence. -/
theorem sos_sublevel_lyapunov_certificate (V σ : MvPolynomial (Fin n) ℚ)
    (f : Fin n → MvPolynomial (Fin n) ℚ) (ε ρ : ℚ) (hε : 0 < ε)
    (hV : HasRatGramSOS (V - C ε * ∑ i : Fin n, X i ^ 2))
    (hσ : HasRatGramSOS σ)
    (hD : HasRatGramSOS (-polyLieDerivative V f - C ε * (∑ i : Fin n, X i ^ 2) -
      σ * (C ρ - V)))
    (x : Fin n → ℝ) (hx : x ≠ 0) (hsub : eval x (MvPolynomial.map (Rat.castHom ℝ) V) ≤ ρ) :
    0 < eval x (MvPolynomial.map (Rat.castHom ℝ) V) ∧
    eval x (MvPolynomial.map (Rat.castHom ℝ) (polyLieDerivative V f)) < 0 := by
  have hpos : 0 < (ε : ℝ) * ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact mul_pos (Rat.cast_pos.mpr hε) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)
  have hv := hV.nonneg x
  have hd := hD.nonneg x
  simp only [map_sub, map_neg, map_mul, map_sum, map_pow, map_X, eval_X, map_C, eval_C,
    Rat.coe_castHom] at hv hd
  have hmul := mul_nonneg (hσ.nonneg x) (sub_nonneg.mpr hsub)
  have hdecay := sub_nonneg.mp (hmul.trans (sub_nonneg.mp hd))
  exact ⟨hpos.trans_le (sub_nonneg.mp hv), neg_pos.mp (hpos.trans_le hdecay)⟩

section Quartic

attribute [local semireducible] Rat.add Rat.mul Rat.inv Rat.sub

private def quarticCert : RatLDLT 3 where
  A := !![1, -1, 0; -1, 2, 0; 0, 0, 1]
  L := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  d := fun _ => 1

private theorem quarticCert_verified : quarticCert.verify = true := by decide

/-- Exact Gram check for the basis (X², Y, X) with a nonzero off-diagonal entry. -/
theorem quartic_gram_nonneg (x y : ℝ) :
    0 ≤ x ^ 4 - 2 * x ^ 2 * y + 2 * y ^ 2 + x ^ 2 := by
  let p : MvPolynomial (Fin 2) ℚ :=
    X 0 ^ 4 - 2 * X 0 ^ 2 * X 1 + 2 * X 1 ^ 2 + X 0 ^ 2
  let b : Fin 3 → MvPolynomial (Fin 2) ℚ := ![X 0 ^ 2, X 1, X 0]
  have hp : p = gramPoly b quarticCert.A := by
    simp [p, gramPoly, b, quarticCert, Fin.sum_univ_three, map_ofNat]
    ring
  have h := ratGramSOS_nonneg b ⟨quarticCert⟩ hp
    (quarticCert.verify_psd quarticCert_verified) ![x, y]
  simpa [p] using h

end Quartic

end ControlPaperLib.CertificateCheckers
