import ControlPaperLib.Foundations.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Single-input pole assignment

The feedback convention is `A - b k`. The rows of the coordinate map are
`q A^i`, where `q` is the last row of the inverse controllability matrix.
Cayley–Hamilton identifies the final row in these coordinates. Replacing
the characteristic polynomial by the target polynomial gives Ackermann's gain.
-/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Matrix Polynomial

noncomputable section

variable {n : ℕ}

/-- The columns are the successive input directions `b, A b, …, A^(n-1) b`. -/
def singleInputCtrbMatrix (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (A ^ j.val *ᵥ b) i

/-- Superdiagonal shift with negative coefficients in ascending order in the last row. -/
def companionMatrix (p : ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => if h : i.val + 1 < n then Pi.single ⟨i.val + 1, h⟩ 1
    else fun j => -p.coeff j.val

private def lastVector (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val + 1 = n then 1 else 0

private theorem lastVector_succ (m : ℕ) :
    lastVector (m + 1) = Pi.single (Fin.last m) 1 := by
  funext i
  simp [lastVector, Pi.single_apply, Fin.ext_iff]

variable (A : Matrix (Fin n) (Fin n) ℝ) (b q : Fin n → ℝ)

/-- Ackermann's row gain for negative state feedback. -/
def ackermannGain (p : ℝ[X]) : Fin n → ℝ :=
  (lastVector n ᵥ* (singleInputCtrbMatrix A b)⁻¹) ᵥ* aeval A p

private def powerRows : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => q ᵥ* A ^ i.val

private theorem powerRows_mul (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    powerRows A q * A = companionMatrix p * powerRows A q +
      vecMulVec (lastVector n) (q ᵥ* aeval A p) := by
  ext i j
  rw [Matrix.add_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, vecMulVec_apply]
  change ((q ᵥ* A ^ i.val) ᵥ* A) j = _
  rw [vecMul_vecMul, ← pow_succ]
  by_cases h : i.val + 1 < n
  · have hi : (companionMatrix (n := n) p) i = Pi.single ⟨i.val + 1, h⟩ 1 := dite_eq_left h
    rw [hi, single_one_vecMul]
    simp [powerRows, lastVector, h.ne]
  · have he : i.val + 1 = n := by omega
    have hc : p.coeff n = 1 := hd ▸ hp.coeff_natDegree
    rw [he, aeval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_smul,
      ← Fin.sum_univ_eq_sum_range, vecMul_add, vecMul_sum]
    rw [vecMul_eq_sum (companionMatrix p i)]
    simp [companionMatrix, lastVector, he, powerRows, vecMul_smul,
      Finset.sum_neg_distrib]

private theorem powerRows_charpoly :
    powerRows A q * A = companionMatrix A.charpoly * powerRows A q := by
  rw [powerRows_mul A q A.charpoly A.charpoly_monic (by simp)]
  simp [aeval_self_charpoly]

private theorem powerRows_companion (m : ℕ) (p : ℝ[X]) :
    powerRows (companionMatrix p) (Pi.single (0 : Fin (m + 1)) 1) = 1 := by
  have shift (k : ℕ) (hk : k < m + 1) :
      Pi.single (0 : Fin (m + 1)) 1 ᵥ* (companionMatrix p) ^ k = Pi.single ⟨k, hk⟩ 1 := by
    induction k with
    | zero => rw [pow_zero, vecMul_one]; rfl
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, ih (by omega), single_one_vecMul]
      exact dite_eq_left hk
  ext i j
  change (Pi.single (0 : Fin (m + 1)) 1 ᵥ* (companionMatrix p) ^ i.val) j = _
  rw [shift i.val i.isLt]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The companion matrix realizes its defining monic polynomial, including degree zero. -/
theorem companionMatrix_charpoly (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    (companionMatrix (n := n) p).charpoly = p := by
  cases n with
  | zero => exact Matrix.charpoly_isEmpty.trans (isMonicOfDegree_zero_iff.mp ⟨hd, hp⟩).symm
  | succ m =>
    let M := companionMatrix (n := m + 1) p
    have h := powerRows_charpoly M (Pi.single 0 1)
    rw [powerRows_companion, Matrix.one_mul, Matrix.mul_one] at h
    have hm : M.charpoly.natDegree = m + 1 := by simp
    ext k
    rcases lt_trichotomy k (m + 1) with hk | rfl | hk
    · have he := congrArg (fun B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ =>
        B (Fin.last m) ⟨k, hk⟩) h
      simpa [M, companionMatrix] using he.symm
    · exact (hm ▸ M.charpoly_monic.coeff_natDegree).trans (hd ▸ hp.coeff_natDegree).symm
    · rw [coeff_eq_zero_of_natDegree_lt (hm.trans_lt hk),
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)]

private theorem ctrb_dual (hc : IsUnit (singleInputCtrbMatrix A b).det) :
    (lastVector n ᵥ* (singleInputCtrbMatrix A b)⁻¹) ᵥ* singleInputCtrbMatrix A b =
      lastVector n := by
  rw [vecMul_vecMul, nonsing_inv_mul _ hc, vecMul_one]

private theorem powerRows_input (hq : q ᵥ* singleInputCtrbMatrix A b = lastVector n) :
    powerRows A q *ᵥ b = lastVector n := by
  funext i
  change (q ᵥ* A ^ i.val) ⬝ᵥ b = _
  rw [← dotProduct_mulVec]
  exact congrFun hq i

/-- Reversing the rows of the product with the controllability matrix gives
an upper triangular matrix with ones on the diagonal. -/
private theorem powerRows_unit (hq : q ᵥ* singleInputCtrbMatrix A b = lastVector n) :
    IsUnit (powerRows A q).det := by
  let M := (powerRows A q * singleInputCtrbMatrix A b).submatrix Fin.revPerm id
  have he (i j : Fin n) (h : j ≤ i) : M i j = if i = j then 1 else 0 := by
    have hij : i.rev.val + j.val < n := by rw [Fin.val_rev]; omega
    change (q ᵥ* A ^ i.rev.val) ⬝ᵥ (A ^ j.val *ᵥ b) = _
    rw [dotProduct_mulVec, vecMul_vecMul, ← pow_add, ← dotProduct_mulVec]
    change (q ᵥ* singleInputCtrbMatrix A b) ⟨_, hij⟩ = _
    rw [hq]
    simp only [lastVector, Fin.val_rev]
    split_ifs <;> first | rfl | omega
  have ht : M.IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [he i j h.le, ite_eq_right h.ne']
  have hu : IsUnit M.det := by
    rw [det_of_isUpperTriangular ht]
    simp [fun i => he i i le_rfl]
  unfold M at hu
  rw [det_permute, det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff] at hu
  exact isUnit_iff_ne_zero.mpr hu.2.1

private theorem powerRows_ctrb (hq : q ᵥ* singleInputCtrbMatrix A b = lastVector n) :
    powerRows A q * singleInputCtrbMatrix A b =
      singleInputCtrbMatrix (companionMatrix A.charpoly) (lastVector n) := by
  have hpow (j : ℕ) : powerRows A q * A ^ j =
      companionMatrix A.charpoly ^ j * powerRows A q := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, powerRows_charpoly,
        ← Matrix.mul_assoc, pow_succ]
  ext i j
  change (powerRows A q *ᵥ (A ^ j.val *ᵥ b)) i = _
  rw [mulVec_mulVec, hpow, ← mulVec_mulVec, powerRows_input A b q hq]
  rfl

/-- The change of basis is the controllability matrix times the inverse
controllability matrix of the companion pair. Its inverse has rows `e_lastᵀ C⁻¹ A^i`. -/
theorem exists_companion_similarity_of_isUnit_ctrb {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (b : Fin (m + 1) → ℝ)
    (hc : IsUnit (singleInputCtrbMatrix A b).det) :
    ∃ T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsUnit T.det ∧
      T⁻¹ * A * T = companionMatrix A.charpoly ∧ T⁻¹ *ᵥ b = Pi.single (Fin.last m) 1 := by
  let q := lastVector (m + 1) ᵥ* (singleInputCtrbMatrix A b)⁻¹
  have hq := ctrb_dual A b hc
  have hu := powerRows_unit A b q hq
  let T := singleInputCtrbMatrix A b *
    (singleInputCtrbMatrix (companionMatrix A.charpoly) (lastVector (m + 1)))⁻¹
  have hT : T = (powerRows A q)⁻¹ := by
    unfold T
    rw [← powerRows_ctrb A b q hq, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hc, Matrix.one_mul]
  refine ⟨T, ?_⟩
  rw [hT]
  refine ⟨isUnit_nonsing_inv_det _ hu, ?_⟩
  rw [nonsing_inv_nonsing_inv _ hu, powerRows_charpoly, Matrix.mul_assoc,
    mul_nonsing_inv _ hu, Matrix.mul_one, powerRows_input A b q hq, lastVector_succ]
  exact ⟨rfl, rfl⟩

/-- Ackermann's formula assigns every monic real target of the state dimension. -/
theorem ackermann_charpoly_eq (p : ℝ[X]) (hc : IsUnit (singleInputCtrbMatrix A b).det)
    (hp : p.Monic) (hd : p.natDegree = n) :
    (A - vecMulVec b (ackermannGain A b p)).charpoly = p := by
  let q := lastVector n ᵥ* (singleInputCtrbMatrix A b)⁻¹
  let S := powerRows A q
  have hq := ctrb_dual A b hc
  have hu : IsUnit S.det := powerRows_unit A b q hq
  have h : S * (A - vecMulVec b (ackermannGain A b p)) = companionMatrix p * S := by
    unfold S
    rw [Matrix.mul_sub, mul_vecMulVec, powerRows_input A b q hq, powerRows_mul A q p hp hd]
    exact add_sub_cancel_right _ _
  calc
    _ = (S * (A - vecMulVec b (ackermannGain A b p)) * S⁻¹).charpoly := by
      rw [charpoly_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = p := by
      rw [h, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
        companionMatrix_charpoly p hp hd]

/-- Single-input pole assignment with an explicit witness for the gain. -/
theorem ackermann_pole_assignment (hc : IsUnit (singleInputCtrbMatrix A b).det)
    (p : ℝ[X]) (hp : p.Monic ∧ p.natDegree = n) :
    ∃ k : Fin n → ℝ, (A - vecMulVec b k).charpoly = p :=
  ⟨ackermannGain A b p, ackermann_charpoly_eq A b p hc hp.1 hp.2⟩

/-- Placing all roots at `-1` gives a continuous-time stabilizing feedback. -/
theorem exists_hurwitz_feedback_of_controllable (hc : IsUnit (singleInputCtrbMatrix A b).det) :
    ∃ k : Fin n → ℝ, IsHurwitzPoly (A - vecMulVec b k).charpoly := by
  have hm := (isMonicOfDegree_X_add_one (1 : ℝ)).pow n
  obtain ⟨k, hk⟩ := ackermann_pole_assignment A b hc _ ⟨hm.monic, by simp⟩
  refine ⟨k, ?_⟩
  rw [hk]
  suffices ∀ d : ℕ, IsHurwitzPoly ((X + C (1 : ℝ)) ^ d) from this n
  intro d
  induction d with
  | zero => simp [IsHurwitzPoly, IsRoot]
  | succ d ih =>
    rw [pow_succ, isHurwitzPoly_mul_iff, routhHurwitz_deg1]
    exact ⟨ih, zero_lt_one⟩

/-- A left eigenvector annihilating the input survives every state feedback,
so its eigenvalue is a fixed root of the closed-loop characteristic polynomial. -/
theorem charpoly_feedback_invariance_on_uncontrollable
    {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K)
    {v : Fin n → K} {μ : K} (hv : v ≠ 0) (he : Aᵀ *ᵥ v = μ • v)
    (hb : v ⬝ᵥ b = 0) (k : Fin n → K) :
    (A - vecMulVec b k)ᵀ *ᵥ v = μ • v ∧ (A - vecMulVec b k).charpoly.IsRoot μ := by
  have h : (A - vecMulVec b k)ᵀ *ᵥ v = μ • v := by
    rw [mulVec_transpose, vecMul_sub, vecMul_vecMulVec, hb, zero_smul, sub_zero,
      ← mulVec_transpose, he]
  refine ⟨h, ?_⟩
  rw [← charpoly_transpose, ← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩

/-- On a row annihilating the controllability matrix, powers up to and including
the state dimension agree before and after feedback. -/
private theorem feedback_powers_eq (k : Fin n → ℝ) (hq : q ᵥ* singleInputCtrbMatrix A b = 0)
    (i : ℕ) (hi : i ≤ n) :
    q ᵥ* (A - vecMulVec b k) ^ i = q ᵥ* A ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hz : q ⬝ᵥ (A ^ i *ᵥ b) = 0 := congrFun hq ⟨i, hi⟩
    rw [pow_succ, ← vecMul_vecMul, ih (by omega), vecMul_sub, vecMul_vecMulVec,
      ← dotProduct_mulVec, hz, zero_smul, sub_zero, vecMul_vecMul, pow_succ]

/-- Single-input controllability is equivalent to arbitrary pole assignment.
For necessity, the single target `charpoly A + 1` suffices in positive dimension.
The argument also covers systems without any real eigenvalues. -/
theorem isUnit_ctrb_iff_pole_assignment :
    IsUnit (singleInputCtrbMatrix A b).det ↔
      ∀ p : ℝ[X], p.Monic ∧ p.natDegree = n → ∃ k : Fin n → ℝ,
        (A - vecMulVec b k).charpoly = p := by
  refine ⟨ackermann_pole_assignment A b, fun h => ?_⟩
  by_contra hc
  rw [isUnit_iff_ne_zero, not_ne_iff] at hc
  obtain ⟨v, hv, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hc
  have hn : 0 < n := by
    by_contra! hn
    exact hv (funext fun i => by have := i.isLt; omega)
  have hd : A.charpoly.natDegree = n := by simp
  have hm : IsMonicOfDegree A.charpoly n := ⟨hd, A.charpoly_monic⟩
  have hp := hm.add_right (q := 1) (by simpa using hn)
  obtain ⟨k, hk⟩ := h _ ⟨hp.monic, hp.natDegree_eq⟩
  let B := A - vecMulVec b k
  have he : v ᵥ* aeval B (A.charpoly + 1) = v ᵥ* aeval A (A.charpoly + 1) := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, hp.natDegree_eq, vecMul_sum, vecMul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [vecMul_smul, vecMul_smul, feedback_powers_eq A b v k hz i
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hB : aeval B (A.charpoly + 1) = 0 := hk ▸ B.aeval_self_charpoly
  rw [hB, vecMul_zero, map_add, map_one, aeval_self_charpoly, zero_add, vecMul_one] at he
  exact hv he.symm

end

end ControlPaperLib.Foundations
