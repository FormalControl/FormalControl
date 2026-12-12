import ControlPaperLib.Foundations.LinearControl
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Minimal realization of a Markov sequence

The block at time zero is the first strictly proper Markov parameter. A rank-attaining
finite section of the Hankel matrix determines every extension by matrix multiplication.
Applying this identity to successive block columns gives the Ho–Kalman realization
and proves its correctness for all times, including the case of rank zero.

Reference: B. L. Ho and R. E. Kalman, *Effective construction of linear state-variable
models from input/output functions*, Regelungstechnik 14 (1966), 545–548.
-/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Matrix Polynomial

noncomputable section

variable {n m p r s t : ℕ}

/-- Zero-indexed Markov sequence. Entry `k` is the classical `H_{k+1} = C A^k B`,
so entry zero is `C B`, with no direct feedthrough term. -/
def markovSeq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) : Matrix (Fin p) (Fin m) ℝ :=
  C * A ^ k * B

/-- A realization reproduces every Markov parameter. -/
def IsRealization (H : ℕ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∀ k, markovSeq A B C k = H k

/-- Minimality compares the state dimension with that of every finite real realization. -/
def IsMinimalRealization (H : ℕ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  IsRealization H A B C ∧ ∀ {d : ℕ} (A' : Matrix (Fin d) (Fin d) ℝ)
    (B' : Matrix (Fin d) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin d) ℝ),
      IsRealization H A' B' C' → n ≤ d

/-- The first `n` blocks of reachable columns span the state space. -/
def IsControllable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Function.Surjective (controllabilityMatrix A B n).mulVec

/-- The first `n` blocks of observations distinguish all states. -/
def IsObservable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  Function.Injective (observabilityMatrix A C n).mulVec

/-- The finite block Hankel matrix has zero-indexed block `(i,j)` equal to `H (i+j)`. -/
def blockHankel (H : ℕ → Matrix (Fin p) (Fin m) ℝ) (s t : ℕ) :
    Matrix (Fin s × Fin p) (Fin t × Fin m) ℝ :=
  fun i j => H (i.1.val + j.1.val) i.2 j.2

/-- The rank of the infinite block Hankel matrix is the attained maximum of the
ranks of all its finite rectangular sections. -/
def HasHankelRank (H : ℕ → Matrix (Fin p) (Fin m) ℝ) (r : ℕ) : Prop :=
  (∀ s t, (blockHankel H s t).rank ≤ r) ∧ ∃ s t, (blockHankel H s t).rank = r

variable {H : ℕ → Matrix (Fin p) (Fin m) ℝ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin p) (Fin n) ℝ}

/-- The block Hankel factorization induced by a realization, for arbitrary horizons. -/
theorem IsRealization.blockHankel_eq (h : IsRealization H A B C) (s t : ℕ) :
    blockHankel H s t = observabilityMatrix A C s * controllabilityMatrix A B t := by
  ext i j
  unfold blockHankel
  rw [← h, markovSeq, pow_add, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc C]
  rfl

private theorem shifted_factorization (h : IsRealization H A B C) (s t : ℕ) :
    blockHankel (fun k => H (k + 1)) s t =
      observabilityMatrix A C s * A * controllabilityMatrix A B t := by
  have h' : IsRealization (fun k => H (k + 1)) A B (C * A) := by
    intro k
    change _ = H (k + 1)
    rw [← h, markovSeq, markovSeq, pow_succ', ← Matrix.mul_assoc]
  rw [h'.blockHankel_eq]
  congr 1
  ext i j
  change (C * A * A ^ i.1.val) i.2 j = (C * A ^ i.1.val * A) i.2 j
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, ← pow_succ']

/-- Each finite Hankel rank is a lower bound on the order of any realization. -/
theorem IsRealization.rank_le (h : IsRealization H A B C) (s t : ℕ) :
    (blockHankel H s t).rank ≤ n := by
  rw [h.blockHankel_eq]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin n).le)

section Factorization

variable {ι κ α β : Type} [Fintype κ]

private theorem rank_factorization (M : Matrix ι κ ℝ) (h : M.rank = r) :
    ∃ (U : Matrix ι (Fin r) ℝ) (V : Matrix (Fin r) κ ℝ), M = U * V := by
  classical
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℝ] (Fin r → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin]; exact h)
  let u := (LinearMap.range M.mulVecLin).subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp M.mulVecLin.rangeRestrict
  refine ⟨u.toMatrix', v.toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix', toLin'_apply']
  apply LinearMap.ext
  intro x
  simp [u, v]

private theorem left_inverse_of_rank [Fintype ι] {U : Matrix ι (Fin r) ℝ} (h : r ≤ U.rank) :
    ∃ L : Matrix (Fin r) ι ℝ, L * U = 1 := by
  apply Matrix.vecMul_surjective_iff_exists_left_inverse.mp
  apply Matrix.vecMul_surjective_iff_rank_eq_card.mpr
  exact le_antisymm U.rank_le_card_width ((Fintype.card_fin r).le.trans h)

private theorem right_inverse_of_rank {V : Matrix (Fin r) κ ℝ} (h : r ≤ V.rank) :
    ∃ R : Matrix κ (Fin r) ℝ, V * R = 1 := by
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  exact le_antisymm V.rank_le_card_height ((Fintype.card_fin r).le.trans h)

private theorem rank_lower_of_inverse [Fintype ι] {M : Matrix ι κ ℝ} {L : Matrix (Fin r) ι ℝ}
    {R : Matrix κ (Fin r) ℝ} (h : L * M * R = 1) : r ≤ M.rank := by
  have hle := (rank_mul_le_left (L * M) R).trans (rank_mul_le_right L M)
  rwa [h, rank_one, Fintype.card_fin] at hle

/-- A full-rank corner determines every entry of a matrix of the same rank.
The two outer factors may also select entire blocks of rows and columns. -/
private theorem recover_submatrix [Fintype α] [Fintype β] {M : Matrix ι κ ℝ}
    (f : α → ι) (g : β → κ) (L : Matrix (Fin r) α ℝ) (R : Matrix β (Fin r) ℝ)
    (hr : M.rank ≤ r) (hinv : L * M.submatrix f g * R = 1)
    {γ δ : Type} (i : γ → ι) (j : δ → κ) :
    M.submatrix i j = M.submatrix i g * R * (L * M.submatrix f j) := by
  have he := le_antisymm hr ((rank_lower_of_inverse hinv).trans (M.rank_submatrix_le f g))
  obtain ⟨P, Q, hM⟩ := rank_factorization M he
  subst M
  simp only [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id] at hinv ⊢
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (L * _)] at hinv
  have hrev := mul_eq_one_comm.mp hinv
  rw [Matrix.mul_assoc _ _ R, ← Matrix.mul_assoc L, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * R), hrev, Matrix.one_mul]

end Factorization

private def hankelColumn (H : ℕ → Matrix (Fin p) (Fin m) ℝ) (s k : ℕ) :
    Matrix (Fin s × Fin p) (Fin m) ℝ :=
  fun i j => H (i.1.val + k) i.2 j

/-- Recover a block column twice, using first the original rows and then the rows
one time step later. Both identities hold even beyond the chosen finite section. -/
private theorem recover_columns (hr : ∀ a b, (blockHankel H a b).rank ≤ r)
    {L : Matrix (Fin r) (Fin s × Fin p) ℝ} {R : Matrix (Fin t × Fin m) (Fin r) ℝ}
    (hinv : L * blockHankel H s t * R = 1) (k : ℕ) :
    hankelColumn H s k = blockHankel H s t * R * (L * hankelColumn H s k) ∧
    hankelColumn H s (k + 1) =
      blockHankel (fun i => H (i + 1)) s t * R * (L * hankelColumn H s k) := by
  let M := blockHankel H (s + 1) (t + k + 1)
  let f (i : Fin s × Fin p) := (i.1.castSucc, i.2)
  let f' (i : Fin s × Fin p) := (i.1.succ, i.2)
  let g (j : Fin t × Fin m) : Fin (t + k + 1) × Fin m := (⟨j.1.val, by omega⟩, j.2)
  let j (b : Fin m) : Fin (t + k + 1) × Fin m := (⟨k, by omega⟩, b)
  have h := recover_submatrix (M := M) f g L R (hr _ _) hinv
    (γ := Fin s × Fin p) (δ := Fin m)
  refine ⟨h f j, ?_⟩
  have hs : M.submatrix f' g = blockHankel (fun i => H (i + 1)) s t := by
    ext a b
    simp [M, submatrix_apply, blockHankel, f', g, Nat.succ_add]
  have hc : M.submatrix f' j = hankelColumn H s (k + 1) := by
    ext a b
    simp [M, submatrix_apply, blockHankel, f', j, hankelColumn, Nat.succ_add, Nat.add_assoc]
  rw [← hc, ← hs]
  exact h f' j

/-- Ho–Kalman reconstruction from any full rank factorization `U V` of a nonempty
section and any left inverse `L` of `U` and right inverse `R` of `V`. The transition
matrix uses the one-step shifted section. The input and output matrices are the
first block column of `V` and first block row of `U`, respectively. -/
theorem hoKalman_of_factorization (hr : ∀ a b, (blockHankel H a b).rank ≤ r)
    {U : Matrix (Fin (s + 1) × Fin p) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin (t + 1) × Fin m) ℝ}
    {L : Matrix (Fin r) (Fin (s + 1) × Fin p) ℝ}
    {R : Matrix (Fin (t + 1) × Fin m) (Fin r) ℝ}
    (hf : blockHankel H (s + 1) (t + 1) = U * V) (hL : L * U = 1) (hR : V * R = 1) :
    IsMinimalRealization H (L * blockHankel (fun k => H (k + 1)) (s + 1) (t + 1) * R)
      (V.submatrix id (fun j => (0, j))) (U.submatrix (fun i => (0, i)) id) := by
  let A := L * blockHankel (fun k => H (k + 1)) (s + 1) (t + 1) * R
  let B := V.submatrix id (fun j => (0, j))
  let C := U.submatrix (fun i => (0, i)) id
  let D := hankelColumn H (s + 1)
  have hinv : L * blockHankel H (s + 1) (t + 1) * R = 1 := by
    rw [hf, ← Matrix.mul_assoc, hL, Matrix.one_mul, hR]
  have hcol := recover_columns hr hinv
  have hstate (k : ℕ) : A ^ k * B = L * D k := by
    induction k with
    | zero =>
      have hz : D 0 = U * B := by
        change (blockHankel H (s + 1) (t + 1)).submatrix id (fun j => (0, j)) = _
        rw [hf, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
      rw [pow_zero, Matrix.one_mul, hz, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih]
      change A * (L * D k) = L * hankelColumn H (s + 1) (k + 1)
      rw [(hcol k).2]
      simp only [A, D, Matrix.mul_assoc]
  refine ⟨?_, fun A' B' C' h' => (rank_lower_of_inverse hinv).trans (h'.rank_le _ _)⟩
  intro k
  change C * A ^ k * B = H k
  rw [Matrix.mul_assoc, hstate]
  have hD : D k = U * (L * D k) := by
    have hk := (hcol k).1
    rw [hf, Matrix.mul_assoc U, hR, Matrix.mul_one] at hk
    exact hk
  ext i j
  have hentry := congrArg (fun M : Matrix (Fin (s + 1) × Fin p) (Fin m) ℝ =>
    M (0, i) j) hD
  change (U * (L * D k)) (0, i) j = H k i j
  simpa only [D, hankelColumn, Fin.val_zero, zero_add] using hentry.symm

/-- Finite Hankel rank yields a rank-attaining section, its rank factorization
and a minimal realization of precisely that order by the Ho–Kalman formulas. -/
theorem hoKalman_realization (hr : HasHankelRank H r) :
    ∃ (s t : ℕ) (U : Matrix (Fin (s + 1) × Fin p) (Fin r) ℝ)
      (V : Matrix (Fin r) (Fin (t + 1) × Fin m) ℝ)
      (L : Matrix (Fin r) (Fin (s + 1) × Fin p) ℝ)
      (R : Matrix (Fin (t + 1) × Fin m) (Fin r) ℝ),
      blockHankel H (s + 1) (t + 1) = U * V ∧ L * U = 1 ∧ V * R = 1 ∧
      IsMinimalRealization H (L * blockHankel (fun k => H (k + 1)) (s + 1) (t + 1) * R)
        (V.submatrix id (fun j => (0, j))) (U.submatrix (fun i => (0, i)) id) := by
  obtain ⟨s, t, he⟩ := hr.2
  have hrank : (blockHankel H (s + 1) (t + 1)).rank = r := by
    refine le_antisymm (hr.1 _ _) (he.ge.trans ?_)
    exact (blockHankel H (s + 1) (t + 1)).rank_submatrix_le
      (fun i : Fin s × Fin p => (i.1.castSucc, i.2))
      (fun j : Fin t × Fin m => (j.1.castSucc, j.2))
  obtain ⟨U, V, hf⟩ := rank_factorization _ hrank
  rw [hf] at hrank
  obtain ⟨L, hL⟩ := left_inverse_of_rank (hrank.ge.trans (rank_mul_le_left U V))
  obtain ⟨R, hR⟩ := right_inverse_of_rank (hrank.ge.trans (rank_mul_le_right U V))
  exact ⟨s, t, U, V, L, R, hf, hL, hR, hoKalman_of_factorization hr.1 hf hL hR⟩

/-- Every finite realization bounds all section ranks. A section of maximum rank
therefore exists, and reconstruction would reduce the order of a nonminimal model. -/
theorem IsMinimalRealization.hasHankelRank (h : IsMinimalRealization H A B C) :
    HasHankelRank H n := by
  classical
  let P (d : ℕ) := ∃ s t, (blockHankel H s t).rank = d
  let d := Nat.findGreatest P n
  have hd : HasHankelRank H d := by
    refine ⟨fun s t => Nat.le_findGreatest (P := P) (h.1.rank_le s t) ⟨s, t, rfl⟩, ?_⟩
    exact Nat.findGreatest_spec (P := P) (h.1.rank_le 0 0) ⟨0, 0, rfl⟩
  obtain ⟨s, t, U, V, L, R, _, _, _, hmin⟩ := hoKalman_realization hd
  have he : n = d := le_antisymm (h.2 _ _ _ hmin.1) (Nat.findGreatest_le _)
  exact he.symm ▸ hd

/-- Reduction modulo the characteristic polynomial shows that no later block can
distinguish states indistinguishable in the first `n` steps. -/
private theorem observable_of_full_rank (h : n ≤ (observabilityMatrix A C s).rank) :
    IsObservable A C := by
  obtain ⟨L, hL⟩ := left_inverse_of_rank h
  change Function.Injective (observabilityMatrix A C n).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  have hz (i : ℕ) (hi : i < n) : (C * A ^ i) *ᵥ x = 0 :=
    funext fun j => congrFun hx (⟨i, hi⟩, j)
  have hp : A.charpoly ≠ 1 := by
    intro he
    have hn : n = 0 := by simpa using congrArg natDegree he
    exact hne (funext fun i => by have := i.isLt; omega)
  have hall (i : ℕ) : (C * A ^ i) *ᵥ x = 0 := by
    have hd : (X ^ i %ₘ A.charpoly).natDegree < n := by
      simpa using natDegree_modByMonic_lt (X ^ i) A.charpoly_monic hp
    rw [Matrix.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range, ← mulVec_mulVec,
      sum_mulVec, mulVec_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hd
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec, hz j hjn, smul_zero]
  have hs : observabilityMatrix A C s *ᵥ x = 0 :=
    funext fun i => congrFun (hall i.1.val) i.2
  apply hne
  simpa only [mulVec_mulVec, hL, one_mulVec, mulVec_zero] using congrArg L.mulVec hs

private theorem controllable_of_full_rank (h : n ≤ (controllabilityMatrix A B t).rank) :
    IsControllable A B := by
  have ht (k : ℕ) : observabilityMatrix Aᵀ Bᵀ k = (controllabilityMatrix A B k)ᵀ := by
    ext i j
    change (Bᵀ * Aᵀ ^ i.1.val) i.2 j = (A ^ i.1.val * B) j i.2
    rw [← transpose_pow, ← transpose_mul, transpose_apply]
  have ho : IsObservable Aᵀ Bᵀ :=
    observable_of_full_rank (s := t) (by rw [ht, rank_transpose]; exact h)
  unfold IsObservable at ho
  rw [ht] at ho
  exact LinearIndependent.mulVec_surjective (by
    rw [← col_transpose]
    exact mulVec_injective_iff.mp ho)

private theorem observable_left_inverse (ho : IsObservable A C) :
    ∃ L : Matrix (Fin n) (Fin n × Fin p) ℝ, L * observabilityMatrix A C n = 1 :=
  vecMul_surjective_iff_exists_left_inverse.mp (mulVec_injective_iff.mp ho).vecMul_surjective

/-- A realization is minimal exactly when it is both controllable and observable.
The two Kalman matrices use the state dimension as their horizon. -/
theorem isMinimalRealization_iff (h : IsRealization H A B C) :
    IsMinimalRealization H A B C ↔ IsControllable A B ∧ IsObservable A C := by
  constructor
  · intro hmin
    obtain ⟨s, t, he⟩ := hmin.hasHankelRank.2
    rw [h.blockHankel_eq] at he
    exact ⟨controllable_of_full_rank (he.ge.trans (rank_mul_le_right _ _)),
      observable_of_full_rank (he.ge.trans (rank_mul_le_left _ _))⟩
  · rintro ⟨hc, ho⟩
    obtain ⟨L, hL⟩ := observable_left_inverse ho
    obtain ⟨R, hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp hc
    have hinv : L * blockHankel H n n * R = 1 := by
      rw [h.blockHankel_eq, ← Matrix.mul_assoc, hL, Matrix.one_mul, hR]
    exact ⟨h, fun _ _ _ h' => (rank_lower_of_inverse hinv).trans (h'.rank_le n n)⟩

/-- In particular, the rank-order model from Ho–Kalman is controllable and
observable and matches every parameter, starting with `H 0 = C B`. -/
theorem HasHankelRank.exists_minimal_realization (hr : HasHankelRank H r) :
    ∃ (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin r) ℝ), (∀ k : ℕ, C * A ^ k * B = H k) ∧
      IsMinimalRealization H A B C ∧ IsControllable A B ∧ IsObservable A C := by
  obtain ⟨s, t, U, V, L, R, _, _, _, h⟩ := hoKalman_realization hr
  exact ⟨_, _, _, h.1, h, (isMinimalRealization_iff h.1).mp h⟩

section Similarity

variable {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ}
  {B₁ B₂ : Matrix (Fin n) (Fin m) ℝ} {C₁ C₂ : Matrix (Fin p) (Fin n) ℝ}

/-- The similarity between two minimal realizations is unique. The equations are
written in intertwining form to avoid taking the inverse of an arbitrary matrix. -/
theorem IsMinimalRealization.existsUnique_similarity
    (h₁ : IsMinimalRealization H A₁ B₁ C₁) (h₂ : IsMinimalRealization H A₂ B₂ C₂) :
    ∃! T : Matrix (Fin n) (Fin n) ℝ,
      IsUnit T.det ∧ T * A₁ = A₂ * T ∧ T * B₁ = B₂ ∧ C₂ * T = C₁ := by
  let O₁ := observabilityMatrix A₁ C₁ n
  let O₂ := observabilityMatrix A₂ C₂ n
  let V₁ := controllabilityMatrix A₁ B₁ n
  let V₂ := controllabilityMatrix A₂ B₂ n
  obtain ⟨hc₁, _⟩ := (isMinimalRealization_iff h₁.1).mp h₁
  obtain ⟨hc₂, ho₂⟩ := (isMinimalRealization_iff h₂.1).mp h₂
  obtain ⟨L, hL⟩ := observable_left_inverse ho₂
  obtain ⟨R₁, hR₁⟩ := mulVec_surjective_iff_exists_right_inverse.mp hc₁
  obtain ⟨R₂, hR₂⟩ := mulVec_surjective_iff_exists_right_inverse.mp hc₂
  change L * O₂ = 1 at hL
  change V₁ * R₁ = 1 at hR₁
  change V₂ * R₂ = 1 at hR₂
  have h0 : O₁ * V₁ = O₂ * V₂ :=
    (h₁.1.blockHankel_eq n n).symm.trans (h₂.1.blockHankel_eq n n)
  have h1 : O₁ * A₁ * V₁ = O₂ * A₂ * V₂ :=
    (shifted_factorization h₁.1 n n).symm.trans (shifted_factorization h₂.1 n n)
  let T := L * O₁
  have hV : T * V₁ = V₂ := by
    unfold T
    rw [Matrix.mul_assoc, h0, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hO : O₂ * T = O₁ := by
    calc
      _ = O₂ * (T * V₁) * R₁ := by simp only [Matrix.mul_assoc, hR₁, Matrix.mul_one]
      _ = O₁ := by rw [hV, ← h0, Matrix.mul_assoc, hR₁, Matrix.mul_one]
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (isUnit_iff_isUnit_det T).mp
    apply IsUnit.of_mul_eq_one (V₁ * R₂)
    rw [← Matrix.mul_assoc, hV, hR₂]
  · calc
      T * A₁ = L * (O₁ * A₁ * V₁) * R₁ := by
        simp only [T, Matrix.mul_assoc, hR₁, Matrix.mul_one]
      _ = A₂ * T := by
        rw [h1, ← hV, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hL, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hR₁, Matrix.mul_one]
  · ext i j
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have he : (T * (A₁ ^ (0 : ℕ) * B₁) : Matrix (Fin n) (Fin m) ℝ) i j =
        (A₂ ^ (0 : ℕ) * B₂ : Matrix (Fin n) (Fin m) ℝ) i j :=
      congrArg (fun M => M i (z, j)) hV
    simpa using he
  · ext i j
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    have he : (C₂ * A₂ ^ (0 : ℕ) * T : Matrix (Fin p) (Fin n) ℝ) i j =
        (C₁ * A₁ ^ (0 : ℕ) : Matrix (Fin p) (Fin n) ℝ) i j :=
      congrArg (fun M => M (z, i) j) hO
    simpa using he
  · rintro S ⟨_, hA, hB, _⟩
    have hpow (k : ℕ) : S * (A₁ ^ k * B₁) = A₂ ^ k * B₂ := by
      induction k with
      | zero => simpa using hB
      | succ k ih =>
        rw [pow_succ', pow_succ', Matrix.mul_assoc A₁, ← Matrix.mul_assoc S,
          hA, Matrix.mul_assoc A₂ S, ih, Matrix.mul_assoc]
    have hS : S * V₁ = V₂ := by
      ext i j
      exact congrArg (fun M => M i j.2) (hpow j.1.val)
    calc
      S = S * V₁ * R₁ := by rw [Matrix.mul_assoc, hR₁, Matrix.mul_one]
      _ = T := by rw [hS, ← hV, Matrix.mul_assoc, hR₁, Matrix.mul_one]

/-- Minimal models with independently specified dimensions have the same order.
After identifying the two finite index types, the unique intertwiner has unit
determinant. The matrix equations themselves need no reindexing. -/
theorem IsMinimalRealization.unique_similarity {d : ℕ} {A' : Matrix (Fin d) (Fin d) ℝ}
    {B' : Matrix (Fin d) (Fin m) ℝ} {C' : Matrix (Fin p) (Fin d) ℝ}
    (h : IsMinimalRealization H A B C) (h' : IsMinimalRealization H A' B' C') :
    ∃ e : n = d, ∃! T : Matrix (Fin d) (Fin n) ℝ,
      IsUnit (T.submatrix (Fin.cast e) id).det ∧
      T * A = A' * T ∧ T * B = B' ∧ C' * T = C := by
  have e := le_antisymm (h.2 _ _ _ h'.1) (h'.2 _ _ _ h.1)
  subst d
  exact ⟨rfl, h.existsUnique_similarity h'⟩

end Similarity

end

end ControlPaperLib.Foundations
