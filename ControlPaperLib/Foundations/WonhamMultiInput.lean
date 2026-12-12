import ControlPaperLib.Foundations.PoleAssignment
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Multi-input pole assignment

Controllability means that the columns of the Kalman matrix span the state space.
Heymann's construction extends an independent trajectory starting at any nonzero
input direction to a basis, then realizes its inputs by a single state feedback.
For necessity, the complex left annihilator of the reachable space supplies a
fixed pole for every feedback whenever controllability fails.
-/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Matrix Polynomial

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- The Kalman matrix is surjective exactly when its columns span the state space. -/
theorem controllabilityMatrix_surjective_iff_span :
    Function.Surjective (controllabilityMatrix A B n).mulVec ↔
      Submodule.span ℝ (Set.range (controllabilityMatrix A B n).col) = ⊤ := by
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top, Matrix.coe_mulVecLin]

/-- With one input, full column span is the determinant criterion, also in dimension zero. -/
theorem controllable_singleInput_iff (b : Fin n → ℝ) :
    Function.Surjective (controllabilityMatrix A (replicateCol (Fin 1) b) n).mulVec ↔
      IsUnit (singleInputCtrbMatrix A b).det := by
  have h : Set.range (controllabilityMatrix A (replicateCol (Fin 1) b) n).col =
      Set.range (singleInputCtrbMatrix A b).col := by
    exact (show Function.Surjective (Prod.fst : Fin n × Fin 1 → Fin n) from
      fun i => ⟨(i, 0), rfl⟩).range_comp (singleInputCtrbMatrix A b).col
  rw [controllabilityMatrix_surjective_iff_span, h, ← Matrix.range_mulVecLin,
    LinearMap.range_eq_top, Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]

/-- Every invariant subspace containing all input directions contains every Kalman column. -/
private theorem invariant_eq_top_of_controllable
    (hc : Function.Surjective (controllabilityMatrix A B n).mulVec)
    (S : Submodule ℝ (Fin n → ℝ)) (hB : ∀ u, B *ᵥ u ∈ S)
    (hA : ∀ x ∈ S, A *ᵥ x ∈ S) : S = ⊤ := by
  have hpow (i : ℕ) (j : Fin m) : A ^ i *ᵥ B.col j ∈ S := by
    induction i with
    | zero => simpa using hB (Pi.single j 1)
    | succ i ih => rw [pow_succ', ← mulVec_mulVec]; exact hA _ ih
  apply top_unique
  rw [← (controllabilityMatrix_surjective_iff_span A B).mp hc, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hpow i.val j

/-- If all possible next states belonged to the span, that span would contain the
input image and be invariant under the open-loop dynamics. -/
private theorem exists_next_state_outside_span
    (hc : Function.Surjective (controllabilityMatrix A B n).mulVec)
    {k : ℕ} (hk : k + 1 < n) (x : Fin (k + 1) → Fin n → ℝ)
    (hx : LinearIndependent ℝ x)
    (hstep : ∀ i : Fin k, ∃ u, A *ᵥ x i.castSucc + B *ᵥ u = x i.succ) :
    ∃ u, A *ᵥ x (Fin.last k) + B *ᵥ u ∉ Submodule.span ℝ (Set.range x) := by
  let S := Submodule.span ℝ (Set.range x)
  by_contra! h
  have hlast : A *ᵥ x (Fin.last k) ∈ S := by simpa using h 0
  have hB (u : Fin m → ℝ) : B *ᵥ u ∈ S := by
    simpa using S.sub_mem (h u) hlast
  have hA : S ≤ S.comap A.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change A *ᵥ x i ∈ S
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i =>
      obtain ⟨u, hu⟩ := hstep i
      have hi : x i.succ ∈ S := Submodule.subset_span ⟨_, rfl⟩
      rw [← hu] at hi
      simpa using S.sub_mem hi (hB u)
  have htop := invariant_eq_top_of_controllable A B hc S hB (fun _ h => hA h)
  have hdim := linearIndependent_iff_card_eq_finrank_span.mp hx
  change Fintype.card (Fin (k + 1)) = Module.finrank ℝ S at hdim
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hdim
  exact hk.ne hdim

/-- Successively append one state outside the span of all preceding states. -/
private theorem exists_independent_trajectory
    (hc : Function.Surjective (controllabilityMatrix A B n).mulVec)
    (b : Fin n → ℝ) (hb : b ≠ 0) (k : ℕ) (hk : k + 1 ≤ n) :
    ∃ x : Fin (k + 1) → Fin n → ℝ, LinearIndependent ℝ x ∧ x 0 = b ∧
      ∀ i : Fin k, ∃ u, A *ᵥ x i.castSucc + B *ᵥ u = x i.succ := by
  induction k with
  | zero =>
    exact ⟨fun _ => b, (linearIndependent_unique_iff (ι := Fin 1)).mpr hb,
      rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x, hx, hx0, hstep⟩ := ih (by omega)
    obtain ⟨u, hu⟩ := exists_next_state_outside_span A B hc hk x hx hstep
    refine ⟨_, hx.finSnoc hu, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hx0]
    · intro i
      induction i using Fin.lastCases with
      | last => exact ⟨u, by rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]⟩
      | cast i =>
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hstep i

/-- Heymann's lemma for a prescribed nonzero input direction. The feedback maps
each basis state to the input that produced the next state of the trajectory. -/
theorem heymann_lemma (hc : Function.Surjective (controllabilityMatrix A B n).mulVec)
    (v : Fin m → ℝ) (hv : B *ᵥ v ≠ 0) :
    ∃ K₀ : Matrix (Fin m) (Fin n) ℝ,
      IsUnit (singleInputCtrbMatrix (A + B * K₀) (B *ᵥ v)).det := by
  cases n with
  | zero => exact ⟨0, by rw [Matrix.det_isEmpty]; exact isUnit_one⟩
  | succ d =>
    obtain ⟨x, hx, hx0, hstep⟩ :=
      exists_independent_trajectory A B hc (B *ᵥ v) hv d le_rfl
    choose u hu using hstep
    let T : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j => x j i
    let u' : Fin (d + 1) → Fin m → ℝ := Fin.snoc u 0
    let U : Matrix (Fin m) (Fin (d + 1)) ℝ := Matrix.of fun i j => u' j i
    let K₀ := U * T⁻¹
    have hT : IsUnit T.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
        Matrix.mulVec_injective_iff]
      exact hx
    have hK (i : Fin d) : K₀ *ᵥ x i.castSucc = u i := by
      change K₀ *ᵥ T.col i.castSucc = _
      have hKT : K₀ * T = U := by
        unfold K₀
        rw [Matrix.mul_assoc, nonsing_inv_mul T hT, Matrix.mul_one]
      rw [← mulVec_single_one, mulVec_mulVec, hKT, mulVec_single_one]
      exact Fin.snoc_castSucc (α := fun _ => Fin m → ℝ) 0 u i
    have hctrb : singleInputCtrbMatrix (A + B * K₀) (B *ᵥ v) = T := by
      apply Matrix.ext_col
      intro i
      change (A + B * K₀) ^ i.val *ᵥ (B *ᵥ v) = x i
      induction i using Fin.induction with
      | zero => rw [Fin.val_zero, pow_zero, one_mulVec, hx0]
      | succ i ih =>
        rw [Fin.val_castSucc] at ih
        rw [Fin.val_succ, pow_succ', ← mulVec_mulVec, ih, add_mulVec, ← mulVec_mulVec, hK, hu]
    exact ⟨K₀, hctrb.symm ▸ hT⟩

/-- A nonzero input matrix supplies a direction for Heymann's cyclic reduction. -/
theorem exists_cyclic_feedback_of_controllable
    (hc : Function.Surjective (controllabilityMatrix A B n).mulVec) (hB : B ≠ 0) :
    ∃ (K₀ : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ), B *ᵥ v ≠ 0 ∧
      IsUnit (singleInputCtrbMatrix (A + B * K₀) (B *ᵥ v)).det := by
  have hex : ∃ v, B *ᵥ v ≠ 0 := by
    by_contra! h
    exact hB (Matrix.mulVec_injective (funext fun v => by rw [h, zero_mulVec]))
  obtain ⟨v, hv⟩ := hex
  obtain ⟨K₀, hK₀⟩ := heymann_lemma A B hc v hv
  exact ⟨K₀, v, hv, hK₀⟩

/-- A left eigenvector annihilating the input matrix and its eigenvalue survive
arbitrary multi-input state feedback over any field. -/
theorem multiInput_charpoly_feedback_invariance_on_uncontrollable
    {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {w : Fin n → K} {μ : K} (hw : w ≠ 0) (he : w ᵥ* A = μ • w) (hb : w ᵥ* B = 0)
    (F : Matrix (Fin m) (Fin n) K) :
    w ᵥ* (A + B * F) = μ • w ∧ (A + B * F).charpoly.IsRoot μ := by
  have h : w ᵥ* (A + B * F) = μ • w := by
    rw [vecMul_add, ← vecMul_vecMul, hb, zero_vecMul, add_zero, he]
  refine ⟨h, ?_⟩
  rw [← charpoly_transpose, ← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply, mulVec_transpose, h]), hw⟩

/-- A row annihilating the first `n` Kalman blocks annihilates all later blocks by
reduction of powers modulo the characteristic polynomial. -/
private theorem exists_annihilating_row
    (hc : ¬ Function.Surjective (controllabilityMatrix A B n).mulVec) :
    ∃ q : Fin n → ℝ, q ≠ 0 ∧ ∀ i : ℕ, q ᵥ* (A ^ i * B) = 0 := by
  have hker : LinearMap.ker (controllabilityMatrix A B n).vecMulLinear ≠ ⊥ := by
    intro h
    apply hc
    apply LinearIndependent.mulVec_surjective
    exact Matrix.vecMul_injective_iff.mp (LinearMap.ker_eq_bot.mp h)
  obtain ⟨q, hq, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  change q ᵥ* controllabilityMatrix A B n = 0 at hq
  have hblocks (i : ℕ) (hi : i < n) : q ᵥ* (A ^ i * B) = 0 := by
    exact funext fun j => congrFun hq (⟨i, hi⟩, j)
  have hpoly : A.charpoly ≠ 1 := by
    intro he
    have hn : n = 0 := by simpa using congrArg natDegree he
    exact hne (funext fun i => by have := i.isLt; omega)
  refine ⟨q, hne, fun i => ?_⟩
  have hd : (X ^ i %ₘ A.charpoly).natDegree < n := by
    simpa using natDegree_modByMonic_lt (X ^ i) A.charpoly_monic hpoly
  rw [Matrix.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range, ← vecMul_vecMul,
    vecMul_sum, sum_vecMul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjn := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hd
  rw [vecMul_smul, smul_vecMul, vecMul_vecMul, hblocks j hjn, smul_zero]

/-- The common left annihilator of the reachable columns is invariant under
right multiplication by the state matrix. Over the complex numbers its restriction
has an eigenvector whenever the annihilator is nonzero. -/
private theorem exists_left_eigenvector_in_annihilator
    (M : Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin n) (Fin m) ℂ)
    (q : Fin n → ℂ) (hq : q ≠ 0) (hz : ∀ i : ℕ, q ᵥ* (M ^ i * N) = 0) :
    ∃ (μ : ℂ) (w : Fin n → ℂ), w ≠ 0 ∧ w ᵥ* M = μ • w ∧ w ᵥ* N = 0 := by
  let S := ⨅ i : ℕ, LinearMap.ker (M ^ i * N).vecMulLinear
  have mem (x : Fin n → ℂ) : x ∈ S ↔ ∀ i : ℕ, x ᵥ* (M ^ i * N) = 0 := by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, vecMulLinear_apply]
  have hS : ∀ x ∈ S, M.vecMulLinear x ∈ S := by
    intro x hx
    apply (mem _).mpr
    intro i
    rw [vecMulLinear_apply, vecMul_vecMul, ← Matrix.mul_assoc, ← pow_succ']
    exact (mem x).mp hx (i + 1)
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff S).mpr ⟨q, (mem q).mpr hz, hq⟩)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (M.vecMulLinear.restrict hS)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, w, fun h => hw.2 (Submodule.coe_eq_zero.mp h), ?_, ?_⟩
  · exact congrArg Subtype.val hw.apply_eq_smul
  · simpa using (mem w).mp w.property 0

/-- An uncontrollable real pair has a complex pole common to every closed loop. -/
private theorem exists_fixed_pole
    (hc : ¬ Function.Surjective (controllabilityMatrix A B n).mulVec) :
    ∃ μ : ℂ, ∀ K : Matrix (Fin m) (Fin n) ℝ,
      ((A + B * K).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ := by
  let f := algebraMap ℝ ℂ
  obtain ⟨q, hq, hz⟩ := exists_annihilating_row A B hc
  have hne : f ∘ q ≠ 0 := by
    intro he
    exact hq (funext fun i => (map_eq_zero f).mp (congrFun he i))
  have hzero (i : ℕ) : f ∘ q ᵥ* (A.map f ^ i * B.map f) = 0 := by
    rw [← Matrix.map_pow, ← Matrix.map_mul]
    funext j
    rw [← RingHom.map_vecMul, hz, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨μ, w, hw, he, hb⟩ :=
    exists_left_eigenvector_in_annihilator (A.map f) (B.map f) _ hne hzero
  refine ⟨μ, fun K => ?_⟩
  rw [← Matrix.charpoly_map, Matrix.map_add _ (map_add f), Matrix.map_mul]
  exact (multiInput_charpoly_feedback_invariance_on_uncontrollable
    (A.map f) (B.map f) hw he hb (K.map f)).2

/-- Wonham's pole assignment theorem for real state feedback. A controllable
pair realizes every monic polynomial of the state dimension. Conversely, a
fixed complex pole cannot be a root of both `X^n` and `(X + 1)^n`. -/
theorem wonham_pole_assignment_iff :
    Function.Surjective (controllabilityMatrix A B n).mulVec ↔
      ∀ p : ℝ[X], p.Monic ∧ p.natDegree = n → ∃ K : Matrix (Fin m) (Fin n) ℝ,
        (A + B * K).charpoly = p := by
  constructor
  · intro hc p hp
    cases n with
    | zero =>
      exact ⟨0, Matrix.charpoly_isEmpty.trans
        (isMonicOfDegree_zero_iff.mp ⟨hp.2, hp.1⟩).symm⟩
    | succ d =>
      have hB : B ≠ 0 := by
        intro h
        exact bot_ne_top (invariant_eq_top_of_controllable A B hc ⊥ (by simp [h]) (by simp))
      obtain ⟨K₀, v, _, hK₀⟩ := exists_cyclic_feedback_of_controllable A B hc hB
      obtain ⟨k, hk⟩ := ackermann_pole_assignment (A + B * K₀) (B *ᵥ v) hK₀ p hp
      refine ⟨K₀ - vecMulVec v k, ?_⟩
      rw [Matrix.mul_sub, mul_vecMulVec, ← add_sub_assoc, hk]
  · intro h
    by_contra hc
    obtain ⟨μ, hμ⟩ := exists_fixed_pole A B hc
    obtain ⟨K, hK⟩ := h (X ^ n) ⟨monic_X_pow n, by simp⟩
    have hm := (isMonicOfDegree_X_add_one (1 : ℝ)).pow n
    obtain ⟨F, hF⟩ := h _ ⟨hm.monic, by simp⟩
    have hx := hμ K
    have hy := hμ F
    rw [hK] at hx
    rw [hF] at hy
    have hzero : μ = 0 := eq_zero_of_pow_eq_zero (n := n) (by simpa [IsRoot] using hx)
    simp [IsRoot, hzero] at hy

end

end ControlPaperLib.Foundations
