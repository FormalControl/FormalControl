import ControlPaperLib.DigitalImplementation.ExactZOHDiscretization
import ControlPaperLib.Foundations.MinimalRealization
import ControlPaperLib.Foundations.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Spectral mapping and single-input controllability under zero-order hold

The generalized eigenspaces of the generator give spectral mapping with
multiplicities. When sampling separates distinct eigenvalues, a length-two
Jordan chain in a sampled eigenspace would contribute a nonzero linear
term to the flow. This proves that every sampled left eigenvector is a
generator eigenvector, without a diagonalizability assumption.

Reference: R. E. Kalman, Y. C. Ho and K. S. Narendra, Controllability of
linear dynamical systems, Contributions to Differential Equations 1 (1963).
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open ControlPaperLib.Foundations Matrix Polynomial
open scoped Matrix.Norms.Operator ComplexConjugate

noncomputable section

variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {w v : Fin n → ℂ} {z μ : ℂ} {T : ℝ}

local notation "ι" => (algebraMap ℝ ℂ)

private theorem root_iff_left :
    (A.charpoly.map ι).IsRoot z ↔ ∃ w : Fin n → ℂ, w ≠ 0 ∧ w ᵥ* A.map ι = z • w := by
  rw [← Matrix.charpoly_map, ← charpoly_transpose, ← charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
    exact ⟨w, hw.2, by simpa only [toLin'_apply, mulVec_transpose] using hw.apply_eq_smul⟩
  · rintro ⟨w, hw, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := w)
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply, mulVec_transpose, he]), hw⟩

private theorem invariant_left_eigenvector (S : Submodule ℂ (Fin n → ℂ))
    (hne : S ≠ ⊥) (hS : ∀ x ∈ S, x ᵥ* A.map ι ∈ S) :
    ∃ (z : ℂ) (x : Fin n → ℂ), x ∈ S ∧ x ≠ 0 ∧ x ᵥ* A.map ι = z • x := by
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue ((A.map ι).vecMulLinear.restrict hS)
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  exact ⟨z, x, x.property, fun h => hx.2 (Submodule.coe_eq_zero.mp h),
    congrArg Subtype.val hx.apply_eq_smul⟩

private def rowAction (w : Fin n → ℂ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] (Fin m → ℂ) :=
  ((Matrix.vecMulBilin ℝ ℝ w).comp Complex.ofRealCLM.toLinearMap.mapMatrix).toContinuousLinearMap

/-- The integrating factor for a left Jordan chain leaves a constant derivative. -/
private theorem chain_flow (he : w ᵥ* A.map ι = z • w + v)
    (hv : ∀ s : ℝ, v ᵥ* (zohMatrixA A s).map ι = Complex.exp (s * z) • v) (T : ℝ) :
    w ᵥ* (zohMatrixA A T).map ι = Complex.exp (T * z) • (w + T • v) := by
  let f (s : ℝ) := w ᵥ* (zohMatrixA A s).map ι
  let g (s : ℝ) := Complex.exp (-(s * z)) • f s - s • v
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hf : HasDerivAt f (z • f s + Complex.exp (s * z) • v) s := by
      have h : HasDerivAt f (w ᵥ* (A * zohMatrixA A s).map ι) s :=
        (rowAction w).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_zohMatrixA_left A s)
      rw [Matrix.map_mul, ← vecMul_vecMul, he, add_vecMul, smul_vecMul, hv] at h
      exact h
    have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))
    have h := (((hr.mul_const z).neg.cexp.smul hf).sub ((hasDerivAt_id s).smul_const v))
    have hc : Complex.exp (-(s * z)) * Complex.exp (s * z) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simpa only [Pi.neg_apply, one_mul, smul_add, smul_smul, hc, one_smul, mul_neg, neg_smul,
      add_right_comm _ v, add_neg_cancel, zero_add, sub_self] using! h
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) T 0
  simp only [g, f, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul,
    zohMatrixA_zero, Matrix.map_one _ (map_zero ι) (map_one ι), vecMul_one,
    zero_smul, sub_zero] at h
  rw [← sub_eq_iff_eq_add.mp h, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_smul]

private theorem eigen_flow (he : w ᵥ* A.map ι = z • w) (T : ℝ) :
    w ᵥ* (zohMatrixA A T).map ι = Complex.exp (T * z) • w := by
  simpa using chain_flow (v := 0) (he.trans (add_zero _).symm) (by simp) T

private theorem eigen_input (he : w ᵥ* A.map ι = z • w) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    w ᵥ* (zohMatrixB A B T).map ι =
      (∫ s in (0 : ℝ)..T, Complex.exp (s * z)) • (w ᵥ* B.map ι) := by
  have hc : Continuous (zohMatrixA A) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_zohMatrixA_left A s).continuousAt
  calc
    _ = ∫ s in (0 : ℝ)..T, w ᵥ* (zohMatrixA A s * B).map ι :=
      ((rowAction w).intervalIntegral_comp_comm
        ((hc.matrix_mul continuous_const).intervalIntegrable 0 T)).symm
    _ = _ := by
      simp_rw [Matrix.map_mul, ← vecMul_vecMul, eigen_flow he, smul_vecMul]
      rw [intervalIntegral.integral_smul_const]

private theorem flow_commute (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    Commute A (zohMatrixA A T) := ((Commute.refl A).smul_right T).exp_right

private def sampledSpace (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (μ : ℂ) :=
  Module.End.eigenspace ((zohMatrixA A T).map ι).vecMulLinear μ

private theorem mem_sampledSpace :
    w ∈ sampledSpace A T μ ↔ w ᵥ* (zohMatrixA A T).map ι = μ • w :=
  Module.End.mem_eigenspace_iff

private theorem sampledSpace_invariant (w : Fin n → ℂ) (hw : w ∈ sampledSpace A T μ) :
    w ᵥ* A.map ι ∈ sampledSpace A T μ := by
  rw [mem_sampledSpace, vecMul_vecMul, ← Matrix.map_mul, (flow_commute A T).eq, Matrix.map_mul,
    ← vecMul_vecMul, mem_sampledSpace.mp hw, smul_vecMul]

private theorem sampled_value (hw : w ≠ 0) (he : w ᵥ* A.map ι = z • w)
    (hs : w ∈ sampledSpace A T μ) : Complex.exp (T * z) = μ :=
  smul_left_injective ℂ hw ((eigen_flow he T).symm.trans (mem_sampledSpace.mp hs))

/-- Commuting shifted operators propagate a kernel inclusion to all powers. -/
private theorem maxGenEigenspace_le_of_commute (F G : Module.End ℂ (Fin n → ℂ))
    (hc : Commute F G)
    (he : ∀ x, F x = z • x → G x = μ • x) :
    F.maxGenEigenspace z ≤ G.maxGenEigenspace μ := by
  let P := F - z • (1 : Module.End ℂ (Fin n → ℂ))
  let Q := G - μ • (1 : Module.End ℂ (Fin n → ℂ))
  have hpq : Commute P Q :=
    (hc.sub_left ((Commute.one_left _).smul_left z)).sub_right
      ((Commute.one_right _).smul_right μ)
  have h (k : ℕ) (x : Fin n → ℂ) (hx : (P ^ k) x = 0) : (Q ^ k) x = 0 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      apply ih
      rw [← mul_apply_eq_comp, (hpq.pow_left k).eq, mul_apply_eq_comp]
      rw [pow_succ', mul_apply_eq_comp] at hx
      exact sub_eq_zero.mpr (he _ (sub_eq_zero.mp hx))
  intro x hx
  obtain ⟨k, hk⟩ := (F.mem_maxGenEigenspace z x).mp hx
  exact (G.mem_maxGenEigenspace μ x).mpr ⟨k, h k x hk⟩

private theorem finrank_sup_maxGenEigenspace (F : Module.End ℂ (Fin n → ℂ)) (s : Finset ℂ) :
    (∑ z ∈ s, F.charpoly.roots.count z) =
      Module.finrank ℂ ↥(s.sup F.maxGenEigenspace) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
  | @insert z s hz ih =>
    have hd : Disjoint (F.maxGenEigenspace z) (s.sup F.maxGenEigenspace) := by
      rw [Finset.sup_eq_iSup]
      exact F.independent_maxGenEigenspace.disjoint_biSup (y := ↑s) hz
    rw [Finset.sum_insert hz, ih, Finset.sup_insert, Polynomial.count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq, ← Submodule.finrank_sup_add_finrank_inf_eq,
      hd.eq_bot, finrank_bot, add_zero]

/-- Bound the multiplicity of each image from below by summing the dimensions
of the independent generalized eigenspaces over its fiber. Both multisets
have cardinality equal to the state dimension, so every bound is exact. -/
private theorem charpoly_roots_map_of_commute (F G : Module.End ℂ (Fin n → ℂ)) (f : ℂ → ℂ)
    (hc : Commute F G) (he : ∀ z x, F x = z • x → G x = f z • x) :
    G.charpoly.roots = F.charpoly.roots.map f := by
  classical
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro μ
    let s := F.charpoly.roots.filter fun z => μ = f z
    rw [Multiset.count_map, ← Multiset.toFinset_sum_count_eq s, Polynomial.count_roots,
      ← LinearMap.finrank_maxGenEigenspace_eq]
    calc
      _ = ∑ z ∈ s.toFinset, F.charpoly.roots.count z := by
        refine Finset.sum_congr rfl fun z hz => ?_
        exact Multiset.count_filter_of_pos
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
      _ ≤ _ := by
        rw [finrank_sup_maxGenEigenspace]
        apply Submodule.finrank_mono
        refine Finset.sup_le fun z hz => ?_
        have hμ : μ = f z := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
        rw [hμ]
        exact maxGenEigenspace_le_of_commute F G hc (he z)
  · rw [Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      LinearMap.charpoly_natDegree]

/-- Spectral mapping with algebraic multiplicity. Roots mapping to the same
sampled value contribute the sum of their multiplicities. -/
theorem zoh_charpoly_roots (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    ((zohMatrixA A T).charpoly.map ι).roots =
      (A.charpoly.map ι).roots.map (fun z => Complex.exp (T * z)) := by
  have cp (M : Matrix (Fin n) (Fin n) ℝ) :
      M.charpoly.map ι = (M.map ι).vecMulLinear.charpoly := by
    rw [← Matrix.charpoly_map, ← charpoly_transpose, ← charpoly_toLin',
      toLin'_apply', mulVecLin_transpose]
  rw [cp, cp]
  apply charpoly_roots_map_of_commute
  · apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, vecMulLinear_apply, vecMul_vecMul, ← Matrix.map_mul,
      (flow_commute A T).eq]
  · exact fun _ _ he => eigen_flow he T

/-- Spectral mapping for the exact state transition, for every real duration. -/
theorem zoh_spectral_mapping (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (μ : ℂ) :
    ((zohMatrixA A T).charpoly.map ι).IsRoot μ ↔
      ∃ z : ℂ, (A.charpoly.map ι).IsRoot z ∧ Complex.exp (T * z) = μ := by
  rw [← Polynomial.mem_roots (((zohMatrixA A T).charpoly_monic.map ι).ne_zero),
    zoh_charpoly_roots, Multiset.mem_map]
  simp only [Polynomial.mem_roots (A.charpoly_monic.map ι).ne_zero]

/-- Schur stability of the sampled matrix is equivalent to Hurwitz stability
of the generator at every positive sampling period. -/
theorem zoh_schur_iff_hurwitz (A : Matrix (Fin n) (Fin n) ℝ) (hT : 0 < T) :
    (∀ μ : ℂ, ((zohMatrixA A T).charpoly.map ι).IsRoot μ → ‖μ‖ < 1) ↔
      IsHurwitzPoly A.charpoly := by
  have h (z : ℂ) : ‖Complex.exp (T * z)‖ < 1 ↔ z.re < 0 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hT (b := z.re) (c := 0))
  constructor
  · exact fun hs => ⟨A.charpoly_monic.ne_zero, fun z hz =>
      (h z).mp (hs _ ((zoh_spectral_mapping A T _).mpr ⟨z, hz, rfl⟩))⟩
  · intro hh μ hμ
    obtain ⟨z, hz, rfl⟩ := (zoh_spectral_mapping A T μ).mp hμ
    exact (h z).mpr (hh.2 z hz)

/-- No two complex characteristic roots differ by a nonzero integer
multiple of the angular sampling frequency along the imaginary axis. -/
def NonpathologicalSampling (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) : Prop :=
  ¬ ∃ x y : ℂ, (A.charpoly.map ι).IsRoot x ∧ (A.charpoly.map ι).IsRoot y ∧
    x.re = y.re ∧ ∃ k : ℤ, k ≠ 0 ∧ x.im - y.im = 2 * Real.pi * k / T

private theorem exp_eq_iff (hT : 0 < T) (x y : ℂ) :
    Complex.exp (T * x) = Complex.exp (T * y) ↔
      ∃ k : ℤ, x.re = y.re ∧ x.im - y.im = 2 * Real.pi * k / T := by
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff, ← mul_sub]
  apply exists_congr
  intro k
  rw [Complex.ext_iff, eq_div_iff hT.ne']
  simp [Complex.mul_re, Complex.mul_im, hT.ne', sub_eq_zero, mul_comm, mul_left_comm]

private theorem nonpathological_iff (hT : 0 < T) :
    NonpathologicalSampling A T ↔
      Set.InjOn (fun x : ℂ => Complex.exp (T * x)) {x | (A.charpoly.map ι).IsRoot x} := by
  constructor
  · intro h x hx y hy he
    obtain ⟨k, hr, hi⟩ := (exp_eq_iff hT x y).mp he
    by_cases hk : k = 0
    · exact Complex.ext hr (sub_eq_zero.mp (by simpa [hk] using hi))
    · exact (h ⟨x, y, hx, hy, hr, k, hk, hi⟩).elim
  · rintro h ⟨x, y, hx, hy, hr, k, hk, hi⟩
    have hxy := h hx hy ((exp_eq_iff hT x y).mpr ⟨k, hr, hi⟩)
    rw [hxy, sub_self] at hi
    exact (div_ne_zero (mul_ne_zero (mul_pos two_pos Real.pi_pos).ne'
      (Int.cast_ne_zero.mpr hk)) hT.ne') hi.symm

/-- A nonzero pole mapping to one would coincide after sampling with its
complex conjugate, which is also a pole of a real generator. -/
private theorem hold_factor_ne_zero (hT : 0 < T) (ha : NonpathologicalSampling A T)
    (hz : (A.charpoly.map ι).IsRoot z) :
    (∫ s in (0 : ℝ)..T, Complex.exp (s * z)) ≠ 0 := by
  by_cases hzero : z = 0
  · simp [hzero, hT.ne']
  have he : Complex.exp (T * z) ≠ 1 := by
    intro h
    have hconj : (A.charpoly.map ι).IsRoot (conj z) := by
      have hc := hz.map (starRingEnd ℂ)
      rwa [Polynomial.map_map, show (starRingEnd ℂ).comp ι = ι from
        RingHom.ext fun r => Complex.conj_ofReal r] at hc
    have hi : conj z = z := (nonpathological_iff hT).mp ha hconj hz (by
      change Complex.exp (T * conj z) = Complex.exp (T * z)
      rw [← Complex.conj_ofReal T, ← map_mul, Complex.exp_conj, Complex.conj_ofReal, h, map_one])
    have hr := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hr
    exact hzero (Complex.ext ((mul_eq_zero.mp hr).resolve_left hT.ne')
      (Complex.conj_eq_iff_im.mp hi))
  simp_rw [mul_comm _ z]
  rw [integral_exp_mul_complex hzero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_comm z]
  exact div_ne_zero (sub_ne_zero.mpr he) hzero

/-- The complex left annihilator of all reachable columns is nontrivial
if the real Kalman matrix fails to have full row rank. -/
private theorem annihilator_nontrivial (hc : ¬ IsControllable A B) :
    (⨅ i : ℕ, LinearMap.ker ((A ^ i * B).map ι).vecMulLinear) ≠ ⊥ := by
  have hker : LinearMap.ker (controllabilityMatrix A B n).vecMulLinear ≠ ⊥ := by
    intro h
    exact hc (LinearIndependent.mulVec_surjective
      (Matrix.vecMul_injective_iff.mp (LinearMap.ker_eq_bot.mp h)))
  obtain ⟨q, hq, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  change q ᵥ* controllabilityMatrix A B n = 0 at hq
  have hb (i : ℕ) (hi : i < n) : q ᵥ* (A ^ i * B) = 0 :=
    funext fun j => congrFun hq (⟨i, hi⟩, j)
  have hp : A.charpoly ≠ 1 := by
    intro he
    have hn : n = 0 := by simpa using congrArg natDegree he
    exact hne (funext fun i => by have := i.isLt; omega)
  refine (Submodule.ne_bot_iff _).mpr ⟨ι ∘ q, ?_,
    fun h => hne (funext fun j => (map_eq_zero ι).mp (congrFun h j))⟩
  rw [Submodule.mem_iInf]
  intro i
  have hd : (X ^ i %ₘ A.charpoly).natDegree < n := by
    simpa using natDegree_modByMonic_lt (X ^ i) A.charpoly_monic hp
  have hall : q ᵥ* (A ^ i * B) = 0 := by
    rw [Matrix.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range, ← vecMul_vecMul,
      vecMul_sum, sum_vecMul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hd
    rw [vecMul_smul, smul_vecMul, vecMul_vecMul, hb j hjn, smul_zero]
  rw [LinearMap.mem_ker, vecMulLinear_apply]
  exact funext fun j => by rw [← RingHom.map_vecMul, hall, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- The complex PBH criterion for the real finite-horizon definition. -/
private theorem controllable_iff_pbh :
    IsControllable A B ↔ ∀ (z : ℂ) (w : Fin n → ℂ), w ≠ 0 →
      w ᵥ* A.map ι = z • w → w ᵥ* B.map ι ≠ 0 := by
  constructor
  · intro hc z w hw he hb
    obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hc
    have hall (k : ℕ) : w ᵥ* (A ^ k * B).map ι = 0 := by
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, Matrix.map_mul, ← vecMul_vecMul, he, smul_vecMul,
          ih, smul_zero]
    have hq : w ᵥ* (controllabilityMatrix A B n).map ι = 0 :=
      funext fun j => congrFun (hall j.1) j.2
    apply hw
    calc
      w = w ᵥ* ((controllabilityMatrix A B n) * R).map ι := by
        rw [hR, Matrix.map_one _ (map_zero ι) (map_one ι), vecMul_one]
      _ = 0 := by rw [Matrix.map_mul, ← vecMul_vecMul, hq, zero_vecMul]
  · intro h
    by_contra hc
    let S := ⨅ i : ℕ, LinearMap.ker ((A ^ i * B).map ι).vecMulLinear
    have mem (x : Fin n → ℂ) : x ∈ S ↔ ∀ i : ℕ, x ᵥ* (A ^ i * B).map ι = 0 := by
      simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, vecMulLinear_apply]
    have hinv (x : Fin n → ℂ) (hx : x ∈ S) : x ᵥ* A.map ι ∈ S := by
      apply (mem _).mpr
      intro i
      rw [vecMul_vecMul, ← Matrix.map_mul, ← Matrix.mul_assoc, ← pow_succ']
      exact (mem x).mp hx (i + 1)
    obtain ⟨z, x, hx, hx0, he⟩ :=
      invariant_left_eigenvector (A := A) S (annihilator_nontrivial hc) hinv
    exact h z x hx0 he (by simpa using (mem x).mp hx 0)

/-- If the sampled eigenspace contained a vector outside the original
eigenspace, its image under the shifted generator would contain an eigenvector.
The resulting Jordan chain contradicts the exact flow formula. -/
private theorem lift_sampled_row (hT : 0 < T) (ha : NonpathologicalSampling A T)
    (hz : (A.charpoly.map ι).IsRoot z) (hw : w ∈ sampledSpace A T (Complex.exp (T * z))) :
    w ᵥ* A.map ι = z • w := by
  let S := sampledSpace A T (Complex.exp (T * z))
  let F : Module.End ℂ (Fin n → ℂ) := (A.map ι).vecMulLinear - z • LinearMap.id
  have hF (x : Fin n → ℂ) : F x = x ᵥ* A.map ι - z • x := rfl
  have hinv (v : Fin n → ℂ) (hv : v ∈ S.map F) : v ᵥ* A.map ι ∈ S.map F := by
    obtain ⟨x, hx, rfl⟩ := hv
    refine ⟨x ᵥ* A.map ι, sampledSpace_invariant x hx, ?_⟩
    rw [hF, hF, sub_vecMul, smul_vecMul]
  by_contra hne
  have hmap : S.map F ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨F w, ⟨w, hw, rfl⟩, sub_ne_zero.mpr hne⟩
  obtain ⟨u, v, hv, hv0, he⟩ := invariant_left_eigenvector (A := A) _ hmap hinv
  obtain ⟨x, hx, hxv⟩ := hv
  rw [hF] at hxv
  have hs : v ∈ S := hxv ▸ S.sub_mem (sampledSpace_invariant x hx) (S.smul_mem z hx)
  have hu : u = z := (nonpathological_iff hT).mp ha
    (root_iff_left.mpr ⟨v, hv0, he⟩) hz (sampled_value hv0 he hs)
  subst u
  have hflow := chain_flow (sub_eq_iff_eq_add'.mp hxv) (eigen_flow he) T
  rw [mem_sampledSpace.mp hx, smul_add] at hflow
  exact smul_ne_zero (Complex.exp_ne_zero _) (smul_ne_zero hT.ne' hv0)
    (add_left_cancel ((add_zero _).trans hflow).symm)

/-- Two distinct generator eigenvalues with a common sampled value yield
a nonzero row annihilating any single input column. -/
private theorem nonpathological_of_controllable (hT : 0 < T)
    {D : Matrix (Fin n) (Fin 1) ℝ} (hc : IsControllable (zohMatrixA A T) D) :
    NonpathologicalSampling A T := by
  apply (nonpathological_iff hT).mpr
  intro x hx y hy hxy
  obtain ⟨w, hw, hew⟩ := root_iff_left.mp hx
  obtain ⟨v, hv, hev⟩ := root_iff_left.mp hy
  let S := sampledSpace A T (Complex.exp (T * y))
  have hsw : w ∈ S := mem_sampledSpace.mpr ((eigen_flow hew T).trans
    (congrArg (fun c : ℂ => c • w) hxy))
  have hsv : v ∈ S := mem_sampledSpace.mpr (eigen_flow hev T)
  have hinj (u : Fin n → ℂ) (hu : u ∈ S) (h : (u ᵥ* D.map ι) 0 = 0) : u = 0 := by
    by_contra hne
    apply controllable_iff_pbh.mp hc _ u hne (mem_sampledSpace.mp hu)
    exact funext fun i => (congrArg (u ᵥ* D.map ι) (Subsingleton.elim i 0)).trans h
  let a := (v ᵥ* D.map ι) 0
  let b := (w ᵥ* D.map ι) 0
  have ha : a ≠ 0 := fun h => hv (hinj v hsv h)
  have heq : a • w = b • v := by
    apply sub_eq_zero.mp
    apply hinj _ (S.sub_mem (S.smul_mem a hsw) (S.smul_mem b hsv))
    rw [sub_vecMul, smul_vecMul, smul_vecMul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply]
    exact sub_eq_zero.mpr (mul_comm a b)
  apply smul_left_injective ℂ (smul_ne_zero ha hw)
  calc
    x • (a • w) = (a • w) ᵥ* A.map ι := by rw [smul_vecMul, hew, smul_comm]
    _ = y • (a • w) := by rw [heq, smul_vecMul, hev, smul_comm]

/-- Kalman–Ho–Narendra single-input sampling theorem. For a positive period,
the exact ZOH pair is controllable precisely when the continuous pair is
controllable and no distinct generator poles coincide after sampling. -/
theorem zoh_controllable_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (hT : 0 < T) :
    IsControllable (zohMatrixA A T) (zohMatrixB A B T) ↔
      IsControllable A B ∧ NonpathologicalSampling A T := by
  constructor
  · intro hc
    refine ⟨controllable_iff_pbh.mpr ?_, nonpathological_of_controllable hT hc⟩
    intro z w hw he hb
    apply controllable_iff_pbh.mp hc _ w hw (eigen_flow he T)
    rw [eigen_input he, hb, smul_zero]
  · rintro ⟨hc, ha⟩
    apply controllable_iff_pbh.mpr
    intro μ w hw hs
    obtain ⟨z, hz, rfl⟩ := (zoh_spectral_mapping A T μ).mp (root_iff_left.mpr ⟨w, hw, hs⟩)
    have he := lift_sampled_row hT ha hz (mem_sampledSpace.mpr hs)
    rw [eigen_input he]
    exact smul_ne_zero (hold_factor_ne_zero hT ha hz) (controllable_iff_pbh.mp hc z w hw he)

end

end ControlPaperLib.DigitalImplementation
