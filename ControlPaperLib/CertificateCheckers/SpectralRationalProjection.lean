import ControlPaperLib.CertificateCheckers.RationalProjection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.Matrix.Vec

/-! Spectral perturbation and orthogonal projection for rational Gram certificates.
The full vector of entries gives the Frobenius metric even for nonsymmetric inputs. -/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open scoped Matrix
open MvPolynomial WithLp

variable {n m : ℕ}

section Spectral

variable {E Q₀ Q : Matrix (Fin m) (Fin m) ℝ} {δ : ℝ}

/-- The operator norm for Euclidean norms on both domain and codomain. -/
noncomputable def spectralNorm (E : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) E‖

theorem spectralNorm_le_iff {ε : ℝ} (hε : 0 ≤ ε) :
    spectralNorm E ≤ ε ↔ ∀ x : Fin m → ℝ, ‖toLp 2 (E *ᵥ x)‖ ≤ ε * ‖toLp 2 x‖ :=
  ⟨fun h x => (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) E).le_of_opNorm_le h (toLp 2 x),
    fun h => (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) E).opNorm_le_bound hε fun x => h x.ofLp⟩

/-- The Frobenius norm is the Euclidean norm of the stacked columns. -/
noncomputable def gramFrobeniusNorm (E : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖toLp 2 E.vec‖

theorem gramFrobeniusNorm_sq (E : Matrix (Fin m) (Fin m) ℝ) :
    gramFrobeniusNorm E ^ 2 = ∑ i, ∑ j, E i j ^ 2 := by
  simp only [gramFrobeniusNorm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, Fintype.sum_prod_type, Matrix.vec]
  exact Finset.sum_comm

theorem spectralNorm_le_frobenius (E : Matrix (Fin m) (Fin m) ℝ) :
    spectralNorm E ≤ gramFrobeniusNorm E := by
  have hF : 0 ≤ gramFrobeniusNorm E := norm_nonneg _
  refine (spectralNorm_le_iff hF).mpr fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hF (norm_nonneg _))).mp
  rw [mul_pow, gramFrobeniusNorm_sq, Finset.sum_mul]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) x

/-- On symmetric perturbations the spectral budget subsumes the row-sum budget. -/
theorem spectralNorm_le_maxRowSum (hE : E.IsSymm) :
    spectralNorm E ≤ ⨆ i, ∑ j, |E i j| := by
  have hs : E.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hE.eq]
  rw [spectralNorm, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hs)]
  apply ciSup_le
  intro x
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, real_inner_comm, Matrix.inner_toEuclideanCLM, abs_div, abs_sq]
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), div_zero]
    exact Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).mpr
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
    quadForm_abs_le_maxRowSum hE x.ofLp

theorem quadForm_abs_le_spectralNorm (E : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ spectralNorm E * ∑ i, (x i)^2 := by
  let v := toLp 2 x
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) E
  have h := (abs_real_inner_le_norm v (T v)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _))
  unfold T at h
  rw [Matrix.inner_toEuclideanCLM, mul_left_comm, ← sq] at h
  simpa only [spectralNorm, EuclideanSpace.norm_sq_eq, v, Real.norm_eq_abs,
    sq_abs] using h

/-- Weyl's lower bound in Rayleigh form, including the remaining positive margin.
The estimate itself only needs symmetry of the final matrix. -/
theorem posDef_of_spectral_perturbation (_h₀ : Q₀.IsSymm) (hQ : Q.IsSymm)
    (_hδ : 0 < δ) (hmin : ∀ x, δ * ∑ i, (x i)^2 ≤ x ⬝ᵥ (Q₀ *ᵥ x))
    (herr : spectralNorm (Q - Q₀) < δ) :
    Q.PosDef ∧ ∀ x, (δ - spectralNorm (Q - Q₀)) * ∑ i, (x i)^2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  have lower (x : Fin m → ℝ) :
      (δ - spectralNorm (Q - Q₀)) * ∑ i, (x i)^2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    have he := (abs_le.mp (quadForm_abs_le_spectralNorm (Q - Q₀) x)).1
    rw [Matrix.sub_mulVec, dotProduct_sub] at he
    rw [sub_mul]
    linarith only [he, hmin x]
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩, lower⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [star_trivial]
  exact (mul_pos (sub_pos.mpr herr) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)).trans_le (lower x)

end Spectral

section GramEquations

variable (p : MvPolynomial (Fin n) ℚ) (basis : Fin m → MvPolynomial (Fin n) ℚ)

/-- Include target-only monomials so that inconsistent targets remain inconsistent. -/
noncomputable def gramSupport : Finset (Fin n →₀ ℕ) :=
  p.support ∪ Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun j => (basis i * basis j).support

/-- Symmetry rows followed by coefficient rows. Redundancy is harmless. -/
abbrev GramRow := (Fin m × Fin m) ⊕ ↥(gramSupport p basis)

/-- The column indexed by `(j,i)` multiplies entry `G i j` in column-major order. -/
noncomputable def gramConstraintMatrix : Matrix (GramRow p basis) (Fin m × Fin m) ℚ :=
  Matrix.of fun row ij => match row with
    | .inl kl => (if kl = ij then 1 else 0) - (if kl.swap = ij then 1 else 0)
    | .inr a => (basis ij.2 * basis ij.1).coeff a.val

noncomputable def gramConstraintRhs : GramRow p basis → ℚ
  | .inl _ => 0
  | .inr a => p.coeff a.val

variable {K : Type*} [CommRing K] (f : ℚ →+* K) (G : Matrix (Fin m) (Fin m) K)

private theorem gramCoeff_map (a : Fin n →₀ ℕ) :
    (gramPoly (fun i => MvPolynomial.map f (basis i)) G).coeff a =
      ∑ ij : Fin m × Fin m, f ((basis ij.2 * basis ij.1).coeff a) * G.vec ij := by
  simp only [gramPoly, coeff_sum, mul_assoc, coeff_C_mul, ← map_mul, coeff_map,
    Fintype.sum_prod_type, Matrix.vec]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The same finite rational equations describe the Gram space after scalar extension. -/
theorem mem_map_gramAffineSubspace_iff_mulVec :
    G ∈ gramAffineSubspace (MvPolynomial.map f p) (fun i => MvPolynomial.map f (basis i)) ↔
      (gramConstraintMatrix p basis).map f *ᵥ G.vec = f ∘ gramConstraintRhs p basis := by
  have symm (i j : Fin m) :
      ((gramConstraintMatrix p basis).map f *ᵥ G.vec) (.inl (i, j)) = G j i - G i j := by
    simp [Matrix.mulVec, dotProduct, gramConstraintMatrix, apply_ite f, sub_mul, ite_mul,
      Finset.sum_sub_distrib]
  have coef (a : ↥(gramSupport p basis)) :
      ((gramConstraintMatrix p basis).map f *ᵥ G.vec) (.inr a) =
        (gramPoly (fun i => MvPolynomial.map f (basis i)) G).coeff a.val :=
    (gramCoeff_map basis f G a.val).symm
  constructor
  · rintro ⟨hs, he⟩
    funext row
    rcases row with ⟨i, j⟩ | a
    · rw [symm, hs.apply, sub_self]
      exact (map_zero f).symm
    · rw [coef, ← he, coeff_map]
      rfl
  · intro h
    refine ⟨Matrix.IsSymm.ext fun i j => ?_, MvPolynomial.ext _ _ fun a => ?_⟩
    · apply sub_eq_zero.mp
      rw [← symm, h]
      exact map_zero f
    rw [coeff_map]
    by_cases ha : a ∈ gramSupport p basis
    · exact ((coef ⟨a, ha⟩).symm.trans (congrFun h (.inr ⟨a, ha⟩))).symm
    simp only [gramSupport, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, not_or, not_exists, notMem_support_iff] at ha
    rw [gramCoeff_map, ha.1, map_zero]
    exact (Finset.sum_eq_zero fun ij _ => by rw [ha.2, map_zero, zero_mul]).symm

theorem mem_gramAffineSubspace_iff_mulVec (R : Matrix (Fin m) (Fin m) ℚ) :
    R ∈ gramAffineSubspace p basis ↔
      gramConstraintMatrix p basis *ᵥ R.vec = gramConstraintRhs p basis := by
  simpa only [MvPolynomial.map_id] using!
    mem_map_gramAffineSubspace_iff_mulVec p basis (RingHom.id ℚ) R

end GramEquations

section EuclideanProjection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A pseudoinverse only needs to invert the constraint map on the row space. -/
def IsRowSpaceInverse (A : Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) : Prop :=
  ∀ y : κ → ℝ, B (toLp 2 (A *ᵥ (Aᵀ *ᵥ y))) = toLp 2 (Aᵀ *ᵥ y)

/-- Such an inverse exists without a full-rank assumption. The restriction of
the constraint map to its row space is injective. -/
theorem exists_rowSpaceInverse (A : Matrix κ ι ℝ) :
    ∃ B, IsRowSpaceInverse A B := by
  classical
  let S := LinearMap.range (Matrix.toEuclideanLin Aᵀ)
  let L := (Matrix.toEuclideanLin A).comp S.subtype
  have hk : LinearMap.ker L = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨v, y, rfl⟩ hv
    have hz : A *ᵥ (Aᵀ *ᵥ y.ofLp) = 0 := congrArg ofLp (LinearMap.mem_ker.mp hv)
    rw [Matrix.mulVec_mulVec] at hz
    have hy : y.ofLp ∈ LinearMap.ker (A * Aᵀ).mulVecLin := hz
    have he := Matrix.ker_mulVecLin_transpose_mul_self Aᵀ
    rw [Matrix.transpose_transpose] at he
    rw [he] at hy
    exact Subtype.ext (congrArg (toLp 2) (LinearMap.mem_ker.mp hy))
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hk
  refine ⟨(S.subtype.comp g).toContinuousLinearMap, fun y => ?_⟩
  let v : S := ⟨Matrix.toEuclideanLin Aᵀ (toLp 2 y), toLp 2 y, rfl⟩
  exact congrArg S.subtype (LinearMap.congr_fun hg v)

/-- Transfer rationality through the coordinate equivalences. Apply the inverse
in Euclidean spaces to measure the displacement in the correct metric. -/
theorem orthogonalProjection_rat_and_l2_residual_bound
    (A : Matrix κ ι ℚ) (b : κ → ℚ) (r : ι → ℚ) (x : ι → ℝ)
    (hfeas : (A.map Rat.cast) *ᵥ x = fun i => (b i : ℝ))
    (hnormal : ∃ y : κ → ℝ, (fun i => (r i : ℝ)) - x = (A.map Rat.cast)ᵀ *ᵥ y)
    (B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (hB : IsRowSpaceInverse (A.map Rat.cast) B) :
    (∃ q : ι → ℚ, x = fun i => (q i : ℝ)) ∧
    ‖toLp 2 ((fun i => (r i : ℝ)) - x)‖ ≤
      ‖B‖ * ‖toLp 2 ((A.map Rat.cast) *ᵥ (fun i => (r i : ℝ)) - (fun i => (b i : ℝ)))‖ := by
  let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toContinuousLinearMap.comp
    (B.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => ℝ)).symm.toContinuousLinearMap)
  refine ⟨(orthogonalProjection_rat_and_residual_bound A b r x hfeas hnormal C
    (fun y => congrArg ofLp (hB y))).1, ?_⟩
  obtain ⟨y, hy⟩ := hnormal
  rw [← hfeas, ← Matrix.mulVec_sub, hy]
  exact (congrArg norm (hB y)).symm.le.trans (B.le_opNorm _)

private theorem exists_normal_solution (A : Matrix κ ι ℝ) (r z : ι → ℝ) :
    ∃ x : ι → ℝ, A *ᵥ x = A *ᵥ z ∧ ∃ y : κ → ℝ, r - x = Aᵀ *ᵥ y := by
  have hrange : LinearMap.range (A * Aᵀ).mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq _ A.rank_self_mul_transpose
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h : A *ᵥ (r - z) ∈ LinearMap.range (A * Aᵀ).mulVecLin := by
    rw [hrange]
    exact ⟨r - z, rfl⟩
  obtain ⟨y, hy⟩ := h
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub] at hy
  refine ⟨r - Aᵀ *ᵥ y, ?_, y, sub_sub_cancel _ _⟩
  rw [Matrix.mulVec_sub, hy, sub_sub_cancel]

end EuclideanProjection

section GramProjection

variable (p : MvPolynomial (Fin n) ℚ) (basis : Fin m → MvPolynomial (Fin n) ℚ)
    (R : Matrix (Fin m) (Fin m) ℚ)

/-- The real Gram space of the given rational data. -/
noncomputable abbrev realGramSpace :=
  gramAffineSubspace (MvPolynomial.map (Rat.castHom ℝ) p)
    (fun i => MvPolynomial.map (Rat.castHom ℝ) (basis i))

/-- Orthogonality to every feasible direction in the Frobenius inner product. -/
def IsGramOrthogonalProjection (X : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  X ∈ realGramSpace p basis ∧
    ∀ Y ∈ realGramSpace p basis, (Y - X).vec ⬝ᵥ (ratMatReal R - X).vec = 0

variable {p basis R} {X Y : Matrix (Fin m) (Fin m) ℝ}

theorem IsGramOrthogonalProjection.unique (hX : IsGramOrthogonalProjection p basis R X)
    (hY : IsGramOrthogonalProjection p basis R Y) : X = Y := by
  apply Matrix.vec_inj.mp
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  have hx := hX.2 Y hY.1
  have hy := hY.2 X hX.1
  rw [Matrix.vec_sub, ← neg_sub, neg_dotProduct, neg_eq_zero] at hx
  rw [Matrix.vec_sub] at hy
  calc
    _ = (X.vec - Y.vec) ⬝ᵥ ((ratMatReal R - Y).vec - (ratMatReal R - X).vec) := by
      rw [Matrix.vec_sub, Matrix.vec_sub, sub_sub_sub_cancel_left]
    _ = 0 := by rw [dotProduct_sub, hy, hx, sub_zero]

private theorem exists_gramProjection_normal
    (h : ∃ Z, Z ∈ realGramSpace p basis) (R : Matrix (Fin m) (Fin m) ℚ) :
    ∃ X, IsGramOrthogonalProjection p basis R X ∧
      ∃ y, (ratMatReal R - X).vec = ((gramConstraintMatrix p basis).map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ y := by
  obtain ⟨Z, hZ⟩ := h
  let A := (gramConstraintMatrix p basis).map (Rat.cast : ℚ → ℝ)
  have he (W : Matrix (Fin m) (Fin m) ℝ) : W ∈ realGramSpace p basis ↔
      A *ᵥ W.vec = (Rat.castHom ℝ) ∘ gramConstraintRhs p basis :=
    mem_map_gramAffineSubspace_iff_mulVec p basis (Rat.castHom ℝ) W
  obtain ⟨x, hx, y, hy⟩ := exists_normal_solution A (ratMatReal R).vec Z.vec
  obtain ⟨X, rfl⟩ := Matrix.vec_bijective.surjective x
  have hf := hx.trans ((he Z).mp hZ)
  refine ⟨X, ⟨(he X).mpr hf, fun W hW => ?_⟩, y, hy⟩
  rw [Matrix.vec_sub, Matrix.vec_sub, hy, Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_sub, hf, (he W).mp hW, sub_self, dotProduct_zero]

/-- Only consistency of the equations is needed. The rounded matrix is arbitrary. -/
theorem existsUnique_gramOrthogonalProjection
    (h : ∃ Z, Z ∈ realGramSpace p basis) (R : Matrix (Fin m) (Fin m) ℚ) :
    ∃! X, IsGramOrthogonalProjection p basis R X := by
  obtain ⟨X, hX, _⟩ := exists_gramProjection_normal h R
  exact ⟨X, hX, fun _ hY => hY.unique hX⟩

/-- Residual in all symmetry and coefficient equations, with the Euclidean metric. -/
noncomputable def gramResidual (p : MvPolynomial (Fin n) ℚ)
    (basis : Fin m → MvPolynomial (Fin n) ℚ) (R : Matrix (Fin m) (Fin m) ℚ) :
    EuclideanSpace ℝ (GramRow p basis) :=
  toLp 2 ((gramConstraintMatrix p basis).map Rat.cast *ᵥ (ratMatReal R).vec -
    (Rat.castHom ℝ) ∘ gramConstraintRhs p basis)

/-- Orthogonal projection preserves rationality and bounds both matrix norms
by the Euclidean residual, even when the equations have dependent rows. -/
theorem gramOrthogonalProjection_rat_and_residual_bound
    (hX : IsGramOrthogonalProjection p basis R X)
    (B : EuclideanSpace ℝ (GramRow p basis) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin m))
    (hB : IsRowSpaceInverse ((gramConstraintMatrix p basis).map Rat.cast) B) :
    ∃ G : Matrix (Fin m) (Fin m) ℚ, X = ratMatReal G ∧ G ∈ gramAffineSubspace p basis ∧
      spectralNorm (ratMatReal G - ratMatReal R) ≤ gramFrobeniusNorm (ratMatReal G - ratMatReal R) ∧
      gramFrobeniusNorm (ratMatReal G - ratMatReal R) ≤ ‖B‖ * ‖gramResidual p basis R‖ := by
  obtain ⟨Y, hY, hn⟩ := exists_gramProjection_normal ⟨X, hX.1⟩ R
  rw [hY.unique hX] at hn
  have hf := (mem_map_gramAffineSubspace_iff_mulVec p basis (Rat.castHom ℝ) X).mp hX.1
  obtain ⟨⟨q, hq⟩, hd⟩ := orthogonalProjection_rat_and_l2_residual_bound
    (gramConstraintMatrix p basis) (gramConstraintRhs p basis) R.vec X.vec hf hn B hB
  obtain ⟨G, rfl⟩ := Matrix.vec_bijective.surjective q
  have he : X = ratMatReal G := Matrix.vec_inj.mp hq
  subst X
  refine ⟨G, rfl, ?_, spectralNorm_le_frobenius _, ?_⟩
  · apply (mem_gramAffineSubspace_iff_mulVec p basis G).mpr
    funext i
    apply Rat.cast_injective (α := ℝ)
    rw [← Rat.coe_castHom, RingHom.map_mulVec]
    exact congrFun hf i
  · rw [gramFrobeniusNorm, Matrix.vec_sub, ← neg_sub, toLp_neg, norm_neg]
    exact hd

/-- The numerical center need only have a positive Rayleigh margin. The combined
error bound allows both the center and the rounded matrix to violate the Gram equations. -/
theorem ratRoundProjectGram_infeasible_preserves_pd
    {G₀ : Matrix (Fin m) (Fin m) ℝ} {δ : ℝ}
    (h₀ : G₀.IsSymm) (hδ : 0 < δ) (hmin : ∀ x, δ * ∑ i, (x i)^2 ≤ x ⬝ᵥ (G₀ *ᵥ x))
    (hX : IsGramOrthogonalProjection p basis R X)
    (B : EuclideanSpace ℝ (GramRow p basis) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin m))
    (hB : IsRowSpaceInverse ((gramConstraintMatrix p basis).map Rat.cast) B)
    (hsmall : spectralNorm (ratMatReal R - G₀) + ‖B‖ * ‖gramResidual p basis R‖ < δ) :
    ∃ G : Matrix (Fin m) (Fin m) ℚ, X = ratMatReal G ∧ G ∈ gramAffineSubspace p basis ∧
      (ratMatReal G).PosDef ∧ IsSumSq p ∧ ∃ c : RatLDLT m, c.A = G ∧ c.verify = true := by
  obtain ⟨G, he, hG, hF, hd⟩ := gramOrthogonalProjection_rat_and_residual_bound hX B hB
  have herr : spectralNorm (ratMatReal G - G₀) < δ := calc
    _ = spectralNorm ((ratMatReal R - G₀) + (ratMatReal G - ratMatReal R)) := by
      congr 1
      abel
    _ ≤ spectralNorm (ratMatReal R - G₀) + spectralNorm (ratMatReal G - ratMatReal R) := by
      unfold spectralNorm
      rw [map_add]
      exact norm_add_le _ _
    _ < δ := lt_of_le_of_lt (add_le_add_right (hF.trans hd) _) hsmall
  have hpd := (posDef_of_spectral_perturbation (Q := ratMatReal G) h₀
    (hG.1.map Rat.cast) hδ hmin herr).1
  obtain ⟨c, hc, hv⟩ := exists_ratLDLT_of_posDef hpd
  refine ⟨G, he, hG, hpd, ?_, c, hc, hv⟩
  rw [hG.2, ← hc]
  exact c.gramPoly_isSumSq hv basis

end GramProjection

end ControlPaperLib.CertificateCheckers
