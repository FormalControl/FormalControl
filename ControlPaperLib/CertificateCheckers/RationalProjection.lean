import ControlPaperLib.CertificateCheckers.SOSCertificates
import Mathlib.Analysis.Matrix.Normed

/-! Strictly feasible Gram matrices, rational rounding and affine projection.
The perturbation budget uses absolute row sums and needs no spectral computation. -/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open scoped Matrix
open MvPolynomial

variable {n m : ℕ}

section Perturbation

variable {E G G₀ : Matrix (Fin n) (Fin n) ℝ} {lamMin ε : ℝ}

/-- Keeping each row's weight separate also handles nonuniform diagonal margins. -/
theorem quadForm_abs_le_weightedRowSum (hE : E.IsSymm) (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ ∑ i, (∑ j, |E i j|) * (x i)^2 := by
  let w := fun i j => |E i j| * (x i)^2
  have hterm (i j : Fin n) : |x i * (E i j * x j)| ≤ (w i j + w j i) / 2 := by
    simp only [w, abs_mul, hE.apply i j]
    nlinarith only [mul_nonneg (abs_nonneg (E i j)) (sq_nonneg (|x i| - |x j|)),
      congrArg (|E i j| * ·) (sq_abs (x i)), congrArg (|E i j| * ·) (sq_abs (x j))]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (w i j + w j i) / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => w j i)]
      exact add_self_div_two _

theorem quadForm_abs_le_maxRowSum (hE : E.IsSymm) (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (⨆ i, ∑ j, |E i j|) * ∑ i, (x i)^2 := by
  refine (quadForm_abs_le_weightedRowSum hE x).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_ciSup (Finite.bddAbove_range fun k => ∑ j, |E k j|) i)
      (sq_nonneg _)

private theorem rowSum_le_of_entrywise (h : ∀ i j, |E i j| ≤ ε) (i : Fin n) :
    ∑ j, |E i j| ≤ (n : ℝ) * ε := by
  simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j

theorem quadForm_abs_le_entrywise (hE : E.IsSymm) (h : ∀ i j, |E i j| ≤ ε)
    (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (n : ℝ) * ε * ∑ i, (x i)^2 := by
  refine (quadForm_abs_le_weightedRowSum hE x).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (rowSum_le_of_entrywise h i) (sq_nonneg _)

/-- The maximum absolute row sum of the perturbation is lost from the lower margin. -/
theorem posDef_add_diagShift_of_perturbation (h₀ : G₀.IsSymm) (hG : G.IsSymm)
    (hl : 0 < lamMin) (hmin : ∀ x, lamMin * ∑ i, (x i)^2 ≤ x ⬝ᵥ (G₀ *ᵥ x))
    (herr : ∀ i, ∑ j, |(G - G₀) i j| < lamMin) :
    G.PosDef ∧ ∀ x, (lamMin - ⨆ i, ∑ j, |(G - G₀) i j|) * ∑ i, (x i)^2 ≤
      x ⬝ᵥ (G *ᵥ x) := by
  let δ := ⨆ i, ∑ j, |(G - G₀) i j|
  have hδ : δ < lamMin := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => simpa [δ, iSup, Real.sSup_empty] using hl
    | inr h => exact Finite.ciSup_lt_iff.mpr herr
  have hbound (x : Fin n → ℝ) : (lamMin - δ) * ∑ i, (x i)^2 ≤ x ⬝ᵥ (G *ᵥ x) := by
    have he := (abs_le.mp (quadForm_abs_le_maxRowSum (hG.sub h₀) x)).1
    rw [Matrix.sub_mulVec, dotProduct_sub] at he
    rw [sub_mul]
    unfold δ
    linarith only [he, hmin x]
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, hbound⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hG.eq]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ) (Finset.sum_pos'
      (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)) (hbound x)

/-- Strict dominance is checked against the off-diagonal part only. -/
theorem posDef_of_strictDiagDom (hG : G.IsSymm)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |G i j| < G i i) : G.PosDef := by
  let D := Matrix.diagonal fun i => G i i
  have hD : D.IsSymm := Matrix.diagonal_transpose _
  have hrow (i : Fin n) : ∑ j, |(G - D) i j| < G i i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Matrix.sub_apply, D, Matrix.diagonal_apply_eq, sub_self, abs_zero, add_zero]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j hj => ?_) (hdom i)
    rw [Matrix.diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm, sub_zero]
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hG.eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hd : x ⬝ᵥ (D *ᵥ x) = ∑ j, G j j * (x j)^2 := by
    simp only [dotProduct, D, Matrix.mulVec_diagonal, sq, mul_left_comm]
  have he := (abs_le.mp (quadForm_abs_le_weightedRowSum (hG.sub hD) x)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, hd] at he
  have hs : ∑ j, (∑ k, |(G - D) j k|) * (x j)^2 < ∑ j, G j j * (x j)^2 :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hrow j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (hrow i) (sq_pos_of_ne_zero hi)⟩
  rw [star_trivial]
  linarith only [he, hs]

end Perturbation

structure RatDiagDomCert (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ

namespace RatDiagDomCert

variable (c : RatDiagDomCert n)

def verify : Bool :=
  ratMatEq c.Aᵀ c.A && decide (∀ i, ∑ j ∈ Finset.univ.erase i, |c.A i j| < c.A i i)

theorem sound (h : c.verify = true) : (ratMatReal c.A).PosDef := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : c.A.IsSymm := ratMatEq_sound h.1
  apply posDef_of_strictDiagDom (hs.map Rat.cast)
  intro i
  simpa only [Matrix.map_apply, Rat.cast_sum, Rat.cast_abs] using
    (Rat.cast_lt (K := ℝ)).mpr (h.2 i)

section
attribute [local semireducible] Rat.add Rat.mul Rat.inv

example : (RatDiagDomCert.mk (n := 2) !![1, -1/2; -1/2, 2]).verify = true := by decide

end

end RatDiagDomCert

section RationalFactors

/-- Eliminate the first column over ℚ. The trailing matrix is positive definite
because it is the restriction of the original form to a graph. -/
private theorem schur_posDef {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (h : (ratMatReal A).PosDef) :
    (ratMatReal (Matrix.of fun i j : Fin n =>
      A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ)).PosDef := by
  let J : Matrix (Fin (n + 1)) (Fin n) ℚ :=
    Matrix.of fun i j => Fin.cases (-(A 0 j.succ / A 0 0))
      (fun k => if k = j then 1 else 0) i
  have hinj : Function.Injective (ratMatReal J).mulVec := by
    intro x y he
    funext i
    simpa [Matrix.mulVec, dotProduct, ratMatReal, J, apply_ite Rat.cast, ite_mul] using
      congrFun he i.succ
  have hJ := h.conjTranspose_mul_mul_same hinj
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← ratMatReal_transpose,
    ← ratMatReal_mul, ← ratMatReal_mul] at hJ
  suffices Jᵀ * A * J = Matrix.of fun i j : Fin n =>
      A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ by rwa [this] at hJ
  have h00 : 0 < A 0 0 := Rat.cast_pos (K := ℝ) |>.mp (h.diag_pos (i := 0))
  have hsym (i : Fin n) : A 0 i.succ = A i.succ 0 :=
    Rat.cast_injective (α := ℝ) (h.isHermitian.isSymm.apply i.succ 0)
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, J, Function.swap, ite_mul, mul_ite, hsym i]
  field_simp [h00.ne']
  ring

/-- Every rational matrix that is positive definite over ℝ has an exact
certificate accepted by the rational LDLᵀ checker. -/
theorem exists_ratLDLT_of_posDef {A : Matrix (Fin n) (Fin n) ℚ}
    (h : (ratMatReal A).PosDef) : ∃ c : RatLDLT n, c.A = A ∧ c.verify = true := by
  induction n with
  | zero =>
    refine ⟨⟨A, 1, 0⟩, rfl, ?_⟩
    simp [RatLDLT.verify, RatLDLT.isUnitLower, RatLDLT.isDiagPos, RatLDLT.matchesFactorization]
  | succ n ih =>
    obtain ⟨c, hc, hv⟩ := ih (schur_posDef h)
    have h00 : 0 < A 0 0 := Rat.cast_pos (K := ℝ) |>.mp (h.diag_pos (i := 0))
    have hsym (i : Fin n) : A 0 i.succ = A i.succ 0 :=
      Rat.cast_injective (α := ℝ) (h.isHermitian.isSymm.apply i.succ 0)
    have hf : ∀ i j, c.A i j = ∑ k, c.L i k * c.d k * c.L j k := by
      simpa [RatLDLT.matchesFactorization] using (Bool.and_eq_true_iff.mp hv).2
    rw [hc] at hf
    have ht : ((∀ i, c.L i i = 1) ∧ (∀ i j, i < j → c.L i j = 0)) ∧ (∀ i, 0 < c.d i) := by
      simpa [RatLDLT.isUnitLower, RatLDLT.isDiagPos, imp_iff_not_or] using
        (Bool.and_eq_true_iff.mp hv).1
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i =>
      Fin.cases (Fin.cons 1 (fun _ => 0)) (fun k => Fin.cons (A k.succ 0 / A 0 0) (c.L k)) i
    let d : Fin (n + 1) → ℚ := Fin.cons (A 0 0) c.d
    refine ⟨⟨A, L, d⟩, rfl, ?_⟩
    simp only [RatLDLT.verify, RatLDLT.isUnitLower, RatLDLT.isDiagPos,
      RatLDLT.matchesFactorization, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, forall_const, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [L, ht.1.1]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [L]
      exact ht.1.2 _ _
    · intro i
      cases i using Fin.cases <;> simp [d, h00, ht.2]
    · intro i j
      rw [Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [L, d]
      · rename_i j
        simp [L, d, hsym j, mul_div_cancel₀ _ h00.ne']
      · simp [L, d, h00.ne']
      · rename_i i j
        simp only [L, d, Matrix.of_apply, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
          ← hf, hsym j]
        field_simp [h00.ne']
        ring

private theorem isSumSq_C_rat {q : ℚ} (hq : 0 < q) :
    IsSumSq (C q : MvPolynomial (Fin n) ℚ) := by
  have he : q = (q.num.toNat : ℚ) * q.den * ((q.den : ℚ)⁻¹ * (q.den : ℚ)⁻¹) := by
    have hn : (q.num.toNat : ℚ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)
    rw [hn]
    conv_lhs => rw [← Rat.num_div_den q]
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  rw [he, map_mul, map_mul, map_mul, map_natCast, map_natCast]
  exact ((IsSumSq.natCast _).mul (IsSumSq.natCast _)).mul (.mul_self _)

/-- Positive rational pivots give sums of squares over ℚ itself. -/
theorem RatLDLT.gramPoly_isSumSq (c : RatLDLT m) (hc : c.verify = true)
    (basis : Fin m → MvPolynomial (Fin n) ℚ) : IsSumSq (gramPoly basis c.A) := by
  have hd : ∀ i, 0 < c.d i :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  have hf : ∀ i j, c.A i j = ∑ k, c.L i k * c.d k * c.L j k := by
    simpa [RatLDLT.matchesFactorization] using (Bool.and_eq_true_iff.mp hc).2
  have he : gramPoly basis c.A =
      ∑ k, C (c.d k) * (∑ i, C (c.L i k) * basis i)^2 := by
    simp only [gramPoly, hf, map_sum, map_mul, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ k, ∑ j, C (c.L i k) * C (c.d k) * C (c.L j k) * basis i * basis j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ring
  rw [he]
  exact IsSumSq.sum fun i _ => (isSumSq_C_rat (hd i)).mul (by rw [sq]; exact .mul_self _)

end RationalFactors

section Projection

open scoped Matrix.Norms.Elementwise

variable {p : MvPolynomial (Fin n) ℚ} {basis : Fin m → MvPolynomial (Fin n) ℚ}
    {G₀ : Matrix (Fin m) (Fin m) ℝ} {G : Matrix (Fin m) (Fin m) ℚ}
    {lamMin ε K : ℝ}

/-- Any symmetric numerical matrix `G₀` (not necessarily feasible in the Gram
affine subspace) within the row-sum perturbation margin of an exact rational
Gram matrix `G` yields a certified positive-definite rational `RatLDLT` SOS
certificate over ℚ. -/
theorem ratProjectGram_preserves_pd
    (h₀ : G₀.IsSymm)
    (hG : G ∈ gramAffineSubspace p basis)
    (hl : 0 < lamMin) (hmin : ∀ x, lamMin * ∑ i, (x i)^2 ≤ x ⬝ᵥ (G₀ *ᵥ x))
    (herr : ∀ i, ∑ j, |(G i j : ℝ) - G₀ i j| < lamMin) :
    (ratMatReal G).PosDef ∧ IsSumSq p ∧ ∃ c : RatLDLT m, c.A = G ∧ c.verify = true := by
  have hpd := (posDef_add_diagShift_of_perturbation (G := ratMatReal G) h₀
    (hG.1.map Rat.cast) hl hmin herr).1
  obtain ⟨c, hc, hv⟩ := exists_ratLDLT_of_posDef hpd
  refine ⟨hpd, ?_, c, hc, hv⟩
  rw [hG.2, ← hc]
  exact c.gramPoly_isSumSq hv basis

/-- The bound uses the linear part of the affine projection. It applies also to
orthogonal projections expressed in the entrywise maximum norm. -/
theorem affineProjection_distance_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : AffineSubspace ℝ V} (P : V →ᴬ[ℝ] V)
    (hid : ∀ y, P (P y) = P y) (hrange : Set.range P = (S : Set V))
    (hop : ‖P.contLinear‖ ≤ K) {y₀ : V} (h₀ : y₀ ∈ S) (y : V) :
    P y ∈ S ∧ ‖P y - y₀‖ ≤ K * ‖y - y₀‖ := by
  have hfix : P y₀ = y₀ := by
    obtain ⟨z, rfl⟩ := show y₀ ∈ Set.range P from hrange.symm ▸ h₀
    exact hid z
  have hdiff : P.contLinear (y - y₀) = P y - y₀ := by
    simpa only [vsub_eq_sub, hfix] using P.contLinear_apply_vsub y y₀
  refine ⟨show P y ∈ (S : Set V) from hrange ▸ Set.mem_range_self y, ?_⟩
  rw [← hdiff]
  exact P.contLinear.le_of_opNorm_le hop _

/-- A projected matrix is strictly positive definite when the rounding budget,
amplified by the projection norm and row length, fits inside the original margin. -/
theorem projectGram_posDef_of_rounding
    {p : MvPolynomial (Fin n) ℝ} {basis : Fin m → MvPolynomial (Fin n) ℝ}
    (P : Matrix (Fin m) (Fin m) ℝ →ᴬ[ℝ] Matrix (Fin m) (Fin m) ℝ)
    (hid : ∀ Y, P (P Y) = P Y)
    (hrange : Set.range P = (gramAffineSubspace p basis : Set _))
    (hop : P.contLinear.opNorm ≤ K) (h₀ : G₀ ∈ gramAffineSubspace p basis)
    (hl : 0 < lamMin) (hmin : ∀ x, lamMin * ∑ i, (x i)^2 ≤ x ⬝ᵥ (G₀ *ᵥ x))
    (R : Matrix (Fin m) (Fin m) ℝ) (hε : 0 ≤ ε)
    (hround : ∀ i j, |R i j - G₀ i j| ≤ ε) (hsmall : (m : ℝ) * (K * ε) < lamMin) :
    P R ∈ gramAffineSubspace p basis ∧ ‖P R - G₀‖ ≤ K * ε ∧ (P R).PosDef := by
  obtain ⟨hmem, hdist⟩ := affineProjection_distance_bound P hid hrange hop h₀ R
  have hbound : ‖P R - G₀‖ ≤ K * ε := by
    refine hdist.trans (mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hε).mpr ?_)
      (P.contLinear.opNorm_nonneg.trans hop))
    intro i j
    rw [Real.norm_eq_abs]
    exact hround i j
  refine ⟨hmem, hbound, (posDef_add_diagShift_of_perturbation h₀.1 hmem.1 hl hmin ?_).1⟩
  have he := (Matrix.norm_le_iff ((norm_nonneg _).trans hbound)).mp hbound
  simp only [Real.norm_eq_abs] at he
  exact fun i => (rowSum_le_of_entrywise he i).trans_lt hsmall

/-- Entrywise rounding followed by a bounded affine projection. The exact
projection of the rounded input may be supplied in rational arithmetic. -/
theorem ratRoundProjectGram_preserves_pd
    (P : Matrix (Fin m) (Fin m) ℝ →ᴬ[ℝ] Matrix (Fin m) (Fin m) ℝ)
    (hid : ∀ Y, P (P Y) = P Y)
    (hrange : Set.range P = (gramAffineSubspace (MvPolynomial.map (Rat.castHom ℝ) p)
      (fun i => MvPolynomial.map (Rat.castHom ℝ) (basis i)) : Set _))
    (hop : P.contLinear.opNorm ≤ K)
    (h₀ : G₀ ∈ gramAffineSubspace (MvPolynomial.map (Rat.castHom ℝ) p)
      (fun i => MvPolynomial.map (Rat.castHom ℝ) (basis i)))
    (hl : 0 < lamMin) (hmin : ∀ x, lamMin * ∑ i, (x i)^2 ≤ x ⬝ᵥ (G₀ *ᵥ x))
    (R : Matrix (Fin m) (Fin m) ℚ) (hε : 0 ≤ ε)
    (hround : ∀ i j, |(R i j : ℝ) - G₀ i j| ≤ ε)
    (hproj : P (ratMatReal R) = ratMatReal G) (hsmall : (m : ℝ) * (K * ε) < lamMin) :
    G ∈ gramAffineSubspace p basis ∧ ‖ratMatReal G - G₀‖ ≤ K * ε ∧
      (ratMatReal G).PosDef ∧ IsSumSq p ∧ ∃ c : RatLDLT m, c.A = G ∧ c.verify = true := by
  obtain ⟨hmem, hbound, hpd⟩ := projectGram_posDef_of_rounding P hid hrange hop h₀ hl hmin
    (ratMatReal R) hε hround hsmall
  rw [hproj] at hmem hbound hpd
  have hG : G ∈ gramAffineSubspace p basis := by
    refine ⟨Matrix.IsSymm.ext fun i j => Rat.cast_injective (α := ℝ) (hmem.1.apply i j), ?_⟩
    apply MvPolynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective
    simpa only [gramPoly, map_sum, map_mul, map_C, Rat.coe_castHom, ratMatReal,
      Matrix.map_apply] using hmem.2
  obtain ⟨c, hc, hv⟩ := exists_ratLDLT_of_posDef hpd
  refine ⟨hG, hbound, hpd, ?_, c, hc, hv⟩
  rw [hG.2, ← hc]
  exact c.gramPoly_isSumSq hv basis

end Projection

/-- Orthogonal projection onto rational linear equations, for example the
coefficient equations on vectorized Gram matrices. Feasibility and a normal
displacement characterize the projection. The pseudoinverse B is only used
through its left inverse law on the row space, allowing redundant equations. -/
theorem orthogonalProjection_rat_and_residual_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℚ) (b : κ → ℚ) (r : ι → ℚ) (x : ι → ℝ)
    (hfeas : (A.map Rat.cast) *ᵥ x = fun i => (b i : ℝ))
    (hnormal : ∃ y : κ → ℝ, (fun i => (r i : ℝ)) - x = (A.map Rat.cast)ᵀ *ᵥ y)
    (B : (κ → ℝ) →L[ℝ] (ι → ℝ))
    (hB : ∀ y : κ → ℝ, B ((A.map Rat.cast) *ᵥ ((A.map Rat.cast)ᵀ *ᵥ y)) =
      (A.map Rat.cast)ᵀ *ᵥ y) :
    (∃ q : ι → ℚ, x = fun i => (q i : ℝ)) ∧
    ‖(fun i => (r i : ℝ)) - x‖ ≤
      ‖B‖ * ‖(A.map Rat.cast) *ᵥ (fun i => (r i : ℝ)) - (fun i => (b i : ℝ))‖ := by
  obtain ⟨y, hy⟩ := hnormal
  constructor
  · -- Apply a ℚ-linear retraction to the normal equations. Uniqueness of the
    -- projected point forces it to equal its retraction, even if y is not unique.
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
    let g : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp f
    have hmul (a : ℚ) (t : ℝ) : g (a * t) = a * g t := by
      simpa only [Rat.smul_def] using g.map_smul a t
    have hrat (a : ℚ) : g a = a := by
      simpa [g, hf] using hmul a 1
    have hg : (A.map Rat.cast) *ᵥ (g ∘ x) = fun i => (b i : ℝ) := by
      funext i
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
        map_sum, hmul, hrat] using congrArg g (congrFun hfeas i)
    have hgy : (fun i => (r i : ℝ)) - (g ∘ x) = (A.map Rat.cast)ᵀ *ᵥ (g ∘ y) := by
      funext i
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Function.comp_apply, Pi.sub_apply, map_sum, map_sub, hmul, hrat] using
        congrArg g (congrFun hy i)
    refine ⟨f ∘ x, ?_⟩
    change x = g ∘ x
    have he : x - g ∘ x = (A.map Rat.cast)ᵀ *ᵥ (g ∘ y - y) := by
      rw [Matrix.mulVec_sub, ← hgy, ← hy]
      abel
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    calc
      _ = (x - g ∘ x) ⬝ᵥ ((A.map Rat.cast)ᵀ *ᵥ (g ∘ y - y)) := congrArg ((x - g ∘ x) ⬝ᵥ ·) he
      _ = 0 := by
        rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_sub, hfeas, hg, sub_self,
          dotProduct_zero]
  · rw [← hfeas, ← Matrix.mulVec_sub, hy]
    exact (congrArg norm (hB y)).symm.le.trans (B.le_opNorm _)

end ControlPaperLib.CertificateCheckers
