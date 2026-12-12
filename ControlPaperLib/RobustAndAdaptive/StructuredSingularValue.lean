import ControlPaperLib.Foundations.LinearControl
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp

/-! # Complex structured singular value

The block partition is specified by labelling the coordinates. This allows arbitrary
block sizes and simultaneous permutations of the rows and columns. All matrix norms
below are operator norms for the Euclidean inner product.

References: A. Packard and J. Doyle, *The complex structured singular value* (1993),
and K. Zhou, J. Doyle and K. Glover, *Robust and Optimal Control* (1996).
-/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

noncomputable section

open Matrix Set Filter
open scoped Matrix.Norms.L2Operator Topology

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev lin (n : ℕ) := toEuclideanCLM (𝕜 := ℂ) (n := Fin n)

variable {n : ℕ}

/-- The largest singular value, i.e. the Euclidean operator norm. -/
def sigmaMax (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ‖M‖

theorem sigmaMax_eq_opNorm (M : Matrix (Fin n) (Fin n) ℂ) :
    sigmaMax M = ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M‖ := rfl

/-- The left labels designate repeated complex scalars and the right labels
designate unrestricted complex square blocks. The size of a block is the
cardinality of the corresponding fibre. -/
structure BlockStructure (n : ℕ) where
  S : ℕ
  F : ℕ
  block : Fin n → Fin S ⊕ Fin F
  onto : Function.Surjective block

variable (B : BlockStructure n) (M : Matrix (Fin n) (Fin n) ℂ)

private abbrev Label := Fin B.S ⊕ Fin B.F

/-- Orthogonal coordinate projection onto a single block. -/
def BlockStructure.proj (b : Fin B.S ⊕ Fin B.F) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => if B.block i = b then 1 else 0)

/-- Commuting with the block projections is exactly block diagonality.
On a repeated block the entire restriction must be a scalar multiple of the identity. -/
def ΔSet : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | (∀ b, Commute A (B.proj b)) ∧
    ∀ i, ∃ z : ℂ, B.proj (.inl i) * A = z • B.proj (.inl i)}
  zero_mem' := ⟨fun _ => Commute.zero_left _, fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro A C ⟨hA,hA'⟩ ⟨hC,hC'⟩
    refine ⟨fun b => (hA b).add_left (hC b), fun i => ?_⟩
    obtain ⟨a,ha⟩ := hA' i
    obtain ⟨c,hc⟩ := hC' i
    exact ⟨a+c, by rw [Matrix.mul_add, ha, hc, add_smul]⟩
  smul_mem' := by
    rintro z A ⟨hA,hA'⟩
    refine ⟨fun b => (hA b).smul_left z, fun i => ?_⟩
    obtain ⟨a,ha⟩ := hA' i
    exact ⟨z*a, by rw [Matrix.mul_smul, ha, smul_smul]⟩

theorem scalar_mem_ΔSet (z : ℂ) : z • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ ΔSet B :=
  ⟨fun _ => (Commute.one_left _).smul_left z, fun _ => ⟨z, by simp⟩⟩

/-- Invertible elements of the commutant of the structured uncertainty space. -/
def CommutantScalings : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {D | IsUnit D ∧ ∀ A ∈ ΔSet B, Commute D A}

/-- The closed unit ball of admissible perturbations. -/
def uncertaintyBall : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A ∈ ΔSet B ∧ sigmaMax A ≤ 1}

/-- Perturbations at which the return difference loses invertibility. -/
def destabilizers : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A ∈ ΔSet B ∧ (1 - M * A).det = 0}

/-- Complex structured singular value. The infimum is taken over the image
of the feasible set so that empty fibres never contribute a real infimum. -/
def mu : ℝ := by
  classical
  exact if (destabilizers B M).Nonempty then (sInf (sigmaMax '' destabilizers B M))⁻¹ else 0

/-- The best upper bound from commutant scalings. -/
def scalingBound : ℝ :=
  sInf ((fun D => sigmaMax (D * M * D⁻¹)) '' CommutantScalings B)

private theorem destabilizer_pos {A : Mat n} (h : A ∈ destabilizers B M) :
    0 < sigmaMax A := by
  apply norm_pos_iff.mpr
  intro ha
  simpa [ha] using h.2

/-- The minimum exists whenever the singularity constraint is feasible.
In particular the zero perturbation is never a minimizer. -/
theorem exists_min_destabilizer (h : (destabilizers B M).Nonempty) :
    ∃ A ∈ destabilizers B M, 0 < sigmaMax A ∧
      sInf (sigmaMax '' destabilizers B M) = sigmaMax A ∧
      ∀ C ∈ destabilizers B M, sigmaMax A ≤ sigmaMax C := by
  obtain ⟨C,hC⟩ := h
  have hc : IsClosed (destabilizers B M) :=
    (ΔSet B).isClosed_of_finiteDimensional.inter
      (isClosed_eq (show Continuous (fun A : Mat n => (1 - M * A).det) by fun_prop)
        continuous_const)
  have hcompact := (isCompact_closedBall (0 : Mat n) ‖C‖).inter_right hc
  have hmem : C ∈ Metric.closedBall (0 : Mat n) ‖C‖ := by simp
  obtain ⟨A,⟨_,ha⟩,hmin⟩ := hcompact.exists_isMinOn ⟨C,hmem,hC⟩ continuous_norm.continuousOn
  have hle (D) (hd : D ∈ destabilizers B M) : sigmaMax A ≤ sigmaMax D := by
    by_cases h : ‖D‖ ≤ ‖C‖
    · exact hmin ⟨by simpa using h, hd⟩
    exact (hmin ⟨hmem,hC⟩).trans (le_of_not_ge h)
  refine ⟨A, ha, destabilizer_pos B M ha, IsLeast.csInf_eq ⟨⟨A,ha,rfl⟩,?_⟩, hle⟩
  rintro _ ⟨D,hd,rfl⟩
  exact hle D hd

private theorem mu_cases :
    (destabilizers B M = ∅ ∧ mu B M = 0) ∨
    ∃ A ∈ destabilizers B M, 0 < sigmaMax A ∧ mu B M = (sigmaMax A)⁻¹ ∧
      ∀ C ∈ destabilizers B M, sigmaMax A ≤ sigmaMax C := by
  classical
  by_cases h : (destabilizers B M).Nonempty
  · obtain ⟨A,ha,hp,he,hl⟩ := exists_min_destabilizer B M h
    exact Or.inr ⟨A,ha,hp,by simp [mu,h,he],hl⟩
  exact Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp h,by simp [mu,h]⟩

theorem mu_zero : mu B 0 = 0 := by
  simp [mu,destabilizers]

theorem mu_nonneg : 0 ≤ mu B M := by
  rcases mu_cases B M with ⟨_,h⟩ | ⟨_,_,hp,h,_⟩
  · exact h.ge
  · rw [h]
    exact (inv_pos.mpr hp).le

theorem inv_sigmaMax_le_mu {A : Matrix (Fin n) (Fin n) ℂ} (ha : A ∈ destabilizers B M) :
    (sigmaMax A)⁻¹ ≤ mu B M := by
  rcases mu_cases B M with ⟨he,_⟩ | ⟨C,_,hp,h,hl⟩
  · simp [he] at ha
  rw [h]
  exact inv_anti₀ hp (hl A ha)

/-- Robust nonsingularity on the closed unit ball is equivalent to a strict
structured singular value bound. -/
theorem robust_nonsingularity_iff :
    (∀ A ∈ uncertaintyBall B, (1 - M * A).det ≠ 0) ↔ mu B M < 1 := by
  constructor
  · intro h
    rcases mu_cases B M with ⟨_,he⟩ | ⟨A,ha,hp,he,_⟩
    · simp [he]
    rw [he,inv_lt_one₀ hp]
    exact lt_of_not_ge fun hle => h A ⟨ha.1,hle⟩ ha.2
  · intro h A ha hs
    have hd : A ∈ destabilizers B M := ⟨ha.1,hs⟩
    exact h.not_ge (((one_le_inv₀ (destabilizer_pos B M hd)).mpr ha.2).trans
      (inv_sigmaMax_le_mu B M hd))

theorem mu_le_sigmaMax : mu B M ≤ sigmaMax M := by
  rcases mu_cases B M with ⟨_,he⟩ | ⟨A,ha,hp,he,_⟩
  · rw [he]
    exact norm_nonneg _
  rw [he,inv_le_iff_one_le_mul₀ hp]
  refine le_trans (le_of_not_gt fun h => ?_) (norm_mul_le M A)
  have hu := isUnit_one_sub_of_norm_lt_one h
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) ha.2


/-- Similarity by an invertible commutant element preserves the entire singularity set. -/
theorem mu_similarity {D : Matrix (Fin n) (Fin n) ℂ} (hd : D ∈ CommutantScalings B) :
    mu B (D * M * D⁻¹) = mu B M := by
  have hi := D.nonsing_inv_mul ((isUnit_iff_isUnit_det D).mp hd.1)
  have he : destabilizers B (D * M * D⁻¹) = destabilizers B M := by
    ext A
    refine and_congr_right fun ha => ?_
    rw [Matrix.mul_assoc D, Matrix.mul_assoc D, det_one_sub_mul_comm D,
      Matrix.mul_assoc, Matrix.mul_assoc, ← (hd.2 A ha).eq, ← Matrix.mul_assoc D⁻¹,
      hi, one_mul]
  unfold mu
  rw [he]

private theorem identity_scaling : (1 : Mat n) ∈ CommutantScalings B :=
  ⟨isUnit_one, fun _ _ => Commute.one_left _⟩

theorem mu_le_scalingBound : mu B M ≤ scalingBound B M := by
  unfold scalingBound
  refine le_csInf ⟨_,1,identity_scaling B,rfl⟩ ?_
  rintro _ ⟨D,hd,rfl⟩
  rw [← mu_similarity B M hd]
  exact mu_le_sigmaMax _ _

theorem scalingBound_le {D : Matrix (Fin n) (Fin n) ℂ} (hd : D ∈ CommutantScalings B) :
    scalingBound B M ≤ sigmaMax (D * M * D⁻¹) := by
  refine csInf_le ⟨0,?_⟩ ⟨D,hd,rfl⟩
  rintro _ ⟨_,_,rfl⟩
  exact norm_nonneg _

theorem scalingBound_le_sigmaMax : scalingBound B M ≤ sigmaMax M := by
  simpa using scalingBound_le B M (identity_scaling B)

/-- The scalar feedback singularity condition expressed in terms of the spectrum. -/
theorem scalar_singularity_iff {z : ℂ} (hz : z ≠ 0) :
    (1 - M * (z • (1 : Matrix (Fin n) (Fin n) ℂ))).det = 0 ↔ z⁻¹ ∈ spectrum ℂ M := by
  have he : 1 - M * (z • (1 : Mat n)) = z • (algebraMap ℂ (Mat n) z⁻¹ - M) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz,
      one_smul, Matrix.mul_smul, mul_one]
  rw [he,det_smul,spectrum.mem_iff,isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  simp [hz]

private theorem norm_id [NeZero n] : ‖(1 : Mat n)‖ = 1 := by
  rw [cstar_norm_def, map_one, norm_one]

theorem spectralRadius_le_mu : (spectralRadius ℂ M).toReal ≤ mu B M := by
  apply ENNReal.toReal_le_of_le_ofReal (mu_nonneg B M)
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  by_cases h : z = 0
  · simp [h]
  have ha : z⁻¹ • (1 : Mat n) ∈ destabilizers B M :=
    ⟨scalar_mem_ΔSet B _, (scalar_singularity_iff M (inv_ne_zero h)).mpr (by simpa)⟩
  have : NeZero n := ⟨fun hn => by subst n; simpa using ha.2⟩
  have hl := inv_sigmaMax_le_mu B M ha
  simp only [sigmaMax,norm_smul,norm_id,mul_one,norm_inv,inv_inv] at hl
  exact (ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (mu_nonneg B M)).mpr hl

/-- Lower and upper bounds for arbitrary complex block structures. -/
theorem structured_singular_value_bounds :
    (spectralRadius ℂ M).toReal ≤ mu B M ∧ mu B M ≤ scalingBound B M ∧
      scalingBound B M ≤ sigmaMax M :=
  ⟨spectralRadius_le_mu B M, mu_le_scalingBound B M, scalingBound_le_sigmaMax B M⟩

private theorem proj_unique (b : Label B) (h : ∀ a : Label B, a = b) : B.proj b = 1 := by
  simp [BlockStructure.proj,h]

/-- One repeated scalar block gives the spectral radius. -/
theorem mu_single_scalar (hS : B.S = 1) (hF : B.F = 0) :
    mu B M = (spectralRadius ℂ M).toReal := by
  refine le_antisymm ?_ (spectralRadius_le_mu B M)
  rcases mu_cases B M with ⟨_,he⟩ | ⟨A,ha,hp,he,_⟩
  · rw [he]
    exact ENNReal.toReal_nonneg
  let i : Fin B.S := ⟨0,by omega⟩
  have hproj := proj_unique B (.inl i) (by
    rintro (j|j)
    · congr 1
      exact Fin.ext (by omega)
    · have := j.isLt
      omega)
  obtain ⟨z,hz⟩ := ha.1.2 i
  rw [hproj, one_mul] at hz
  subst A
  have hz0 : z ≠ 0 := by
    intro e
    simp [sigmaMax,e] at hp
  have : NeZero n := ⟨fun hn => by subst n; simpa using ha.2⟩
  have hs := (scalar_singularity_iff M hz0).mp ha.2
  have hn : spectralRadius ℂ M ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) M)
  rw [he,sigmaMax,norm_smul,norm_id,mul_one,← norm_inv]
  have hl : (↑‖z⁻¹‖₊ : ENNReal) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ M) => (↑‖w‖₊ : ENNReal)) _ hs
  exact ENNReal.toReal_mono hn hl


private theorem feedback_zero (A : Mat n) {x : Vec n} (hx : x ≠ 0)
    (h : lin n A (lin n M x) = x) : (1 - M * A).det = 0 := by
  rw [det_one_sub_mul_comm]
  by_contra hn
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have hz : lin n (1 - A * M) x = 0 := by
    rw [map_sub,map_one,map_mul]
    exact sub_eq_zero.mpr h.symm
  have hmu := mulVec_injective_iff_isUnit.mpr hu
  apply hx
  exact (WithLp.equiv 2 _).injective (hmu (by
    change (1 - A * M) *ᵥ x.ofLp = (1 - A * M) *ᵥ (0 : Fin n → ℂ)
    rw [mulVec_zero]
    exact congrArg WithLp.ofLp hz))

private theorem norm_attained [NeZero n] :
    ∃ x : Vec n, ‖x‖ = 1 ∧ ‖lin n M x‖ = sigmaMax M := by
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : Vec n) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (lin n M).continuous.norm.continuousOn
  have hx' : ‖x‖ = 1 := by simpa using hx
  refine ⟨x,hx',le_antisymm ?_ ?_⟩
  · simpa only [sigmaMax_eq_opNorm,hx',mul_one] using (lin n M).le_opNorm x
  rw [sigmaMax_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    (fun y hy => hm (by simpa using hy))

-- The feedback operator is x y* / ‖y‖². For a maximizing unit vector x,
-- taking y = M x gives the usual outer product of singular vectors.
private theorem rank_one_feedback (x y : Vec n) (hy : y ≠ 0) :
    ∃ A : Mat n, lin n A y = x ∧ sigmaMax A = ‖x‖ / ‖y‖ := by
  let T := (↑‖y‖ : ℂ)⁻¹ ^ 2 • InnerProductSpace.rankOne ℂ x y
  have hp := norm_pos_iff.mpr hy
  refine ⟨(lin n).symm T,?_,?_⟩
  · rw [StarAlgEquiv.apply_symm_apply]
    simp only [T,_root_.smul_apply,InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K,smul_smul]
    change ((↑‖y‖ : ℂ)⁻¹ ^ 2 * (↑‖y‖ : ℂ) ^ 2) • x = x
    rw [← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_pow,one_smul]
  rw [sigmaMax_eq_opNorm, StarAlgEquiv.apply_symm_apply, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    InnerProductSpace.norm_rankOne]
  field_simp

/-- One full complex block gives the largest singular value. -/
theorem mu_single_full (hS : B.S = 0) (hF : B.F = 1) :
    mu B M = sigmaMax M := by
  refine le_antisymm (mu_le_sigmaMax B M) ?_
  by_cases hm : M = 0
  · simpa [hm,sigmaMax] using mu_nonneg B M
  have : NeZero n := ⟨fun hn => by subst n; exact hm (Subsingleton.elim _ _)⟩
  obtain ⟨x,hx,he⟩ := norm_attained M
  have hy : lin n M x ≠ 0 := norm_pos_iff.mp (he.symm ▸ (norm_pos_iff.mpr hm))
  obtain ⟨A,ha,hval⟩ := rank_one_feedback x (lin n M x) hy
  have had : A ∈ ΔSet B := by
    refine ⟨fun b => ?_, fun i => by have := i.isLt; omega⟩
    rw [proj_unique B b]
    · exact Commute.one_right _
    rintro (i|i) <;> cases b with
    | inl j => have := j.isLt; omega
    | inr j => first | (have := i.isLt; omega) | exact congrArg Sum.inr (Fin.ext (by omega))
  have hd : A ∈ destabilizers B M :=
    ⟨had, feedback_zero M A (norm_ne_zero_iff.mp (by rw [hx]; norm_num)) ha⟩
  simpa [hval,hx,he] using inv_sigmaMax_le_mu B M hd


section Blocks

private abbrev clip (b : Label B) := lin n (B.proj b)

private theorem clip_apply (b : Label B) (x : Vec n) (i : Fin n) :
    clip B b x i = if B.block i = b then x i else 0 := by
  simp [clip,lin,BlockStructure.proj,mulVec_diagonal]

private theorem proj_mul (a b : Label B) :
    B.proj a * B.proj b = if a = b then B.proj a else 0 := by
  unfold BlockStructure.proj
  rw [diagonal_mul_diagonal]
  split
  · subst b
    congr 1
    funext i
    split <;> simp
  · ext i j
    simp only [diagonal_apply,Matrix.zero_apply]
    split_ifs <;> grind

/-- Every admissible scaling preserves every coordinate block. -/
theorem scaling_commutes_proj {D : Matrix (Fin n) (Fin n) ℂ} (hd : D ∈ CommutantScalings B)
    (b : Fin B.S ⊕ Fin B.F) : Commute D (B.proj b) := by
  apply hd.2
  constructor
  · intro a
    show B.proj b * B.proj a = B.proj a * B.proj b
    by_cases h : a = b
    · rw [h]
    simp [proj_mul,h,Ne.symm h]
  intro i
  by_cases h : Sum.inl i = b
  · exact ⟨1, by simp [proj_mul,h]⟩
  exact ⟨0, by simp [proj_mul,h]⟩

private theorem proj_star (b : Label B) : star (B.proj b) = B.proj b := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [BlockStructure.proj]
  simp [BlockStructure.proj,h,Ne.symm h]

private theorem partition_norm (x : Vec n) :
    ∑ b : Label B, ‖clip B b x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,clip_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (B.block i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  simp

private theorem clip_le (b : Label B) (x : Vec n) : ‖clip B b x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← partition_norm B x]
  exact Finset.single_le_sum (f := fun a => ‖clip B a x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private theorem clip_clip (b : Label B) (x : Vec n) : clip B b (clip B b x) = clip B b x := by
  change (lin n (B.proj b) * lin n (B.proj b)) x = _
  rw [← map_mul,proj_mul]; simp

private theorem assemble (A : Label B → Mat n) (hA : ∀ b, sigmaMax (A b) ≤ 1)
    (hs : ∀ i, ∃ z : ℂ, A (.inl i) = z • (1 : Mat n)) :
    ∃ D ∈ uncertaintyBall B, ∀ b x,
      clip B b (lin n D x) = clip B b (lin n (A b) (clip B b x)) := by
  let D := ∑ b, B.proj b * A b * B.proj b
  have hl (b : Label B) : B.proj b * D = B.proj b * A b * B.proj b := by
    simp only [D,Finset.mul_sum,← Matrix.mul_assoc,proj_mul]
    simp
  have hr (b : Label B) : D * B.proj b = B.proj b * A b * B.proj b := by
    simp only [D,Finset.sum_mul,Matrix.mul_assoc,proj_mul]
    simp
  have he (b : Label B) (x : Vec n) :
      clip B b (lin n D x) = clip B b (lin n (A b) (clip B b x)) := by
    simpa only [map_mul,mul_apply_eq_comp] using congrArg (fun T => lin n T x) (hl b)
  refine ⟨D,⟨⟨fun b => (hr b).trans (hl b).symm,fun i => ?_⟩,?_⟩,he⟩
  · obtain ⟨z,hz⟩ := hs i
    exact ⟨z, by rw [hl,hz,Matrix.mul_smul,mul_one,Matrix.smul_mul,proj_mul]; simp⟩
  rw [sigmaMax_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← partition_norm B (lin n D x),← partition_norm B x]
  apply Finset.sum_le_sum
  intro b _
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) ((clip_le _ _ _).trans
    (((lin n (A b)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hA b)))) _

-- The scalar restrictions require a common complex phase and amplitude
-- throughout a block. A norm comparison alone suffices on each full block.
private theorem no_feedback (h : mu B M < 1) (x : Vec n) (hx : x ≠ 0)
    (hS : ∀ i, ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      clip B (.inl i) x = z • clip B (.inl i) (lin n M x))
    (hF : ∀ j, ‖clip B (.inr j) x‖ ≤ ‖clip B (.inr j) (lin n M x)‖) :
    False := by
  have : NeZero n := ⟨fun hn => by subst n; exact hx (Subsingleton.elim _ _)⟩
  choose z hz hs using hS
  have hf (j : Fin B.F) : ∃ A : Mat n, sigmaMax A ≤ 1 ∧
      lin n A (clip B (.inr j) (lin n M x)) = clip B (.inr j) x := by
    by_cases hy : clip B (.inr j) (lin n M x) = 0
    · have ht : clip B (.inr j) x = 0 := norm_le_zero_iff.mp (by simpa [hy] using hF j)
      exact ⟨0,by simp [sigmaMax],by simp [ht]⟩
    obtain ⟨A,ha,hv⟩ := rank_one_feedback (clip B (.inr j) x) _ hy
    exact ⟨A,hv.trans_le ((div_le_one (norm_pos_iff.mpr hy)).mpr (hF j)),ha⟩
  choose C hc he using hf
  let A : Label B → Mat n := Sum.elim (fun i => z i • 1) C
  have hn : ∀ b, sigmaMax (A b) ≤ 1 := by
    rintro (i|j)
    · simpa [A,sigmaMax,norm_smul,norm_id] using hz i
    exact hc j
  obtain ⟨D,hd,hdx⟩ := assemble B A hn (fun i => ⟨z i,rfl⟩)
  refine (robust_nonsingularity_iff B M).mpr h D hd (feedback_zero M D hx ?_)
  have hclip (b : Label B) : clip B b (lin n D (lin n M x)) = clip B b x := by
    rw [hdx]
    cases b with
    | inl i =>
      change clip B _ (lin n (z i • 1) _) = _
      rw [map_smul,map_one,_root_.smul_apply,one_apply_eq_self,map_smul,clip_clip,← hs]
    | inr j =>
      change clip B _ (lin n (C j) _) = _
      rw [he,clip_clip]
  ext i
  simpa [clip_apply] using congrArg (fun v : Vec n => v i) (hclip (B.block i))

end Blocks


section Separation

-- Carathéodory bounds the number of terms uniformly. Taking the finite
-- union over their possible counts avoids a nonemptiness assumption.
private theorem compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  let W (m : ℕ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hwc (m : ℕ) : IsCompact (W m) := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1))
    · exact (isClosed_Ici (a := (0 : Fin m → ℝ))).inter
        (isClosed_eq (show Continuous (fun w : Fin m → ℝ => ∑ i, w i) by fun_prop)
          continuous_const)
    rintro w ⟨hw,hs⟩
    exact ⟨hw,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw j)
      (Finset.mem_univ i)).trans_eq hs⟩
  let T (m : ℕ) := (fun p : (Fin m → ℝ) × (Fin m → E) => ∑ i, p.1 i • p.2 i) ''
    (W m ×ˢ {x | ∀ i, x i ∈ K})
  have ht (m : ℕ) : IsCompact (T m) :=
    ((hwc m).prod (isCompact_pi_infinite fun _ => hk)).image (by fun_prop)
  let d := Module.finrank ℝ E + 2
  suffices convexHull ℝ K = ⋃ i : Fin d, T i.val by
    rw [this]
    exact isCompact_iUnion fun i => ht i
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι < d :=
      Nat.lt_succ_of_le (hi.card_le_finrank_succ.trans
        (Nat.succ_le_succ (Submodule.finrank_le _)))
    let e := (Fintype.equivFin ι).symm
    refine ⟨⟨_,hcard⟩,⟨w ∘ e,z ∘ e⟩,⟨⟨fun i => (hw _).le,?_⟩,fun i =>
      hz (Set.mem_range_self _)⟩,?_⟩
    · exact (e.sum_comp w).trans hs
    exact (e.sum_comp (fun i => w i • z i)).trans he
  rintro ⟨i,⟨w,z⟩,⟨⟨hw,hs⟩,hz⟩,rfl⟩
  exact mem_convexHull_of_exists_fintype w z hw hs hz rfl

private def commSpace : Submodule ℂ (Mat n) where
  carrier := {P | ∀ A ∈ ΔSet B, Commute P A}
  zero_mem' := fun _ _ => Commute.zero_left _
  add_mem' := fun h g A ha => (h A ha).add_left (g A ha)
  smul_mem' := fun c _ h A ha => (h A ha).smul_left c

private def energy (P : Mat n) (x : Vec n) : ℝ := (inner ℂ x (lin n P x)).re

private theorem energy_smul (P : Mat n) (x : Vec n) (z : ℂ) :
    energy P (z • x) = ‖z‖ ^ 2 * energy P x := by
  unfold energy
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [mul_comm]

private def moment (x : Vec n) : commSpace B →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => energy P.val x - energy P.val (lin n M x)
      map_add' := by
        intro P Q
        simp only [Submodule.coe_add,energy,map_add,_root_.add_apply,inner_add_right,Complex.add_re]
        ring
      map_smul' := by
        intro r P
        change energy (r • P.val) x - energy (r • P.val) (lin n M x) = r * _
        rw [← Complex.coe_smul]
        simp only [energy,map_smul,_root_.smul_apply,inner_smul_right,Complex.mul_re,
          Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_sub] }

-- A balanced family is a finite collection of nonzero inputs whose aggregate
-- quadratic energy is unchanged for every test matrix in the commutant.
private def Balanced {ι : Type} [Fintype ι] (x : ι → Vec n) : Prop :=
  ∀ P ∈ commSpace B, ∑ i, (energy P (x i) - energy P (lin n M (x i))) = 0

private theorem separate_dual {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (q : X → E →L[ℝ] ℝ) (hc : Continuous q)
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X) (w : ι → ℝ),
      (∀ i, x i ∈ s) → (∀ i, 0 < w i) → (∀ P, ∑ i, w i * q (x i) P = 0) → False) :
    ∃ P : E, ∀ x ∈ s, 0 < q x P := by
  have hn : 0 ∉ convexHull ℝ (q '' s) := by
    intro hx
    obtain ⟨ι,fi,z,w,hz,_,hw,hsum,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have : Nonempty ι := by
      by_contra! hem
      simp at hsum
    choose y hy hyz using fun i => hz (Set.mem_range_self i)
    refine h y w hy hw fun P => ?_
    have ht := congrArg (fun f : E →L[ℝ] ℝ => f P) he
    simpa [hyz] using ht
  obtain ⟨f,t,ht,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (compact_hull (hs.image hc)).isClosed hn
  rw [map_zero] at ht
  let g := f.toLinearMap.comp (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := E) (F' := ℝ)).toLinearMap
  refine ⟨(Module.evalEquiv ℝ E).symm g, fun x hx => ?_⟩
  exact (ht.trans (hf _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩))).trans_eq
    (Module.apply_evalEquiv_symm_apply ℝ _ (q x).toLinearMap g).symm

private theorem separate_moments
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → Vec n),
      (∀ i, x i ≠ 0) → Balanced B M x → False) :
    ∃ P ∈ commSpace B, ∀ x : Vec n, x ≠ 0 → energy P (lin n M x) < energy P x := by
  have hcont : Continuous (moment B M) := by
    apply continuous_clm_apply.mpr
    intro P
    change Continuous fun x => energy P.val x - energy P.val (lin n M x)
    unfold energy
    fun_prop
  obtain ⟨P,hP⟩ := separate_dual (isCompact_sphere (0 : Vec n) 1) (moment B M) hcont (by
    intro ι fi hi y w hy hw he
    let x (i : ι) := (↑√(w i) : ℂ) • y i
    refine h x (fun i => smul_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (hw i)).ne') ?_) ?_
    · have : ‖y i‖ = 1 := by simpa using hy i
      exact norm_ne_zero_iff.mp (by rw [this]; norm_num)
    intro P hp
    have ht : ∑ i, w i * (energy P (y i) - energy P (lin n M (y i))) = 0 := he ⟨P,hp⟩
    simpa only [x,map_smul,energy_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (hw _).le,mul_sub] using ht)
  refine ⟨P.val,P.property,fun x hx => ?_⟩
  let c := (↑‖x‖ : ℂ)⁻¹
  have hy : c • x ∈ Metric.sphere (0 : Vec n) 1 := by
    simp [c,norm_smul,hx]
  have hpos := hP _ hy
  change 0 < energy P.val (c • x) - energy P.val (lin n M (c • x)) at hpos
  rw [map_smul,energy_smul,energy_smul,← mul_sub] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))

end Separation


section Lyapunov

private theorem star_commSpace {P : Mat n} (hp : P ∈ commSpace B) :
    star P ∈ commSpace B := by
  intro A ha
  have h : star A ∈ ΔSet B := by
    constructor
    · intro b
      exact show star A * B.proj b = B.proj b * star A by
        simpa only [star_mul,proj_star] using congrArg star (ha.1 b).eq.symm
    intro i
    obtain ⟨z,hz⟩ := ha.2 i
    refine ⟨star z,?_⟩
    simpa only [star_mul,proj_star,star_smul] using
      congrArg star ((ha.1 (.inl i)).eq.trans hz)
  exact show star P * A = A * star P by
    simpa only [star_mul,star_star] using congrArg star (hp _ h).eq.symm

private theorem energy_hermitian (P : Mat n) (x : Vec n) :
    energy (P + star P) x = energy P x + energy P x := by
  unfold energy
  rw [map_add,_root_.add_apply,inner_add_right,map_star,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,Complex.add_re]
  exact congrArg (_ + ·) (inner_re_symm (𝕜 := ℂ) (lin n P x) x)

private theorem power_lt (h : mu B M < 1) : ∃ k : ℕ, ‖M ^ k‖ < 1 := by
  have hn : spectralRadius ℂ M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top
    (spectralRadius_le_nnNorm (𝕜 := ℂ) M)
  have hr : spectralRadius ℂ M < 1 := by
    have he := ENNReal.ofReal_lt_one.mpr ((spectralRadius_le_mu B M).trans_lt h)
    rwa [ENNReal.ofReal_toReal hn] at he
  have hl := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M
  obtain ⟨k,hk⟩ := (hl.eventually_lt_const hr).exists
  refine ⟨k,lt_of_not_ge fun hge => ?_⟩
  exact (ENNReal.ofReal_lt_one.mp hk).not_ge (Real.one_le_rpow hge (by positivity))

-- The separator is positive because the dynamics decay along a subsequence.
-- This permits separation from zero, without adding semidefinite slack variables.
private theorem energy_positive (h : mu B M < 1) (P : Mat n)
    (hp : ∀ x : Vec n, x ≠ 0 → energy P (lin n M x) < energy P x) :
    ∀ x : Vec n, x ≠ 0 → 0 < energy P x := by
  obtain ⟨k,hk⟩ := power_lt B M h
  have hle (x : Vec n) (i : ℕ) : energy P (lin n (M ^ i) x) ≤ energy P x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp]
      by_cases he : lin n (M ^ i) x = 0
      · simpa only [he,map_zero] using ih
      exact (hp _ he).le.trans ih
  have hn (x : Vec n) : 0 ≤ energy P x := by
    have hc : Continuous (fun A : Vec n →L[ℂ] Vec n => energy P (A x)) := by
      unfold energy
      fun_prop
    have ht := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖lin n (M ^ k)‖ < 1 from hk))
    have h0 := le_of_tendsto ht (b := energy P x) (Eventually.of_forall fun i => by
      simpa only [Function.comp_apply,pow_mul,map_pow] using hle x (k*i))
    simpa [energy] using h0
  exact fun x hx => (hn _).trans_lt (hp x hx)

open scoped MatrixOrder ComplexOrder

private theorem posDef_of_energy {P : Mat n} (h : IsSelfAdjoint P)
    (hp : ∀ x : Vec n, x ≠ 0 → 0 < energy P x) : P.PosDef := by
  have hh := isHermitian_iff_isSelfAdjoint.mpr h
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hh,fun x hx => RCLike.pos_iff.mpr
    ⟨?_,hh.im_star_dotProduct_mulVec_self x⟩⟩
  have hv := hp (WithLp.toLp 2 x) (by simpa)
  rw [energy, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hv
  exact hv

private theorem energy_factor (D : Mat n) (x : Vec n) :
    energy (star D * D) x = ‖lin n D x‖ ^ 2 := by
  rw [energy,map_mul,map_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((↑‖lin n D x‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

private theorem contracting_similarity (D : Mat n) (hu : IsUnit D)
    (h : ∀ x : Vec n, x ≠ 0 → ‖lin n D (lin n M x)‖ ^ 2 < ‖lin n D x‖ ^ 2) :
    sigmaMax (D * M * D⁻¹) < 1 := by
  by_cases hn : n = 0
  · subst n
    have he : D * M * D⁻¹ = 0 := Subsingleton.elim _ _
    rw [he,sigmaMax,norm_zero]
    exact zero_lt_one
  have : NeZero n := ⟨hn⟩
  obtain ⟨x,hx,he⟩ := norm_attained (D * M * D⁻¹)
  have hi : lin n D (lin n D⁻¹ x) = x := by
    change (lin n D * lin n D⁻¹) x = _
    rw [← map_mul,D.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hu),map_one,one_apply_eq_self]
  have hz : lin n D⁻¹ x ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hi
    simp [← hi] at hx
  have ht := h _ hz
  rw [hi,hx] at ht
  rw [← he,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ht

private theorem strict_scaling (h : mu B M < 1) {P : Mat n} (hc : P ∈ commSpace B)
    (hp : ∀ x : Vec n, x ≠ 0 → energy P (lin n M x) < energy P x) :
    ∃ D ∈ CommutantScalings B, sigmaMax (D * M * D⁻¹) < 1 := by
  let Q := P + star P
  have hq : Q ∈ commSpace B := (commSpace B).add_mem hc (star_commSpace B hc)
  have hs : IsSelfAdjoint Q := by simp [Q,IsSelfAdjoint,add_comm]
  have hd (x : Vec n) (hx : x ≠ 0) : energy Q (lin n M x) < energy Q x := by
    rw [show Q = P + star P from rfl,energy_hermitian,energy_hermitian]
    exact add_lt_add (hp x hx) (hp x hx)
  have hpd := posDef_of_energy hs (energy_positive B M h Q hd)
  have hnn : 0 ≤ Q := hpd.posSemidef.nonneg
  let D := CFC.sqrt Q
  have hu : IsUnit D := (CFC.isUnit_sqrt_iff Q hnn).mpr hpd.isUnit
  have hdq : star D * D = Q := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)).star_eq,CFC.sqrt_mul_sqrt_self Q hnn]
  refine ⟨D,⟨hu,fun A ha => ?_⟩,contracting_similarity M D hu fun x hx => ?_⟩
  · unfold D
    rw [CFC.sqrt_eq_cfc]
    exact (hq A ha).cfc_nnreal _
  rw [← energy_factor,← energy_factor,hdq]
  exact hd x hx

end Lyapunov

section FullBlocks

private def gap (j : Fin B.F) (x : Vec n) :=
  ‖clip B (.inr j) x‖ ^ 2 - ‖clip B (.inr j) (lin n M x)‖ ^ 2

private theorem gap_smul (j : Fin B.F) (x : Vec n) (c : ℂ) :
    gap B M j (c • x) = ‖c‖ ^ 2 * gap B M j x := by
  simp only [gap,map_smul,norm_smul,mul_pow,mul_sub]

private theorem proj_energy (b : Label B) (x : Vec n) :
    energy (B.proj b) x = ‖clip B b x‖ ^ 2 := by
  simpa [proj_star,proj_mul,clip] using energy_factor (B.proj b) x

private theorem gap_sum {ι : Type} [Fintype ι] {x : ι → Vec n}
    (h : Balanced B M x) (j : Fin B.F) : ∑ i, gap B M j (x i) = 0 := by
  simpa only [gap,proj_energy] using h (B.proj (.inr j)) (fun _ ha => (ha.1 _).symm)

-- For at most three real linear tests on the traceless Hermitian 2-by-2
-- matrices, a nonzero direction makes all tests nonpositive. Use either
-- a kernel vector or the preimage of the strictly negative constant vector.
private theorem descent_direction {m : ℕ} (hm : m ≤ 3) (a : Fin m → ℝ) (b : Fin m → ℂ) :
    ∃ t : ℝ, ∃ z : ℂ, (t,z) ≠ (0,0) ∧ ∀ j, t * a j + 2 * (z * b j).re ≤ 0 := by
  let L : (ℝ × ℂ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v j => v.1 * a j + 2 * (v.2 * b j).re
      map_add' := by
        intro x y
        funext j
        simp [add_mul]
        ring
      map_smul' := by
        intro r x
        funext j
        simp [Complex.real_smul,mul_assoc]
        ring }
  by_cases hi : Function.Injective L
  · have hd := LinearMap.finrank_le_finrank_of_injective hi
    have hdim : Module.finrank ℝ (ℝ × ℂ) = 3 := by simp [Module.finrank_prod]
    have hcod : Module.finrank ℝ (Fin m → ℝ) = m := by simp
    rw [hdim,hcod] at hd
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim.trans ((le_antisymm hd hm).trans hcod.symm))).mp hi
    obtain ⟨v,hv⟩ := hs (fun _ => -1)
    refine ⟨v.1,v.2,?_,fun j => (congrFun hv j).trans_le (by norm_num)⟩
    intro he
    have hz : v = 0 := he
    have h0 := congrFun hv ⟨0,by omega⟩
    simp [hz] at h0
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hi
  have h0 : L (u-v) = 0 := by rw [map_sub,he,sub_self]
  exact ⟨(u-v).1,(u-v).2,sub_ne_zero.mpr hne,fun j => (congrFun h0 j).le⟩

-- Factor the rank-one positive matrix with diagonal r ± t and off-diagonal z.
private theorem two_coefficients (t : ℝ) (z : ℂ) (hne : (t,z) ≠ (0,0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ a b : ℂ,
      ‖a‖ ^ 2 = r + t ∧ ‖b‖ ^ 2 = r - t ∧ star a * b = z := by
  let r := √(t ^ 2 + ‖z‖ ^ 2)
  have he : r ^ 2 = t ^ 2 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by
    by_cases h : t = 0
    · have hz : z ≠ 0 := fun e => hne (by rw [h,e])
      positivity
    positivity)
  have ht : |t| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by
    rw [sq_abs,he]; exact le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  refine ⟨r,hr,?_⟩
  rcases (show 0 ≤ r + t by linarith).eq_or_lt with h | h
  · have hz : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    refine ⟨0,↑√(r-t),by simp [← h],?_,by simp [hz]⟩
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (sub_nonneg.mpr hu)]
  let a := (↑√(r+t) : ℂ)
  have ha : ‖a‖ ^ 2 = r + t := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h.le]
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'
  refine ⟨a,z/a,ha,?_,?_⟩
  · rw [norm_div,div_pow,ha,div_eq_iff h.ne']
    nlinarith
  rw [show star a = a by simp [a],mul_div_cancel₀ _ ha0]

private theorem norm_combo (x y : Vec n) (a b : ℂ) :
    ‖a • x + b • y‖ ^ 2 = ‖a‖ ^ 2 * ‖x‖ ^ 2 + ‖b‖ ^ 2 * ‖y‖ ^ 2 +
      2 * (star a * b * inner ℂ x y).re := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,← mul_assoc,norm_smul,
    norm_smul,mul_pow,mul_pow,add_right_comm]
  rfl

private theorem combine_gaps (hm : B.F ≤ 3) (x y : Vec n) (hx : x ≠ 0) :
    ∃ u : Vec n, u ≠ 0 ∧ ∀ j, gap B M j u ≤ gap B M j x + gap B M j y := by
  by_cases hdep : ∃ c : ℂ, y = c • x
  · obtain ⟨c,rfl⟩ := hdep
    have hp : 0 < 1 + ‖c‖ ^ 2 := by positivity
    refine ⟨(↑√(1 + ‖c‖ ^ 2) : ℂ) • x,
      smul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') hx,fun j => ?_⟩
    rw [gap_smul,gap_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp.le]
    exact le_of_eq (by ring)
  let v (j : Fin B.F) (x : Vec n) := clip B (.inr j) x
  let c (j : Fin B.F) := inner ℂ (v j x) (v j y) -
    inner ℂ (v j (lin n M x)) (v j (lin n M y))
  obtain ⟨t,z,hne,hdir⟩ := descent_direction hm (fun j => gap B M j x - gap B M j y) c
  obtain ⟨r,hr,a,b,ha,hb,hz⟩ := two_coefficients t z hne
  have hu : a • x + b • y ≠ 0 := by
    intro he
    by_cases h : b = 0
    · have h0 : a = 0 := (smul_eq_zero.mp (by simpa [h] using he)).resolve_right hx
      rw [h0,norm_zero] at ha
      rw [h,norm_zero] at hb
      linarith
    exact hdep ⟨b⁻¹ * -a, by
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ h]⟩
  have hbound (j) : gap B M j (a • x + b • y) ≤ r * (gap B M j x + gap B M j y) := by
    have hj := hdir j
    simp only [gap,map_add,map_smul,norm_combo,ha,hb,hz] at hj ⊢
    simp only [c,v,mul_sub,Complex.sub_re] at hj
    linarith only [hj]
  let d := (↑√r : ℂ)⁻¹
  refine ⟨d • (a • x + b • y),smul_ne_zero (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')) hu,fun j => ?_⟩
  rw [gap_smul,show ‖d‖ ^ 2 = r⁻¹ by
    rw [norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr.le]]
  exact (inv_mul_le_iff₀ hr).mpr (hbound j)

private theorem full_impossible (h : mu B M < 1) (hs : B.S = 0) (hf : B.F ≤ 3)
    {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → Vec n) (hx : ∀ i, x i ≠ 0)
    (hb : Balanced B M x) : False := by
  classical
  have aux (s : Finset ι) (h : s.Nonempty) :
      ∃ u : Vec n, u ≠ 0 ∧ ∀ j, gap B M j u ≤ ∑ i ∈ s, gap B M j (x i) := by
    induction s using Finset.induction_on with
    | empty => simp at h
    | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | he
      · exact ⟨x a,hx a,by simp⟩
      obtain ⟨v,_,hv'⟩ := ih he
      obtain ⟨u,hu,hu'⟩ := combine_gaps B M hf (x a) v (hx a)
      refine ⟨u,hu,fun j => ?_⟩
      rw [Finset.sum_insert ha]
      exact (hu' j).trans (add_le_add le_rfl (hv' j))
  obtain ⟨u,hu,hl⟩ := aux Finset.univ Finset.univ_nonempty
  refine no_feedback B M h u hu (fun i => by have := i.isLt; omega) fun j => ?_
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (sub_nonpos.mp ((hl j).trans_eq (gap_sum B M hb j)))

end FullBlocks


section Isometry

open Module.End
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

private theorem isometry_of_gram {κ : Type} [Fintype κ] (v w : κ → E)
    (h : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ i, U (v i) = w i := by
  classical
  let A (u : κ → E) : (κ → ℂ) →ₗ[ℂ] E :=
    { toFun := fun c => ∑ i, c i • u i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have hn (c) : ‖A w c‖ = ‖A v c‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change RCLike.re (inner ℂ (∑ i, c i • w i) (∑ i, c i • w i)) =
      RCLike.re (inner ℂ (∑ i, c i • v i) (∑ i, c i • v i))
    simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,h]
  obtain ⟨G,hG⟩ := (A v).rangeRestrict.exists_rightInverse_of_surjective
    (A v).range_rangeRestrict
  have hg (x : (A v).range) : A v (G x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hG x)
  let L : (A v).range →ₗᵢ[ℂ] E :=
    { toLinearMap := (A w).comp G
      norm_map' := fun x => (hn _).trans (congrArg norm (hg x)) }
  have he (c) : L.extend (A v c) = A w c := by
    let x := (A v).rangeRestrict c
    change L.extend x.val = _
    rw [LinearIsometry.extend_apply]
    change A w (G x) = A w c
    apply sub_eq_zero.mp
    rw [← map_sub,← norm_eq_zero,hn,map_sub,hg]
    change ‖A v c - A v c‖ = 0
    rw [sub_self,norm_zero]
  refine ⟨L.extend,fun i => ?_⟩
  simpa [A,Pi.single_apply] using he (Pi.single i 1)

omit [FiniteDimensional ℂ E] in
private theorem phase_coord (U : E →ₗᵢ[ℂ] E) {u : E} {z : ℂ}
    (hu : U u = z • u) (x : E) :
    inner ℂ u (U x) = z * inner ℂ u x := by
  by_cases h : u = 0
  · simp [h]
  have h1 := U.inner_map_map u u
  rw [hu,inner_smul_left,inner_smul_right,← mul_assoc] at h1
  have hz := mul_right_cancel₀ (mt (inner_self_eq_zero (𝕜 := ℂ)).mp h)
    (h1.trans (one_mul _).symm)
  have h2 := U.inner_map_map u x
  rw [hu,inner_smul_left] at h2
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hz)
    (by rw [← mul_assoc,hz,one_mul,h2])

private theorem isometry_complete (U : E →ₗᵢ[ℂ] E) :
    (⨆ z : ℂ, eigenspace U.toLinearMap z)ᗮ = ⊥ := by
  let T := U.toLinearMap
  let W := (⨆ z : ℂ, eigenspace T z)ᗮ
  have hi : ∀ ⦃v⦄, v ∈ W → T v ∈ W := by
    intro v hv
    unfold W at hv ⊢
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    refine (Submodule.mem_iInf _).mpr fun z => ?_
    intro u hu
    have h0 : inner ℂ u v = 0 := ((Submodule.mem_iInf _).mp hv z) u hu
    exact (phase_coord U (mem_eigenspace_iff.mp hu) v).trans (by rw [h0,mul_zero])
  change W = ⊥
  by_contra hw
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (T.restrict hi)
  obtain ⟨v,hv,hne⟩ := hz.exists_hasEigenvector
  have hmem : v.val ∈ eigenspace T z :=
    mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hv))
  exact hne (Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp (v.property v.val
    ((le_iSup (eigenspace T) z) hmem))))

-- A unitary change of the sample coordinates diagonalizes an isometry.
private theorem isometry_basis (U : E →ₗᵢ[ℂ] E) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i,
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, b.repr (U x) i = z * b.repr x i := by
  classical
  let T := U.toLinearMap
  have ho : OrthogonalFamily ℂ (fun z : Eigenvalues T => eigenspace T z)
      (fun z => (eigenspace T z).subtypeₗᵢ) := by
    rintro z w hzw ⟨x,hx⟩ ⟨y,hy⟩
    have he := phase_coord U (mem_eigenspace_iff.mp hx) y
    rw [show U y = (w : ℂ) • y from mem_eigenspace_iff.mp hy,inner_smul_right] at he
    exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h => hzw (Subtype.ext h.symm))
  have hd : DirectSum.IsInternal (fun z : Eigenvalues T => eigenspace T z) := by
    apply ho.isInternal_iff.mpr
    change (⨆ z : {z // eigenspace T z ≠ ⊥}, eigenspace T z.val)ᗮ = ⊥
    rw [iSup_ne_bot_subtype]
    exact isometry_complete U
  let b := hd.subordinateOrthonormalBasis rfl ho
  refine ⟨b,fun i => ?_⟩
  let z := hd.subordinateOrthonormalBasisIndex rfl i ho
  have hb : U (b i) = (z : ℂ) • b i :=
    mem_eigenspace_iff.mp (hd.subordinateOrthonormalBasis_subordinate rfl i ho)
  refine ⟨z.val,?_,fun x => ?_⟩
  · have hn := U.norm_map (b i)
    rw [hb,norm_smul,b.orthonormal.1 i,mul_one] at hn
    exact hn
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  exact phase_coord U hb x

end Isometry


section ScalarBlock

-- On a repeated block the commutant contains every matrix supported on the block.
private theorem scalar_test (s : Fin B.S) (P : Mat n) :
    B.proj (.inl s) * P * B.proj (.inl s) ∈ commSpace B := by
  intro A ha
  obtain ⟨z,hz⟩ := ha.2 s
  have hz' := (ha.1 (.inl s)).eq.trans hz
  show B.proj (.inl s) * P * B.proj (.inl s) * A = A * (B.proj (.inl s) * P * B.proj (.inl s))
  rw [Matrix.mul_assoc _ _ A,hz,Matrix.mul_smul,← Matrix.mul_assoc A,
    ← Matrix.mul_assoc A,hz',Matrix.smul_mul,Matrix.smul_mul]

private theorem single_energy (b : Label B) (i k : Fin n) (z : ℂ) (x : Vec n) :
    energy (B.proj b * single i k z * B.proj b) x =
      (z * (clip B b x k * star (clip B b x i))).re := by
  have hh : lin n (B.proj b) = ContinuousLinearMap.adjoint (lin n (B.proj b)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint,← map_star,proj_star]
  rw [energy,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  nth_rw 1 [hh]
  rw [ContinuousLinearMap.adjoint_inner_right]
  change (inner ℂ (clip B b x) (lin n (single i k z) (clip B b x))).re = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [lin,ofLp_toEuclideanCLM,single_mulVec,dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [mul_assoc]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  simp

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def sampleRow (x : ι → Vec n) (i : Fin n) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j => x j i)

private theorem scalar_gram (s : Fin B.S) {x : ι → Vec n} (h : Balanced B M x)
    (i k : Fin n) :
    inner ℂ (sampleRow (fun j => clip B (.inl s) (lin n M (x j))) i)
      (sampleRow (fun j => clip B (.inl s) (lin n M (x j))) k) =
    inner ℂ (sampleRow (fun j => clip B (.inl s) (x j)) i)
      (sampleRow (fun j => clip B (.inl s) (x j)) k) := by
  let X := sampleRow (fun j => clip B (.inl s) (x j))
  let Y := sampleRow (fun j => clip B (.inl s) (lin n M (x j)))
  have he (z : ℂ) :
      (z * inner ℂ (Y i) (Y k)).re = (z * inner ℂ (X i) (X k)).re := by
    have ht := h _ (scalar_test B s (single i k z))
    rw [Finset.sum_sub_distrib,sub_eq_zero] at ht
    simp only [single_energy] at ht
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.mul_sum,
      Complex.re_sum,Pi.star_apply]
    exact ht.symm
  apply Complex.ext
  · simpa only [one_mul] using he 1
  simpa only [Complex.I_mul_re,neg_inj] using he Complex.I

private def mix (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι)) (x : ι → Vec n)
    (k : κ) : Vec n := ∑ j, star (b k j) • x j

private theorem mix_apply (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι))
    (x : ι → Vec n) (k : κ) (i : Fin n) :
    mix b x k i = b.repr (sampleRow x i) k := by
  rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.inner_eq_star_dotProduct]
  simp [mix,sampleRow,WithLp.ofLp_sum,dotProduct,mul_comm]

private theorem map_mix (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι))
    (x : ι → Vec n) (k : κ) (A : Vec n →L[ℂ] Vec n) :
    A (mix b x k) = mix b (fun j => A (x j)) k := by
  simp only [mix,map_sum,map_smul]

private theorem mix_norm (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι))
    (x : ι → Vec n) : ∑ k, ‖mix b x k‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,mix_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← EuclideanSpace.norm_sq_eq,b.repr.norm_map,EuclideanSpace.norm_sq_eq]
  rfl

private theorem mix_gaps (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι))
    {x : ι → Vec n} (h : Balanced B M x) (j : Fin B.F) :
    ∑ k, gap B M j (mix b x k) = 0 := by
  rw [← gap_sum B M h j]
  simp only [gap,map_mix,Finset.sum_sub_distrib,mix_norm]

-- After changing sample coordinates each nonzero sample has one phase on
-- the entire repeated block. The sole remaining full-block gap sums to zero.
private theorem scalar_impossible (h : mu B M < 1) (hs : B.S = 1) (hf : B.F ≤ 1)
    [Nonempty ι] (x : ι → Vec n) (hx : ∀ i, x i ≠ 0) (hb : Balanced B M x) : False := by
  let s : Fin B.S := ⟨0,by omega⟩
  let X := sampleRow (fun j => clip B (.inl s) (x j))
  let Y := sampleRow (fun j => clip B (.inl s) (lin n M (x j)))
  obtain ⟨U,hU⟩ := isometry_of_gram Y X (scalar_gram B M s hb)
  obtain ⟨b,hb'⟩ := isometry_basis U
  have hphase (k) (i : Fin B.S) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      clip B (.inl i) (mix b x k) = z • clip B (.inl i) (lin n M (mix b x k)) := by
    have hi : i = s := Fin.ext (by omega)
    subst i
    obtain ⟨z,hz,he⟩ := hb' k
    refine ⟨z,hz.le,?_⟩
    rw [map_mix,map_mix,map_mix]
    ext j
    simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,mix_apply]
    exact (congrArg (fun v => b.repr v k) (hU j).symm).trans (he (Y j))
  have hex : ∃ k, mix b x k ≠ 0 := by
    by_contra! hn
    have hp : 0 < ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_pos (fun j _ => pow_pos (norm_pos_iff.mpr (hx j)) _) Finset.univ_nonempty
    rw [← mix_norm b x] at hp
    simp [hn] at hp
  obtain ⟨k,hk⟩ := hex
  by_cases h0 : B.F = 0
  · exact no_feedback B M h _ hk (hphase k) (fun j => by have := j.isLt; omega)
  let j : Fin B.F := ⟨0,by omega⟩
  have hpos (l) (hl : mix b x l ≠ 0) : 0 < gap B M j (mix b x l) := by
    by_contra! hle
    refine no_feedback B M h _ hl (hphase l) fun i => ?_
    have hi : i = j := Fin.ext (by omega)
    subst i
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonpos.mp hle)
  have hnn (l) : 0 ≤ gap B M j (mix b x l) := by
    by_cases hl : mix b x l = 0
    · simp [hl,gap]
    exact (hpos l hl).le
  exact (mix_gaps B M b hb j).not_gt (Finset.sum_pos' (fun l _ => hnn l)
    ⟨k,Finset.mem_univ _,hpos k hk⟩)

end ScalarBlock


/-- For at most three full blocks or one repeated scalar and at most one
full block, strict robust nonsingularity yields a strict contraction
in a commutant metric. -/
theorem exists_strict_scaling (hsize : 2 * B.S + B.F ≤ 3) (h : mu B M < 1) :
    ∃ D ∈ CommutantScalings B, sigmaMax (D * M * D⁻¹) < 1 := by
  obtain ⟨P,hP,hdec⟩ := separate_moments B M (by
    intro ι fi hi x hx hb
    by_cases hs : B.S = 0
    · exact full_impossible B M h hs (by omega) x hx hb
    exact scalar_impossible B M h (by omega) (by omega) x hx hb)
  exact strict_scaling B M h hP hdec

private theorem normalize_mu {r : ℝ} (hr : mu B M < r) :
    mu B ((↑r : ℂ)⁻¹ • M) < 1 := by
  have hp := (mu_nonneg B M).trans_lt hr
  apply (robust_nonsingularity_iff _ _).mp
  intro A ha he
  let C := (↑r : ℂ)⁻¹ • A
  have hc : C ∈ destabilizers B M := by
    refine ⟨(ΔSet B).smul_mem _ ha.1,?_⟩
    rwa [show C = (↑r : ℂ)⁻¹ • A from rfl,Matrix.mul_smul,← Matrix.smul_mul]
  have hl : sigmaMax C ≤ r⁻¹ := by
    rw [sigmaMax,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_right (inv_pos.mpr hp).le ha.2
  exact hr.not_ge ((inv_inv r).symm.le.trans
    ((inv_anti₀ (destabilizer_pos B M hc) hl).trans (inv_sigmaMax_le_mu B M hc)))

/-- Packard–Doyle exactness for complex uncertainty with `2 S + F ≤ 3`.
The infimum need not be attained by an invertible scaling. -/
theorem mu_eq_scalingBound (hsize : 2 * B.S + B.F ≤ 3) :
    mu B M = scalingBound B M := by
  refine le_antisymm (mu_le_scalingBound B M) ?_
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hp := (mu_nonneg B M).trans_lt hr
  obtain ⟨D,hd,hlt⟩ := exists_strict_scaling B _ hsize (normalize_mu B M hr)
  rw [Matrix.mul_smul,Matrix.smul_mul,sigmaMax,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,inv_mul_lt_iff₀ hp,mul_one] at hlt
  exact (scalingBound_le B M hd).trans hlt.le

end

end ControlPaperLib.RobustAndAdaptive

