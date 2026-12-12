import ControlPaperLib.CertificateCheckers.MatrixCertificates
import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Stability.LyapunovAndISS
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Krawczyk enclosures and exponential stability

The real set retains one common matrix in each affine image. The executable
box uses outward interval operations over the rationals. Strict inclusion of
even the real set suffices: differences of opposite corners give a uniform
contraction after rescaling by the side lengths. The base point need not be
the midpoint. A common quadratic Lyapunov function is checked at the vertices.

Reference: S. M. Rump, Verification methods: rigorous results using
floating-point arithmetic, Acta Numerica 19 (2010), 287–449.
-/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open Matrix Set ControlPaperLib.Foundations
open scoped NNReal Topology

variable {n : ℕ}

local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "QMat" => Matrix (Fin n) (Fin n) ℚ

/-- Independent rational intervals for all entries of a square matrix. -/
abbrev RatIntervalMatrix (n : ℕ) := Fin n → Fin n → RatInterval

def RatIntervalMatrix.mem (J : RatIntervalMatrix n) (A : Mat) : Prop :=
  ∀ i j, (J i j).mem (A i j)

/-- The closed real box associated to the rational endpoints. -/
def RatBox.carrier (X : RatBox n) : Set (Vec) := {x | X.mem x}

private theorem box_eq (X : RatBox n) :
    X.carrier = Icc (fun i => ((X i).lo : ℝ)) (fun i => ((X i).hi : ℝ)) := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem RatBox.mem_interior_iff {X : RatBox n} {x : Vec} :
    x ∈ interior X.carrier ↔ ∀ i, ((X i).lo : ℝ) < x i ∧ x i < ((X i).hi : ℝ) := by
  have he : X.carrier = univ.pi (fun i => Icc ((X i).lo : ℝ) ((X i).hi : ℝ)) := by
    ext y
    simp only [RatBox.carrier, RatBox.mem, RatInterval.mem, mem_pi, mem_univ,
      true_implies, mem_Icc, mem_ofPred_eq]
  rw [he, interior_pi_set finite_univ]
  simp [mem_pi]

private theorem compact_box (X : RatBox n) : IsCompact X.carrier := by
  rw [box_eq]
  exact isCompact_Icc

/-- A pointwise Fréchet derivative within the box suffices, in particular for
a continuously differentiable field. No differentiability outside is needed. -/
def IsJacobianEnclosure (f : (Vec) → (Vec)) (X : RatBox n) (J : RatIntervalMatrix n) : Prop :=
  ∀ x ∈ X.carrier, ∃ A : Mat, J.mem A ∧
    HasFDerivWithinAt f A.mulVecLin.toContinuousLinearMap X.carrier x

/-- Direct entry point for C¹ fields and bounds on the standard-coordinate
matrix of the derivative within the closed box. -/
theorem IsJacobianEnclosure.of_contDiffOn {f : (Vec) → (Vec)} {X : RatBox n}
    {J : RatIntervalMatrix n} (hf : ContDiffOn ℝ 1 f X.carrier)
    (h : ∀ x ∈ X.carrier, J.mem (LinearMap.toMatrix' (fderivWithin ℝ f X.carrier x).toLinearMap)) :
    IsJacobianEnclosure f X J := by
  intro x hx
  refine ⟨_, h x hx, ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  exact (hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt

/-- Each component can have a different mean-value point. Selecting whole
rows preserves membership in the interval matrix. -/
theorem IsJacobianEnclosure.secant {f : (Vec) → (Vec)} {X : RatBox n}
    {J : RatIntervalMatrix n} (h : IsJacobianEnclosure f X J)
    {x y : Vec} (hx : X.mem x) (hy : X.mem y) :
    ∃ A : Mat, J.mem A ∧ f x - f y = A *ᵥ (x - y) := by
  have hc : Convex ℝ X.carrier := by rw [box_eq]; exact convex_Icc _ _
  choose! D hD hd using h
  have hrow (i : Fin n) : ∃ z ∈ X.carrier, f x i - f y i = (D z *ᵥ (x - y)) i := by
    obtain ⟨z, hz, he⟩ := domain_mvt (f := fun t => f t i)
      (f' := fun t => (ContinuousLinearMap.proj i).comp (D t).mulVecLin.toContinuousLinearMap)
      (fun t ht => (ContinuousLinearMap.proj i : (Vec) →L[ℝ] ℝ).comp_hasFDerivWithinAt (hd t ht))
      hc hy hx
    exact ⟨z, hc.segment_subset hy hx hz, he⟩
  choose z hz he using hrow
  exact ⟨of (fun i => D (z i) i), fun i j => hD _ (hz i) i j, funext he⟩

/-- Exact set image, with the value of the field at the base point supplied separately. -/
def krawczykSet (X : RatBox n) (x₀ fx₀ : Vec) (R : Mat) (J : RatIntervalMatrix n) :
    Set (Vec) :=
  {z | ∃ A : Mat, J.mem A ∧ ∃ x ∈ X.carrier,
    z = x₀ - R *ᵥ fx₀ + (1 - R * A) *ᵥ (x - x₀)}

variable {X : RatBox n} {J : RatIntervalMatrix n} {f : (Fin n → ℝ) → Fin n → ℝ}
  {x₀ fx₀ x y : Fin n → ℝ} {R : Matrix (Fin n) (Fin n) ℝ}

private theorem newton_sub {A : Mat} (h : f x - f y = A *ᵥ (x - y)) :
    (x - R *ᵥ f x) - (y - R *ᵥ f y) = (1 - R * A) *ᵥ (x - y) := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h, mulVec_sub]
  abel

theorem newton_mem_krawczykSet (hJ : IsJacobianEnclosure f X J) (h₀ : X.mem x₀)
    (hx : X.mem x) (R : Mat) : x - R *ᵥ f x ∈ krawczykSet X x₀ (f x₀) R J := by
  obtain ⟨A, hA, he⟩ := hJ.secant hx h₀
  exact ⟨A, hA, x, hx, (sub_eq_iff_eq_add'.mp (newton_sub he))⟩

/-- Every zero belongs to the real Krawczyk image, for any preconditioner. -/
theorem zero_mem_krawczykSet (hJ : IsJacobianEnclosure f X J) (h₀ : X.mem x₀)
    (hx : X.mem x) (hz : f x = 0) (R : Mat) : x ∈ krawczykSet X x₀ (f x₀) R J := by
  simpa only [hz, mulVec_zero, sub_zero] using newton_mem_krawczykSet hJ h₀ hx R

private def intervalSum (v : RatBox n) : RatInterval :=
  ⟨∑ i, (v i).lo, ∑ i, (v i).hi, Finset.sum_le_sum fun i _ => (v i).valid⟩

private theorem mem_sum {v : RatBox n} {u : Vec} (h : ∀ i, (v i).mem (u i)) :
    (intervalSum v).mem (∑ i, u i) := by
  simp only [intervalSum, RatInterval.mem, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

/-- Rational interval evaluation of x₀ − R f(x₀) + (I − R J)(X − x₀). -/
def krawczykBox (X : RatBox n) (x₀ : Fin n → ℚ) (fx₀ : RatBox n)
    (R : QMat) (J : RatIntervalMatrix n) : RatBox n := fun i =>
  let b := (RatInterval.point (x₀ i)).sub (intervalSum fun j => (fx₀ j).scale (R i j))
  let E := fun j => (RatInterval.point ((1 : QMat) i j)).sub
    (intervalSum fun k => (J k j).scale (R i k))
  b.add (intervalSum fun j => (E j).mul ((X j).sub (RatInterval.point (x₀ j))))

/-- Executable strict inclusion in the open coordinate intervals. -/
def RatBox.strictlyContains (X Y : RatBox n) : Bool :=
  decide (∀ i, (X i).lo < (Y i).lo ∧ (Y i).hi < (X i).hi)

theorem RatBox.strictlyContains_sound {Y : RatBox n} (h : X.strictlyContains Y = true) :
    Y.carrier ⊆ interior X.carrier := by
  intro z hz
  apply RatBox.mem_interior_iff.mpr
  intro i
  have hi := of_decide_eq_true h i
  exact ⟨(Rat.cast_lt.mpr hi.1).trans_le (hz i).1, (hz i).2.trans_lt (Rat.cast_lt.mpr hi.2)⟩

variable {b : Fin n → ℚ} {F : RatBox n} {B : Matrix (Fin n) (Fin n) ℚ}

/-- The rational computation encloses all joint choices of base value,
Jacobian and point, even when the base value is known only by intervals. -/
theorem krawczykBox_sound (hF : F.mem fx₀) :
    krawczykSet X (fun i => ↑(b i)) fx₀ (ratMatReal B) J ⊆ (krawczykBox X b F B J).carrier := by
  rintro _ ⟨A, hA, z, hz, rfl⟩ i
  apply RatInterval.mem_add
  · exact RatInterval.mem_sub (RatInterval.mem_point _)
      (mem_sum fun j => RatInterval.mem_scale (B i j) (hF j))
  · apply mem_sum
    intro j
    apply RatInterval.mem_mul _ (RatInterval.mem_sub (hz j) (RatInterval.mem_point _))
    have h1 : (RatInterval.point ((1 : QMat) i j)).mem ((1 : Mat) i j) := by
      simpa only [ratMatReal_one] using
        (show (RatInterval.point ((1 : QMat) i j)).mem (ratMatReal 1 i j) from
          RatInterval.mem_point _)
    exact RatInterval.mem_sub h1 (mem_sum fun k => RatInterval.mem_scale (B i k) (hA k j))

theorem zero_mem_krawczykBox (hJ : IsJacobianEnclosure f X J)
    (h₀ : X.mem (fun i => ↑(b i))) (hF : F.mem (f (fun i => ↑(b i))))
    (hx : X.mem x) (hz : f x = 0) (B : QMat) : (krawczykBox X b F B J).mem x :=
  krawczykBox_sound hF (zero_mem_krawczykSet hJ h₀ hx hz (ratMatReal B))

private theorem compact_matrices (J : RatIntervalMatrix n) : IsCompact {A : Mat | J.mem A} := by
  let S := Icc (fun i j => ((J i j).lo : ℝ)) (fun i j => ((J i j).hi : ℝ))
  have he : {A : Mat | J.mem A} = of '' S := by
    ext A
    exact ⟨fun h => ⟨fun i j => A i j, ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩, rfl⟩,
      by rintro ⟨a, ha, rfl⟩ i j; exact ⟨ha.1 i j, ha.2 i j⟩⟩
  rw [he]
  exact (show IsCompact S from isCompact_Icc).image
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))

private theorem matrices_nonempty (J : RatIntervalMatrix n) : ∃ A : Mat, J.mem A :=
  ⟨of (fun i j => ↑(J i j).lo), fun i j => ⟨le_rfl, Rat.cast_le.mpr (J i j).valid⟩⟩

/-- Side lengths, used as weights for the maximum norm. -/
noncomputable def RatBox.width (X : RatBox n) (i : Fin n) : ℝ :=
  (X i).hi - ((X i).lo : ℝ)

/-- Two opposite corners for the same matrix cancel the entire translation,
so strict interior inclusion gives a strict row bound for any base point. -/
theorem krawczyk_row_bound (hK : krawczykSet X x₀ fx₀ R J ⊆ interior X.carrier)
    {A : Mat} (hA : J.mem A) (i : Fin n) :
    ∑ j, |(1 - R * A) i j| * X.width j < X.width i := by
  let E := 1 - R * A
  let u : Vec := fun j => if 0 ≤ E i j then ↑(X j).hi else ↑(X j).lo
  let v : Vec := fun j => if 0 ≤ E i j then ↑(X j).lo else ↑(X j).hi
  have hu : X.mem u := by
    intro j
    have h : ((X j).lo : ℝ) ≤ (X j).hi := Rat.cast_le.mpr (X j).valid
    dsimp [u]
    split
    exacts [⟨h, le_rfl⟩, ⟨le_rfl, h⟩]
  have hv : X.mem v := by
    intro j
    have h : ((X j).lo : ℝ) ≤ (X j).hi := Rat.cast_le.mpr (X j).valid
    dsimp [v]
    split
    exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]
  let g (z : Vec) := x₀ - R *ᵥ fx₀ + E *ᵥ (z - x₀)
  have hg (z : Vec) (hz : X.mem z) : g z ∈ interior X.carrier :=
    hK ⟨A, hA, z, hz, rfl⟩
  have hdiff : g u - g v = E *ᵥ (u - v) := by
    dsimp only [g]
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, sub_sub_sub_cancel_right]
  calc
    _ = (E *ᵥ (u - v)) i := by
      apply Finset.sum_congr rfl
      intro j _
      change |E i j| * X.width j = E i j * (u j - v j)
      by_cases h : 0 ≤ E i j
      · simp [u, v, h, abs_of_nonneg h, RatBox.width]
      · simp only [u, v, ite_eq_right h, abs_of_neg (lt_of_not_ge h), RatBox.width]
        ring
    _ = g u i - g v i := congrFun hdiff.symm i
    _ < X.width i := sub_lt_sub (RatBox.mem_interior_iff.mp (hg u hu) i).2
        (RatBox.mem_interior_iff.mp (hg v hv) i).1

/-- The row bounds are uniform on the compact matrix box. This also proves
that every width is positive, without assuming nondegeneracy a priori. -/
theorem krawczyk_contraction (hK : krawczykSet X x₀ fx₀ R J ⊆ interior X.carrier) :
    (∀ i, 0 < X.width i) ∧ ∃ k : ℝ≥0, k < 1 ∧ ∀ A : Mat, J.mem A →
      ∀ i, ∑ j, |(1 - R * A) i j| * X.width j ≤ (k : ℝ) * X.width i := by
  obtain ⟨C, hC⟩ := matrices_nonempty J
  have hw (i : Fin n) : 0 < X.width i :=
    lt_of_le_of_lt (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
      (sub_nonneg.mpr (Rat.cast_le.mpr (X j).valid))) (krawczyk_row_bound hK hC i)
  let d (A : Mat) := fun i => (∑ j, |(1 - R * A) i j| * X.width j) / X.width i
  have hc : Continuous d := by
    apply continuous_pi
    intro i
    exact (continuous_finsetSum _ fun j _ =>
      ((continuous_const.sub (continuous_const.matrix_mul continuous_id)).matrix_elem i j).abs.mul
        continuous_const).div_const _
  obtain ⟨A, hA, hm⟩ := (compact_matrices J).exists_isMaxOn ⟨C, hC⟩ hc.norm.continuousOn
  refine ⟨hw, ⟨‖d A‖, norm_nonneg _⟩, NNReal.coe_lt_coe.mp ?_, ?_⟩
  · apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d A i from div_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hw j).le) (hw i).le)]
    exact (div_lt_iff₀ (hw i)).mpr (by simpa only [one_mul] using krawczyk_row_bound hK hA i)
  · intro M hM i
    apply (div_le_iff₀ (hw i)).mp
    exact (le_abs_self (d M i)).trans ((norm_le_pi_norm (d M) i).trans
      (isMaxOn_iff.mp hm M hM))

private noncomputable def rescale (X : RatBox n) (v : Vec) : Vec :=
  fun i => v i / X.width i

private theorem weighted_bound {E : Mat} {k : ℝ≥0} (hw : ∀ i, 0 < X.width i)
    (hE : ∀ i, ∑ j, |E i j| * X.width j ≤ (k : ℝ) * X.width i) (v : Vec) :
    ‖rescale X (E *ᵥ v)‖ ≤ (k : ℝ) * ‖rescale X v‖ := by
  have hv (j : Fin n) : |v j| ≤ X.width j * ‖rescale X v‖ := by
    have h := norm_le_pi_norm (rescale X v) j
    rw [Real.norm_eq_abs, rescale, abs_div, abs_of_pos (hw j)] at h
    exact (div_le_iff₀ (hw j)).mp h |>.trans_eq (mul_comm _ _)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg k.coe_nonneg (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs, rescale, abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i)]
  calc
    _ ≤ ∑ j, |E i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |E i j| * X.width j * ‖rescale X v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_right_comm (k : ℝ)]
      exact mul_le_mul_of_nonneg_right (hE i) (norm_nonneg _)

/-- No singular preconditioner or singular interval member can pass the inclusion test. -/
theorem krawczyk_isUnit (hK : krawczykSet X x₀ fx₀ R J ⊆ interior X.carrier) :
    IsUnit R ∧ ∀ A : Mat, J.mem A → IsUnit A := by
  obtain ⟨hw, k, hk, hE⟩ := krawczyk_contraction hK
  have hinj (A : Mat) (hA : J.mem A) : IsUnit (R * A) := by
    apply mulVec_injective_iff_isUnit.mp
    intro u v he
    have h := weighted_bound hw (hE A hA) (u - v)
    rw [sub_mulVec, one_mulVec, mulVec_sub (R * A), he, sub_self, sub_zero] at h
    have hz : rescale X (u - v) = 0 := by
      by_contra hn
      exact (mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.mpr hk) (norm_pos_iff.mpr hn)).not_ge
        (by simpa using h)
    funext i
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (congrFun hz i)).resolve_right (hw i).ne')
  obtain ⟨A, hA⟩ := matrices_nonempty J
  exact ⟨isUnit_of_mul_isUnit_left (hinj A hA), fun M hM =>
    isUnit_of_mul_isUnit_right (hinj M hM)⟩

/-- Banach's fixed-point theorem on the closed box in width-scaled coordinates. -/
theorem krawczyk_existsUnique (hJ : IsJacobianEnclosure f X J) (h₀ : X.mem x₀)
    (hK : krawczykSet X x₀ (f x₀) R J ⊆ interior X.carrier) :
    ∃! z, X.mem z ∧ f z = 0 := by
  obtain ⟨hw, k, hk, hE⟩ := krawczyk_contraction hK
  let undo (z : Vec) := fun i => z i * X.width i
  have hleft (v : Vec) : undo (rescale X v) = v :=
    funext fun i => div_mul_cancel₀ _ (hw i).ne'
  have hright (v : Vec) : rescale X (undo v) = v :=
    funext fun i => mul_div_cancel_right₀ _ (hw i).ne'
  have hsub (u v : Vec) : rescale X u - rescale X v = rescale X (u - v) :=
    funext fun _ => (sub_div ..).symm
  let S := undo ⁻¹' X.carrier
  have hclosed : IsClosed S := (compact_box X).isClosed.preimage
    (continuous_pi fun i => (continuous_apply i).mul continuous_const)
  let : CompleteSpace S := hclosed.isComplete.completeSpace_coe
  let g : S → S := fun z => ⟨rescale X (undo z - R *ᵥ f (undo z)), by
    change undo (rescale X _) ∈ X.carrier
    rw [hleft]
    exact interior_subset (hK (newton_mem_krawczykSet hJ h₀ z.property R))⟩
  have hg : ContractingWith k g := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    obtain ⟨A, hA, he⟩ := hJ.secant (x := undo u) (y := undo v) u.property v.property
    change dist (rescale X (undo u - R *ᵥ f (undo u))) (rescale X (undo v - R *ᵥ f (undo v)))
      ≤ (k : ℝ) * dist (u : Vec) (v : Vec)
    rw [dist_eq_norm, dist_eq_norm, hsub, newton_sub he]
    simpa only [← hsub, hright] using weighted_bound hw (hE A hA) (undo u - undo v)
  have hs : rescale X x₀ ∈ S := by
    change undo (rescale X x₀) ∈ X.carrier
    rw [hleft]
    exact h₀
  obtain ⟨z, hz, _⟩ := hg.exists_fixedPoint ⟨_, hs⟩ (edist_ne_top _ _)
  have he : undo z - R *ᵥ f (undo z) = undo z := by
    have ht : rescale X (undo z - R *ᵥ f (undo z)) = z := congrArg Subtype.val hz
    exact (hleft _).symm.trans (congrArg undo ht)
  obtain ⟨hu, ha⟩ := krawczyk_isUnit hK
  have hzero := mulVec_injective_iff_isUnit.mpr hu ((sub_eq_self.mp he).trans (mulVec_zero R).symm)
  refine ⟨undo z, ⟨z.property, hzero⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  obtain ⟨A, hA, hsec⟩ := hJ.secant hy (show X.mem (undo z) from z.property)
  apply mulVec_injective_iff_isUnit.mpr (ha A hA)
  rw [mulVec_sub, hy0, hzero, sub_self] at hsec
  exact sub_eq_zero.mp hsec.symm

/-- A successful rational inclusion check proves existence and uniqueness. -/
theorem krawczykBox_existsUnique (hJ : IsJacobianEnclosure f X J)
    (h₀ : X.mem (fun i => ↑(b i))) (hF : F.mem (f (fun i => ↑(b i))))
    (hK : X.strictlyContains (krawczykBox X b F B J) = true) :
    ∃! z, X.mem z ∧ f z = 0 :=
  krawczyk_existsUnique hJ h₀ ((krawczykBox_sound hF).trans (RatBox.strictlyContains_sound hK))

/-- One bit per entry. Equal endpoints can give repeated vertices. -/
def RatIntervalMatrix.vertex (J : RatIntervalMatrix n) (v : Fin n → Fin n → Bool) : QMat :=
  of fun i j => if v i j then (J i j).hi else (J i j).lo

/-- Every real matrix in the enclosure is a convex combination of the
rational vertices, including when some entries have zero width. -/
theorem RatIntervalMatrix.mem_convexHull_vertices {A : Mat} (hA : J.mem A) :
    A ∈ convexHull ℝ (range fun v => ratMatReal (J.vertex v)) := by
  let t (i j : Fin n) : Set ℝ := {↑(J i j).lo, ↑(J i j).hi}
  let S := univ.pi fun i => univ.pi (t i)
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] Mat := (ofLinearEquiv ℝ).toLinearMap
  have hs : (fun i j => A i j) ∈ convexHull ℝ S := by
    apply mem_convexHull_pi
    intro i _
    apply mem_convexHull_pi
    intro j _
    dsimp [t]
    rw [convexHull_pair, segment_eq_Icc (Rat.cast_le.mpr (J i j).valid)]
    exact hA i j
  have him : L '' S ⊆ range (fun v => ratMatReal (J.vertex v)) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨fun i j => decide (a i j = ((J i j).hi : ℝ)), ?_⟩
    ext i j
    change (↑(if decide (a i j = ((J i j).hi : ℝ)) then (J i j).hi else (J i j).lo) : ℝ) =
      a i j
    have hor : a i j = ((J i j).lo : ℝ) ∨ a i j = ((J i j).hi : ℝ) :=
      ha i (mem_univ i) j (mem_univ j)
    by_cases he : a i j = ((J i j).hi : ℝ)
    · simp [he]
    · simp [he, (hor.resolve_right he).symm]
  apply convexHull_mono him
  rw [← L.image_convexHull]
  exact ⟨_, hs, rfl⟩

/-- A common lower bound on the dissipation quadratic form extends from
the vertices to every matrix in the enclosure. -/
theorem lyapunov_bound_of_vertices {P : Mat} {q₀ : ℝ}
    (hv : ∀ v, let A := ratMatReal (J.vertex v)
               ∀ u : Vec, q₀ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ u))
    {M : Mat} (hM : J.mem M) (u : Vec) :
    q₀ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (-(Mᵀ * P + P * M) *ᵥ u) := by
  let S := {A : Mat | q₀ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ u)}
  have hc : Convex ℝ S := by
    intro A ha B hb a b h₁ h₂ hab
    simp only [S, mem_ofPred_eq] at ha hb ⊢
    have ht := add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb h₂)
    rw [← add_mul, hab, one_mul] at ht
    apply ht.trans_eq
    simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    ring
  exact convexHull_min (t := S) (by rintro _ ⟨v, rfl⟩; exact hv v u) hc
    (RatIntervalMatrix.mem_convexHull_vertices hM)

/-- Check the same P and the supplied dissipation factors at all 2^(n²)
vertices with the existing exact continuous Lyapunov checker. -/
def verifyLyapunovVertices (J : RatIntervalMatrix n) (p : RatLDLT n)
    (q : (Fin n → Fin n → Bool) → RatLDLT n) : Bool :=
  decide (∀ v, (RatContinuousLyapunovCert.mk (J.vertex v) p (q v)).verify = true)

theorem verifyLyapunovVertices_sound {p : RatLDLT n} {q : (Fin n → Fin n → Bool) → RatLDLT n}
    (h : verifyLyapunovVertices J p q = true) :
    p.realMatrix.PosDef ∧ ∀ v, let A := ratMatReal (J.vertex v)
                               ∀ u : Vec, u ≠ 0 →
                                 0 < u ⬝ᵥ (-(Aᵀ * p.realMatrix + p.realMatrix * A) *ᵥ u) := by
  have hv := of_decide_eq_true h
  have hp : p.verify = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hv (fun _ _ => false))).1).1
  refine ⟨p.realMatrix_posDef hp, fun v u hu => ?_⟩
  obtain ⟨_, he, _, hq⟩ := RatContinuousLyapunovCert.sound _ (hv v)
  have hpos := hq u hu
  rw [← he] at hpos
  simpa only [neg_add, Matrix.neg_mul, sub_eq_add_neg] using hpos

private theorem dot_nonneg (u : Vec) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Uniform Rayleigh bounds for finitely many positive quadratic forms.
Normalization uses the ambient maximum norm only to obtain a compact sphere. -/
private theorem finite_rayleigh {S : Set (Mat)} (hs : S.Finite)
    (hp : ∀ P ∈ S, ∀ u : Vec, u ≠ 0 → 0 < u ⬝ᵥ (P *ᵥ u)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ P ∈ S, ∀ u : Vec,
      c₁ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (P *ᵥ u) ∧ u ⬝ᵥ (P *ᵥ u) ≤ c₂ * (u ⬝ᵥ u) := by
  let T := S ×ˢ Metric.sphere (0 : Vec) 1
  let r (p : (Mat) × (Vec)) := p.2 ⬝ᵥ (p.1 *ᵥ p.2) / (p.2 ⬝ᵥ p.2)
  have hn (p) (h : p ∈ T) : p.2 ≠ 0 := by
    intro he
    have ht := Metric.mem_sphere.mp h.2
    simp [he] at ht
  have hd (p) (h : p ∈ T) : 0 < p.2 ⬝ᵥ p.2 :=
    (dot_nonneg _).lt_of_ne' (fun he => hn p h (dotProduct_self_eq_zero.mp he))
  have hc : ContinuousOn r T :=
    (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousOn.div
      (continuous_snd.dotProduct continuous_snd).continuousOn (fun p h => (hd p h).ne')
  have hr (p) (h : p ∈ T) : 0 < r p := div_pos (hp _ h.1 _ (hn p h)) (hd p h)
  have hb : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ p ∈ T, a ≤ r p ∧ r p ≤ b := by
    by_cases he : T.Nonempty
    · have ht : IsCompact T := hs.isCompact.prod (isCompact_sphere _ _)
      obtain ⟨p, h₁, hl⟩ := ht.exists_isMinOn he hc
      obtain ⟨q, h₂, hu⟩ := ht.exists_isMaxOn he hc
      exact ⟨_, _, hr p h₁, hr q h₂, fun z hz =>
        ⟨isMinOn_iff.mp hl z hz, isMaxOn_iff.mp hu z hz⟩⟩
    · exact ⟨1, 1, one_pos, one_pos, fun p h => (he ⟨p, h⟩).elim⟩
  obtain ⟨a, b, ha, hb, h⟩ := hb
  refine ⟨a, b, ha, hb, fun P hP u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hnorm : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hu)]
  have hne := inv_ne_zero (norm_ne_zero_iff.mpr hu)
  have he := h (P, ‖u‖⁻¹ • u) ⟨hP, Metric.mem_sphere.mpr (by rw [dist_zero_right, hnorm])⟩
  simp only [r, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mul_div_mul_left _ _ hne] at he
  have hpos := (dot_nonneg u).lt_of_ne' (fun eq => hu (dotProduct_self_eq_zero.mp eq))
  exact ⟨(le_div_iff₀ hpos).mp he.1, (div_le_iff₀ hpos).mp he.2⟩

/-- A strictly dissipative finite vertex family has a common positive
Euclidean margin throughout the entire interval matrix. -/
theorem uniform_lyapunov_of_vertices {P : Mat}
    (hv : ∀ v, let A := ratMatReal (J.vertex v)
               ∀ u : Vec, u ≠ 0 → 0 < u ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ u)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ A : Mat, J.mem A → ∀ u : Vec,
      q₀ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ u) := by
  let Q (v) := let A := ratMatReal (J.vertex v); -(Aᵀ * P + P * A)
  obtain ⟨q₀, _, hq, _, h⟩ := finite_rayleigh (finite_range Q)
    (by rintro _ ⟨v, rfl⟩; exact hv v)
  exact ⟨q₀, hq, fun _ hA => lyapunov_bound_of_vertices (P := P)
    (fun v u => (h _ (mem_range_self v) u).1) hA⟩

/-- Uniform quadratic bounds for the state energy and its dissipation.
The dot product of a vector with itself is its squared Euclidean norm. -/
structure IntervalLyapunovBounds (J : RatIntervalMatrix n) (P : Mat) (c₁ c₂ q₀ : ℝ) : Prop where
  lower_pos : 0 < c₁
  upper_pos : 0 < c₂
  margin_pos : 0 < q₀
  energy : ∀ u : Vec, c₁ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (P *ᵥ u) ∧ u ⬝ᵥ (P *ᵥ u) ≤ c₂ * (u ⬝ᵥ u)
  dissipation : ∀ A : Mat, J.mem A → ∀ u : Vec,
    q₀ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ u)

variable {P : Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ q₀ : ℝ}
  {z a : Fin n → ℝ} {u : ℝ → Fin n → ℝ} {T : ℝ}

theorem intervalLyapunovBounds_of_vertices (hp : P.PosDef)
    (hv : ∀ v, let A := ratMatReal (J.vertex v)
               ∀ w : Vec, w ≠ 0 → 0 < w ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ w)) :
    ∃ c₁ c₂ q₀, IntervalLyapunovBounds J P c₁ c₂ q₀ := by
  obtain ⟨c₁, c₂, h₁, h₂, he⟩ := finite_rayleigh (finite_singleton P)
    (by rintro _ rfl w hw; simpa using hp.dotProduct_mulVec_pos hw)
  obtain ⟨q₀, hq, hd⟩ := uniform_lyapunov_of_vertices hv
  exact ⟨c₁, c₂, q₀, h₁, h₂, hq, he P rfl, hd⟩

/-- At each point there is an enclosed derivative satisfying the uniform
Lyapunov inequality, in quadratic form order. -/
theorem IsJacobianEnclosure.lyapunov (hJ : IsJacobianEnclosure f X J)
    (h : IntervalLyapunovBounds J P c₁ c₂ q₀) (hx : X.mem x) :
    ∃ A : Mat, J.mem A ∧ HasFDerivWithinAt f A.mulVecLin.toContinuousLinearMap X.carrier x ∧
      ∀ w : Vec, w ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ w) ≤ -q₀ * (w ⬝ᵥ w) := by
  obtain ⟨A, hA, hd⟩ := hJ x hx
  refine ⟨A, hA, hd, fun w => ?_⟩
  simpa only [neg_mulVec, dotProduct_neg, neg_neg, neg_mul] using
    neg_le_neg (h.dissipation A hA w)

/-- On a box with nonempty interior the derivative within the box is
unique even on its boundary. The bound therefore holds for the canonical
Jacobian matrix at every point of the closed box. -/
theorem IsJacobianEnclosure.fderivWithin_lyapunov (hJ : IsJacobianEnclosure f X J)
    (h : IntervalLyapunovBounds J P c₁ c₂ q₀) (hi : (interior X.carrier).Nonempty)
    (hx : X.mem x) :
    let A := LinearMap.toMatrix' (fderivWithin ℝ f X.carrier x).toLinearMap
    J.mem A ∧ ∀ w : Vec, w ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ w) ≤ -q₀ * (w ⬝ᵥ w) := by
  obtain ⟨A, hA, hd, hq⟩ := hJ.lyapunov h hx
  have hc : Convex ℝ X.carrier := by rw [box_eq]; exact convex_Icc _ _
  have he : LinearMap.toMatrix' (fderivWithin ℝ f X.carrier x).toLinearMap = A := by
    rw [hd.fderivWithin (uniqueDiffOn_convex hc hi x hx)]
    exact LinearMap.toMatrix'_toLin' A
  simp only [he]
  exact ⟨hA, hq⟩

/-- The quadratic Lyapunov function translated to the enclosed equilibrium. -/
noncomputable def equilibriumEnergy (P : Mat) (z x : Vec) : ℝ :=
  (x - z) ⬝ᵥ (P *ᵥ (x - z))

private theorem energy_continuous (P : Mat) (z : Vec) : Continuous (equilibriumEnergy P z) :=
  (continuous_id.sub continuous_const).dotProduct
    (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))

private theorem energy_deriv {s : ℝ}
    (hu : HasDerivWithinAt u (f (u s)) (Icc 0 T) s) :
    HasDerivWithinAt (fun t => equilibriumEnergy P z (u t))
      (f (u s) ⬝ᵥ (P *ᵥ (u s - z)) + (u s - z) ⬝ᵥ (P *ᵥ f (u s))) (Icc 0 T) s := by
  have hi := hasDerivWithinAt_pi.mp (hu.sub_const z)
  have hP (i : Fin n) : HasDerivWithinAt (fun t => (P *ᵥ (u t - z)) i)
      ((P *ᵥ f (u s)) i) (Icc 0 T) s :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  unfold equilibriumEnergy dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hP i)

/-- The secant from the equilibrium determines the energy derivative for
the nonlinear field, with no fixed linearization along the trajectory. -/
theorem IntervalLyapunovBounds.energy_decay (h : IntervalLyapunovBounds J P c₁ c₂ q₀)
    (hJ : IsJacobianEnclosure f X J) (hz : X.mem z) (hzero : f z = 0)
    (hu : IsForwardSolutionSegment f a u T) (hX : ∀ s ∈ Icc 0 T, X.mem (u s))
    (hT : 0 ≤ T) :
    equilibriumEnergy P z (u T) ≤ Real.exp (-(q₀ / c₂) * T) * equilibriumEnergy P z a := by
  let d (s) := f (u s) ⬝ᵥ (P *ᵥ (u s - z)) + (u s - z) ⬝ᵥ (P *ᵥ f (u s))
  have hd (s) (hs : s ∈ Icc 0 T) : d s ≤ -(q₀ / c₂) * equilibriumEnergy P z (u s) := by
    obtain ⟨A, hA, he⟩ := hJ.secant (hX s hs) hz
    rw [hzero, sub_zero] at he
    have hdiss := h.dissipation A hA (u s - z)
    rw [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, ← he,
      dotProduct_comm (P *ᵥ (u s - z)) (f (u s))] at hdiss
    rw [neg_mul, le_neg]
    calc
      _ ≤ (q₀ / c₂) * (c₂ * ((u s - z) ⬝ᵥ (u s - z))) :=
        mul_le_mul_of_nonneg_left (h.energy _).2 (div_nonneg h.margin_pos.le h.upper_pos.le)
      _ = q₀ * ((u s - z) ⬝ᵥ (u s - z)) := by rw [← mul_assoc, div_mul_cancel₀ _ h.upper_pos.ne']
      _ ≤ _ := hdiss
  have he := exp_decay_on_Icc (V := fun s => equilibriumEnergy P z (u s))
    (fun s hs => energy_deriv (hu.2 s hs)) hd T (right_mem_Icc.mpr hT)
  simpa only [sub_zero, hu.1] using he

/-- Squared Euclidean decay on every solution segment that stays in the box. -/
theorem IntervalLyapunovBounds.exp_decay (h : IntervalLyapunovBounds J P c₁ c₂ q₀)
    (hJ : IsJacobianEnclosure f X J) (hz : X.mem z) (hzero : f z = 0)
    (hu : IsForwardSolutionSegment f a u T) (hX : ∀ s ∈ Icc 0 T, X.mem (u s))
    (hT : 0 ≤ T) :
    ∑ i, (u T i - z i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * T) * ∑ i, (a i - z i)^2 := by
  have he := h.energy_decay hJ hz hzero hu hX hT
  have hb := (h.energy (u T - z)).1.trans
    (he.trans (mul_le_mul_of_nonneg_left (h.energy (a - z)).2 (Real.exp_pos _).le))
  have hsq (v : Vec) : (v - z) ⬝ᵥ (v - z) = ∑ i, (v i - z i)^2 := by
    simp [dotProduct, sq]
  rw [hsq, hsq] at hb
  calc
    _ ≤ (Real.exp (-(q₀ / c₂) * T) * (c₂ * ∑ i, (a i - z i)^2)) / c₁ :=
      (le_div_iff₀ h.lower_pos).mpr (by rw [mul_comm _ c₁]; exact hb)
    _ = _ := by ring

private theorem restrict_segment (hu : IsForwardSolutionSegment f a u T) {t : ℝ} (ht : t ≤ T) :
    IsForwardSolutionSegment f a u t :=
  ⟨hu.1, fun s hs => (hu.2 s (Icc_subset_Icc_right ht hs)).mono (Icc_subset_Icc_right ht)⟩

/-- A positive closed energy sublevel lies in the interior, and its strict
sublevel is a neighborhood of the equilibrium. -/
theorem IntervalLyapunovBounds.sublevel (h : IntervalLyapunovBounds J P c₁ c₂ q₀)
    (hz : z ∈ interior X.carrier) :
    ∃ ρ > 0, {y | equilibriumEnergy P z y < ρ} ∈ 𝓝 z ∧
      {y | equilibriumEnergy P z y ≤ ρ} ⊆ interior X.carrier := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  have hc := h.lower_pos
  let ρ := c₁ * r ^ 2 / 2
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ, hρ, (isOpen_lt (energy_continuous P z) continuous_const).mem_nhds ?_, ?_⟩
  · simpa [equilibriumEnergy] using hρ
  intro y hy
  have hl : (y - z) ⬝ᵥ (y - z) < r ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    exact ((h.energy _).1.trans hy).trans_lt (half_lt_self (by positivity))
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro i
  rw [Real.norm_eq_abs]
  apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
  rw [sq_abs, sq]
  exact (Finset.single_le_sum (f := fun j => (y - z) j * (y - z) j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_lt hl

/-- First hitting time of a positive energy level. -/
private theorem first_level {v : ℝ → ℝ} {ρ : ℝ} (hc : ContinuousOn v (Icc 0 T))
    (hT : 0 ≤ T) (h₀ : v 0 < ρ) (he : ρ ≤ v T) :
    ∃ t ∈ Icc 0 T, v t = ρ ∧ ∀ s ∈ Icc 0 t, v s ≤ ρ := by
  let S := Icc 0 T ∩ v ⁻¹' {ρ}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs₁, hs₂⟩ := intermediate_value_Icc hT hc (show ρ ∈ Icc _ _ from ⟨h₀.le, he⟩)
  obtain ⟨t, ht, hm⟩ := hs.exists_isLeast ⟨s, hs₁, hs₂⟩
  have htρ : v t = ρ := ht.2
  refine ⟨t, ht.1, htρ, fun r hr => ?_⟩
  by_contra! hgt
  have hrT : r ≤ T := hr.2.trans ht.1.2
  obtain ⟨w, hw₁, hw₂⟩ := intermediate_value_Icc hr.1 (hc.mono (Icc_subset_Icc_right hrT))
    (show ρ ∈ Icc _ _ from ⟨h₀.le, hgt.le⟩)
  have htw : t ≤ w := hm ⟨Icc_subset_Icc_right hrT hw₁, hw₂⟩
  exact hgt.ne (by rw [le_antisymm hr.2 (htw.trans hw₁.2), htρ])

/-- Solutions starting in the strict ellipsoid cannot reach its boundary.
Only the initial condition is tested, with no assumption on the later states. -/
theorem IntervalLyapunovBounds.invariant (h : IntervalLyapunovBounds J P c₁ c₂ q₀)
    (hJ : IsJacobianEnclosure f X J) (hz : X.mem z) (hzero : f z = 0)
    {ρ : ℝ} (hsub : {y | equilibriumEnergy P z y ≤ ρ} ⊆ interior X.carrier)
    (ha : equilibriumEnergy P z a < ρ) (hu : IsForwardSolutionSegment f a u T) :
    ∀ t ∈ Icc 0 T, equilibriumEnergy P z (u t) < ρ ∧ u t ∈ interior X.carrier := by
  intro t ht
  suffices he : equilibriumEnergy P z (u t) < ρ from ⟨he, hsub he.le⟩
  have hc : ContinuousOn (fun s => equilibriumEnergy P z (u s)) (Icc 0 t) :=
    (energy_continuous P z).comp_continuousOn
      fun s hs => ((restrict_segment hu ht.2).2 s hs).continuousWithinAt
  by_contra! hexit
  obtain ⟨s, hs, heq, hsX⟩ := first_level hc ht.1 (by rwa [hu.1]) hexit
  have hd := h.energy_decay hJ hz hzero (restrict_segment hu (hs.2.trans ht.2))
    (fun r hr => interior_subset (hsub (hsX r hr))) hs.1
  have hnn : 0 ≤ equilibriumEnergy P z a :=
    (mul_nonneg h.lower_pos.le (dot_nonneg _)).trans (h.energy _).1
  have hexp : Real.exp (-(q₀ / c₂) * s) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (div_nonneg h.margin_pos.le h.upper_pos.le)) hs.1)
  rw [heq] at hd
  exact ha.not_ge (hd.trans (mul_le_of_le_one_left hnn hexp))

/-- Local exponential stability with an invariant open ellipsoid. The same
estimate holds for any segment that stays in the box, even when its initial
state lies outside the ellipsoid. -/
def IsExponentiallyStableInBox (f : (Vec) → (Vec)) (X : RatBox n) (z : Vec) (P : Mat) : Prop :=
  f z = 0 ∧ ∃ c₁ c₂ q₀ ρ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < q₀ ∧ 0 < ρ ∧
    {y | equilibriumEnergy P z y < ρ} ∈ 𝓝 z ∧
    {y | equilibriumEnergy P z y ≤ ρ} ⊆ interior X.carrier ∧
    ∀ (a : Vec) (u : ℝ → (Vec)) (T : ℝ), IsForwardSolutionSegment f a u T → 0 ≤ T →
      (equilibriumEnergy P z a < ρ →
        ∀ s ∈ Icc 0 T, equilibriumEnergy P z (u s) < ρ ∧ u s ∈ interior X.carrier) ∧
      ((equilibriumEnergy P z a < ρ ∨ ∀ s ∈ Icc 0 T, X.mem (u s)) →
        ∑ i, (u T i - z i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * T) * ∑ i, (a i - z i)^2)

theorem IntervalLyapunovBounds.exponential_stability (h : IntervalLyapunovBounds J P c₁ c₂ q₀)
    (hJ : IsJacobianEnclosure f X J) (hz : z ∈ interior X.carrier) (hzero : f z = 0) :
    IsExponentiallyStableInBox f X z P := by
  obtain ⟨ρ, hρ, hn, hsub⟩ := h.sublevel hz
  refine ⟨hzero, c₁, c₂, q₀, ρ, h.lower_pos, h.upper_pos, h.margin_pos, hρ,
    hn, hsub, fun a u T hu hT => ?_⟩
  have hi := fun ha => h.invariant hJ (interior_subset hz) hzero hsub ha hu
  refine ⟨hi, fun ha => h.exp_decay hJ (interior_subset hz) hzero hu ?_ hT⟩
  exact ha.elim (fun ha s hs => interior_subset (hi ha s hs).2) id

/-- All forward solutions from a neighborhood of the equilibrium stay in the
box for all positive time and obey the same exponential estimate. -/
theorem IsExponentiallyStableInBox.forward (h : IsExponentiallyStableInBox f X z P) :
    ∃ c₁ c₂ q₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < q₀ ∧
      ∀ᶠ a in 𝓝 z, ∀ u, IsForwardSolutionIci f a u → ∀ t ≥ 0, u t ∈ interior X.carrier ∧
        ∑ i, (u t i - z i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (a i - z i)^2 := by
  obtain ⟨_, c₁, c₂, q₀, _, h₁, h₂, hq, _, hn, _, hd⟩ := h
  refine ⟨c₁, c₂, q₀, h₁, h₂, hq, ?_⟩
  filter_upwards [hn] with a ha
  intro u hu t ht
  have hs : IsForwardSolutionSegment f a u t :=
    ⟨hu.1, fun s h => (hu.2 s h.1).mono Icc_subset_Ici_self⟩
  have hb := hd a u t hs ht
  exact ⟨(hb.1 ha t (right_mem_Icc.mpr ht)).2, hb.2 (.inl ha)⟩

/-- The unique zero in the whole closed box is interior and exponentially
stable when one positive definite form works at every vertex. -/
theorem krawczyk_exponential_stability (hJ : IsJacobianEnclosure f X J) (h₀ : X.mem x₀)
    (hK : krawczykSet X x₀ (f x₀) R J ⊆ interior X.carrier) (hp : P.PosDef)
    (hv : ∀ v, let A := ratMatReal (J.vertex v)
               ∀ w : Vec, w ≠ 0 → 0 < w ⬝ᵥ (-(Aᵀ * P + P * A) *ᵥ w)) :
    ∃ z ∈ interior X.carrier, f z = 0 ∧ (∀ y, X.mem y → f y = 0 → y = z) ∧
      IsExponentiallyStableInBox f X z P := by
  obtain ⟨z, ⟨hz, hzero⟩, huniq⟩ := krawczyk_existsUnique hJ h₀ hK
  have hi := hK (zero_mem_krawczykSet hJ h₀ hz hzero R)
  obtain ⟨_, _, _, hbounds⟩ := intervalLyapunovBounds_of_vertices hp hv
  exact ⟨z, hi, hzero, fun y hy he => huniq y ⟨hy, he⟩,
    hbounds.exponential_stability hJ hi hzero⟩

/-- Soundness of the two rational tests given a certified base value and
Jacobian enclosure for the nonlinear field. -/
theorem krawczykBox_exponential_stability {p : RatLDLT n}
    {q : (Fin n → Fin n → Bool) → RatLDLT n} (hJ : IsJacobianEnclosure f X J)
    (h₀ : X.mem (fun i => ↑(b i))) (hF : F.mem (f (fun i => ↑(b i))))
    (hK : X.strictlyContains (krawczykBox X b F B J) = true)
    (hv : verifyLyapunovVertices J p q = true) :
    ∃ z ∈ interior X.carrier, f z = 0 ∧ (∀ y, X.mem y → f y = 0 → y = z) ∧
      IsExponentiallyStableInBox f X z p.realMatrix := by
  obtain ⟨hp, hpos⟩ := verifyLyapunovVertices_sound hv
  exact krawczyk_exponential_stability hJ h₀
    ((krawczykBox_sound hF).trans (RatBox.strictlyContains_sound hK)) hp hpos

section Example

attribute [local semireducible] Rat.add Rat.mul Rat.inv Rat.sub

private def exampleBox : RatBox 1 := fun _ => ⟨-1, 1, by decide⟩
private def exampleJ : RatIntervalMatrix 1 := fun _ _ => ⟨-6, -2, by decide⟩
private def exampleR : Matrix (Fin 1) (Fin 1) ℚ := of fun _ _ => -1/4
private def exampleLDLT (d : ℚ) : RatLDLT 1 := ⟨of (fun _ _ => d), 1, fun _ => d⟩
private def exampleQ (v : Fin 1 → Fin 1 → Bool) := exampleLDLT (if v 0 0 then 4 else 12)

private theorem example_inclusion :
    exampleBox.strictlyContains (krawczykBox exampleBox (fun _ => 0)
      (fun _ => RatInterval.point 1) exampleR exampleJ) = true := by decide

private theorem example_vertices :
    verifyLyapunovVertices exampleJ (exampleLDLT 1) exampleQ = true := by decide

private noncomputable def exampleField (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun i => 1 - 4 * x i + x i * x i

private theorem example_enclosure : IsJacobianEnclosure exampleField exampleBox exampleJ := by
  intro x hx
  let A : Matrix (Fin 1) (Fin 1) ℝ := of fun i _ => -4 + 2 * x i
  refine ⟨A, ?_, HasFDerivAt.hasFDerivWithinAt (hasFDerivAt_pi'.mpr ?_)⟩
  · intro i j
    have h := hx i
    norm_num [RatInterval.mem, exampleBox, exampleJ, A] at h ⊢
    constructor <;> linarith
  intro i
  have he := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) i x
  have hd := ((he.const_mul 4).const_sub 1).fun_add (he.fun_mul he)
  convert hd using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  change (A *ᵥ v) i = _
  have hi : i = 0 := Subsingleton.elim _ _
  simp [A, hi, Matrix.mulVec, dotProduct, smul_eq_mul]
  ring

/-- For x' = 1 − 4x + x² on [−1,1], R = −1/4 at zero gives the enclosure
[−1/4,3/4]. The endpoint Jacobians −6 and −2 have dissipations 12 and 4
with P = 1. Both certificate checks above reduce in the kernel. -/
private theorem example_stable : ∃ z ∈ interior exampleBox.carrier, exampleField z = 0 ∧
    (∀ y, exampleBox.mem y → exampleField y = 0 → y = z) ∧
    IsExponentiallyStableInBox exampleField exampleBox z (exampleLDLT 1).realMatrix := by
  refine krawczykBox_exponential_stability example_enclosure ?_ ?_
    example_inclusion example_vertices
  · intro i
    norm_num [RatInterval.mem, exampleBox]
  · intro i
    norm_num [RatInterval.mem, RatInterval.point, exampleField]

end Example

end ControlPaperLib.CertificateCheckers
