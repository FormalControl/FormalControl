import ControlPaperLib.Foundations.RouthHurwitz
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Abel

/-!
# Doubly coprime factorizations and Youla–Kučera parametrization

The positive feedback equations are `u - K y = d₁` and `y - P u = d₂`.
We use the graph columns `[M; N]` and `[Y; X]`. Thus the top inverse row is
`[Xt, -Yt]`, and subtracting the first column times `Q` gives the controller
`(Y - M Q) (X - N Q)⁻¹`. Negating both controller numerators translates to
the other common Bézout sign convention.

References: Youla, Jabr and Bongiorno (1976), Nett, Jacobson and Balas (1984),
and Zhou, Doyle and Glover, *Robust and Optimal Control* (1996).
-/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open ControlPaperLib.Foundations Matrix Polynomial

noncomputable section

local notation "𝓡" => RatFunc ℝ

/-- Proper real rational functions, including zero. -/
def ProperRatFunc : Subring 𝓡 where
  carrier := {f | f.intDegree ≤ 0}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by
    intro x hx
    simpa only [Set.mem_ofPred_eq, RatFunc.intDegree_neg] using hx
  add_mem' := by
    intro x y hx hy
    change (x + y).intDegree ≤ 0
    by_cases h : x + y = 0
    · simp [h]
    exact (RatFunc.intDegree_add_le h).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change (x * y).intDegree ≤ 0
    by_cases h : x = 0
    · simp [h]
    by_cases k : y = 0
    · simp [k]
    rw [RatFunc.intDegree_mul h k]
    exact add_nonpos hx hy

theorem mem_properRatFunc_iff (f : 𝓡) :
    f ∈ ProperRatFunc ↔ f.num.natDegree ≤ f.denom.natDegree := by
  change f.intDegree ≤ 0 ↔ _
  simp [RatFunc.intDegree]

private theorem hurwitz_one : IsHurwitzPoly 1 := by simp [IsHurwitzPoly, IsRoot]

private theorem hurwitz_dvd {p q : ℝ[X]} (h : IsHurwitzPoly q) (hd : p ∣ q) :
    IsHurwitzPoly p := by
  obtain ⟨r, rfl⟩ := hd
  exact (isHurwitzPoly_mul_iff.mp h).1

/-- The commutative subring of stable proper real rational functions. Stability
is checked on the reduced denominator, so removable singularities are immaterial. -/
def RHInf : Subring 𝓡 where
  carrier := {f | f ∈ ProperRatFunc ∧ IsHurwitzPoly f.denom}
  zero_mem' := ⟨ProperRatFunc.zero_mem, by rw [RatFunc.denom_zero]; exact hurwitz_one⟩
  one_mem' := ⟨ProperRatFunc.one_mem, by rw [RatFunc.denom_one]; exact hurwitz_one⟩
  neg_mem' := by
    intro x hx
    refine ⟨ProperRatFunc.neg_mem hx.1, hurwitz_dvd hx.2 ?_⟩
    apply (RatFunc.isCoprime_num_denom (-x)).symm.dvd_of_dvd_mul_left
    rw [RatFunc.num_denom_neg]
    exact dvd_mul_left _ _
  add_mem' := by
    intro x y hx hy
    exact ⟨ProperRatFunc.add_mem hx.1 hy.1,
      hurwitz_dvd (isHurwitzPoly_mul_iff.mpr ⟨hx.2, hy.2⟩) (RatFunc.denom_add_dvd x y)⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨ProperRatFunc.mul_mem hx.1 hy.1,
      hurwitz_dvd (isHurwitzPoly_mul_iff.mpr ⟨hx.2, hy.2⟩) (RatFunc.denom_mul_dvd x y)⟩

theorem mem_RHInf_iff (f : 𝓡) :
    f ∈ RHInf ↔ f.num.natDegree ≤ f.denom.natDegree ∧ IsHurwitzPoly f.denom :=
  and_congr_left' (mem_properRatFunc_iff f)

theorem RHInf_le_properRatFunc : RHInf ≤ ProperRatFunc := fun _ h => h.1

/-- Entrywise membership, also for matrices indexed by disjoint sums. -/
def MatrixOver {ι κ : Type} (S : Subring 𝓡) (A : Matrix ι κ 𝓡) : Prop :=
  ∀ i j, A i j ∈ S

abbrev ProperMatrix {ι κ : Type} := @MatrixOver ι κ ProperRatFunc
abbrev StableMatrix {ι κ : Type} := @MatrixOver ι κ RHInf

namespace MatrixOver

variable {ι κ ν : Type} {S : Subring 𝓡} {A B : Matrix ι κ 𝓡}

theorem proper (h : StableMatrix A) : ProperMatrix A :=
  fun i j => RHInf_le_properRatFunc (h i j)

theorem one [DecidableEq ι] : MatrixOver S (1 : Matrix ι ι 𝓡) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact S.one_mem
  · exact S.zero_mem

theorem add (ha : MatrixOver S A) (hb : MatrixOver S B) : MatrixOver S (A + B) :=
  fun i j => S.add_mem (ha i j) (hb i j)

theorem neg (ha : MatrixOver S A) : MatrixOver S (-A) :=
  fun i j => S.neg_mem (ha i j)

theorem sub (ha : MatrixOver S A) (hb : MatrixOver S B) : MatrixOver S (A - B) :=
  fun i j => S.sub_mem (ha i j) (hb i j)

theorem mul [Fintype κ] {C : Matrix κ ν 𝓡} (ha : MatrixOver S A) (hc : MatrixOver S C) :
    MatrixOver S (A * C) :=
  fun i j => S.sum_mem fun k _ => S.mul_mem (ha i k) (hc k j)

theorem det [DecidableEq ι] [Fintype ι] {T : Matrix ι ι 𝓡} (h : MatrixOver S T) :
    T.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun _ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun _ _ => h _ _)

theorem adjugate [DecidableEq ι] [Fintype ι] {T : Matrix ι ι 𝓡} (h : MatrixOver S T) :
    MatrixOver S T.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply MatrixOver.det
  intro k l
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem
  · exact h _ _

end MatrixOver

/-- For a proper matrix, the reduced determinant has a nonzero value at
infinity precisely when its numerator and denominator have the same degree
and the numerator is nonzero. -/
def NonsingularAtInfinity {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝓡) : Prop :=
  A.det ≠ 0 ∧ A.det.num.natDegree = A.det.denom.natDegree

section Infinity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝓡}

theorem NonsingularAtInfinity.unit (h : NonsingularAtInfinity A) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr h.1

theorem nonsingularAtInfinity_iff (ha : ProperMatrix A) :
    NonsingularAtInfinity A ↔ IsUnit A.det ∧ ProperMatrix A⁻¹ := by
  have hd : A.det.intDegree ≤ 0 := ha.det
  constructor
  · intro h
    refine ⟨h.unit, ?_⟩
    have hi : A.det⁻¹ ∈ ProperRatFunc := by
      change (A.det⁻¹).intDegree ≤ 0
      rw [RatFunc.intDegree_inv, RatFunc.intDegree, h.2]
      simp
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact fun i j => ProperRatFunc.mul_mem hi (ha.adjugate i j)
  · rintro ⟨hu, hi⟩
    have hd' : A⁻¹.det.intDegree ≤ 0 := hi.det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, RatFunc.intDegree_inv] at hd'
    have hz := le_antisymm hd (neg_nonpos.mp hd')
    exact ⟨hu.ne_zero, by simpa [RatFunc.intDegree, sub_eq_zero] using hz⟩

private theorem infinity_of_left (ha : ProperMatrix A) (hb : ProperMatrix B)
    (h : B * A = 1) : NonsingularAtInfinity A :=
  (nonsingularAtInfinity_iff ha).mpr
    ⟨isUnit_det_of_left_inverse h, by rw [Matrix.inv_eq_left_inv h]; exact hb⟩

end Infinity

variable {n m p r : ℕ}

/-- Real rational matrices with fixed finite dimensions. -/
abbrev RatMatrix (m p : ℕ) := Matrix (Fin m) (Fin p) 𝓡

/-- Constant transfer matrix. -/
def constMatrix (A : Matrix (Fin m) (Fin p) ℝ) : RatMatrix m p := A.map RatFunc.C

theorem stable_constMatrix (A : Matrix (Fin m) (Fin p) ℝ) : StableMatrix (constMatrix A) := by
  intro i j
  change RatFunc.C (A i j) ∈ RHInf
  exact ⟨show (RatFunc.C (A i j)).intDegree ≤ 0 by simp,
    by rw [RatFunc.denom_C]; exact hurwitz_one⟩

/-- The state pencil over the field of rational functions. -/
def statePencil (A : Matrix (Fin n) (Fin n) ℝ) : RatMatrix n n :=
  (RatFunc.X : 𝓡) • (1 : RatMatrix n n) - constMatrix A

/-- The transfer matrix of a finite-dimensional real state-space realization. -/
def transferMatrix (G : LTISystem n m p) : RatMatrix p m :=
  constMatrix G.C * (statePencil G.A)⁻¹ * constMatrix G.B + constMatrix G.D

section Resolvent

variable (A : Matrix (Fin n) (Fin n) ℝ)

private theorem pencil_map :
    statePencil A = (algebraMap ℝ[X] 𝓡).mapMatrix A.charmatrix := by
  ext i j
  by_cases h : i = j <;>
    simp [statePencil, constMatrix, h, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]

theorem statePencil_unit : IsUnit (statePencil A).det := by
  rw [pencil_map, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero)

private theorem adjugate_degree (i j : Fin n) :
    (A.charmatrix.adjugate i j).natDegree ≤ A.charpoly.natDegree := by
  rw [Matrix.charpoly_natDegree_eq_dim, Matrix.adjugate_apply, Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _k : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.updateRow_apply, Pi.single_apply]
      split_ifs
      · simp
      · simp
      · rw [Matrix.charmatrix_apply_natDegree]
        split <;> simp
    _ = _ := by simp

private theorem resolvent_entry (i j : Fin n) :
    (statePencil A)⁻¹ i j =
      algebraMap ℝ[X] 𝓡 (A.charmatrix.adjugate i j) / algebraMap ℝ[X] 𝓡 A.charpoly := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, pencil_map, ← RingHom.map_adjugate,
    ← RingHom.map_det, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem proper_resolvent : ProperMatrix (statePencil A)⁻¹ := by
  intro i j
  rw [resolvent_entry]
  change (algebraMap ℝ[X] 𝓡 _ / algebraMap ℝ[X] 𝓡 _).intDegree ≤ 0
  by_cases hz : A.charmatrix.adjugate i j = 0
  · simp [hz]
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hz)
    (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, sub_nonpos, Int.ofNat_le]
  exact adjugate_degree A i j

theorem stable_resolvent (ha : IsHurwitzPoly A.charpoly) :
    StableMatrix (statePencil A)⁻¹ := by
  intro i j
  refine ⟨proper_resolvent A i j, ?_⟩
  rw [resolvent_entry]
  exact hurwitz_dvd ha (RatFunc.denom_div_dvd _ _)

end Resolvent

theorem proper_transferMatrix (G : LTISystem n m p) : ProperMatrix (transferMatrix G) :=
  (((stable_constMatrix G.C).proper.mul (proper_resolvent G.A)).mul
    (stable_constMatrix G.B).proper).add (stable_constMatrix G.D).proper

theorem stable_transferMatrix (G : LTISystem n m p) (ha : IsHurwitzPoly G.A.charpoly) :
    StableMatrix (transferMatrix G) :=
  (((stable_constMatrix G.C).mul (stable_resolvent G.A ha)).mul
    (stable_constMatrix G.B)).add (stable_constMatrix G.D)

/-- Eight factors in the graph convention. A trailing `t` denotes a left factor. -/
structure YoulaFactors (m p : ℕ) where
  M : RatMatrix m m
  N : RatMatrix p m
  Y : RatMatrix m p
  X : RatMatrix p p
  Xt : RatMatrix m m
  Yt : RatMatrix m p
  Nt : RatMatrix p m
  Mt : RatMatrix p p

/-- Stable graph bases with the plant relations and one Bézout product.
The other product and both proper denominator inverses follow below. -/
structure DoublyCoprime (P : RatMatrix p m) (f : YoulaFactors m p) : Prop where
  proper : ProperMatrix P
  sM : StableMatrix f.M
  sN : StableMatrix f.N
  sY : StableMatrix f.Y
  sX : StableMatrix f.X
  sXt : StableMatrix f.Xt
  sYt : StableMatrix f.Yt
  sNt : StableMatrix f.Nt
  sMt : StableMatrix f.Mt
  right : P * f.M = f.N
  left : f.Mt * P = f.Nt
  bezout : fromBlocks f.Xt (-f.Yt) (-f.Nt) f.Mt * fromBlocks f.M f.Y f.N f.X = 1

private theorem blocks_eq_one {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι 𝓡} {B : Matrix ι κ 𝓡} {C : Matrix κ ι 𝓡} {D : Matrix κ κ 𝓡} :
    fromBlocks A B C D = 1 ↔ A = 1 ∧ B = 0 ∧ C = 0 ∧ D = 1 := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]

namespace DoublyCoprime

variable {P : RatMatrix p m} {f : YoulaFactors m p} (h : DoublyCoprime P f)
include h

theorem bezout_reverse :
    fromBlocks f.M f.Y f.N f.X * fromBlocks f.Xt (-f.Yt) (-f.Nt) f.Mt = 1 :=
  mul_eq_one_comm.mp h.bezout

theorem identities :
    f.Xt * f.M - f.Yt * f.N = 1 ∧ f.Xt * f.Y = f.Yt * f.X ∧
    f.Mt * f.N = f.Nt * f.M ∧ f.Mt * f.X - f.Nt * f.Y = 1 := by
  have hb := h.bezout
  rw [fromBlocks_multiply, blocks_eq_one] at hb
  simpa only [Matrix.neg_mul, neg_add_eq_sub, ← sub_eq_add_neg, sub_eq_zero] using hb

theorem reverse_identities :
    f.M * f.Xt - f.Y * f.Nt = 1 ∧ f.Y * f.Mt = f.M * f.Yt ∧
    f.N * f.Xt = f.X * f.Nt ∧ f.X * f.Mt - f.N * f.Yt = 1 := by
  have hb := h.bezout_reverse
  rw [fromBlocks_multiply, blocks_eq_one] at hb
  simpa only [Matrix.mul_neg, neg_add_eq_sub, ← sub_eq_add_neg, sub_eq_zero] using hb

theorem denominators : NonsingularAtInfinity f.M ∧ NonsingularAtInfinity f.Mt := by
  constructor
  · apply infinity_of_left h.sM.proper (h.sXt.proper.sub (h.sYt.proper.mul h.proper))
    rw [Matrix.sub_mul, Matrix.mul_assoc, h.right]
    exact h.identities.1
  · apply infinity_of_left h.sMt.proper (h.sX.proper.sub (h.proper.mul h.sY.proper))
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h.left]
    exact h.identities.2.2.2

theorem fractions : P = f.N * f.M⁻¹ ∧ P = f.Mt⁻¹ * f.Nt := by
  constructor
  · rw [← h.right, Matrix.mul_nonsing_inv_cancel_right _ _ h.denominators.1.unit]
  · rw [← h.left, Matrix.nonsing_inv_mul_cancel_left _ _ h.denominators.2.unit]

/-- In the convention with upper-right blocks `-Y` and `Yt`, both controller
numerators are the negatives of the graph numerators. -/
theorem signed_bezout {Y Yt : RatMatrix m p} (hy : Y = -f.Y) (ht : Yt = -f.Yt) :
    fromBlocks f.Xt Yt (-f.Nt) f.Mt * fromBlocks f.M (-Y) f.N f.X = 1 ∧
    fromBlocks f.M (-Y) f.N f.X * fromBlocks f.Xt Yt (-f.Nt) f.Mt = 1 := by
  rw [hy, ht, neg_neg]
  exact ⟨h.bezout, h.bezout_reverse⟩

end DoublyCoprime

section StateSpace

/-- Nett–Jacobson–Balas factors. The two resolvents are those of the state
feedback and observer dynamics. The realization allows arbitrary feedthrough. -/
def stateSpaceFactors (G : LTISystem n m p) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) : YoulaFactors m p :=
  let B := constMatrix G.B
  let C := constMatrix G.C
  let D := constMatrix G.D
  let U := (statePencil (G.A + G.B * F))⁻¹
  let V := (statePencil (G.A + L * G.C))⁻¹
  let H := constMatrix F
  let J := constMatrix L
  let Z := U * B
  let W := U * (-J)
  let T := B + J * D
  let M := 1 + H * Z
  let Y := H * W
  { M := M
    N := C * Z + D * M
    Y := Y
    X := 1 + C * W + D * Y
    Xt := 1 - H * (V * T)
    Yt := -(H * (V * J))
    Nt := D + C * (V * T)
    Mt := 1 + C * (V * J) }

private theorem pencil_update (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) :
    statePencil (A + B * C) = statePencil A - constMatrix B * constMatrix C := by
  unfold statePencil constMatrix
  rw [Matrix.map_add _ (map_add RatFunc.C), Matrix.map_mul, sub_add_eq_sub_sub]

private theorem state_right (E : RatMatrix n n) (B : RatMatrix n m) (C : RatMatrix p n)
    (D : RatMatrix p m) (F : RatMatrix m n) (U : RatMatrix n n)
    (he : IsUnit E.det) (hu : (E - B * F) * U = 1) :
    (C * E⁻¹ * B + D) * (1 + F * (U * B)) =
      C * (U * B) + D * (1 + F * (U * B)) := by
  have hz : E * (U * B) = B * (1 + F * (U * B)) := by
    have h := congrArg (fun R => R * B) hu
    simp only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul] at h
    rw [Matrix.mul_add, Matrix.mul_one]
    exact sub_eq_iff_eq_add.mp h
  rw [Matrix.add_mul, Matrix.mul_assoc, ← hz, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ he]

private theorem state_left (E : RatMatrix n n) (B : RatMatrix n m) (C : RatMatrix p n)
    (D : RatMatrix p m) (L : RatMatrix n p) (V : RatMatrix n n)
    (he : IsUnit E.det) (hv : V * (E - L * C) = 1) :
    (1 + C * (V * L)) * (C * E⁻¹ * B + D) = D + C * (V * (B + L * D)) := by
  have hz : V * B = E⁻¹ * B + V * (L * (C * (E⁻¹ * B))) := by
    have h := congrArg (fun R => R * (E⁻¹ * B)) hv
    simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_left _ _ he,
      Matrix.mul_sub, Matrix.one_mul] at h
    exact sub_eq_iff_eq_add.mp h
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc, hz]
  abel

/-- Recover the external coordinates of either graph column through the
observer resolvent. Here `z` is the state, `u` the input and `y` the output. -/
private theorem state_column (E : RatMatrix n n) (B : RatMatrix n m) (C : RatMatrix p n)
    (D : RatMatrix p m) (F : RatMatrix m n) (L : RatMatrix n p) (V : RatMatrix n n)
    (hv : V * (E - L * C) = 1) (a : RatMatrix m r) (b : RatMatrix p r)
    (z : RatMatrix n r) (hz : (E - B * F) * z = B * a - L * b) :
    let u := a + F * z
    let y := b + C * z + D * u
    (1 - F * (V * (B + L * D))) * u + -(-(F * (V * L))) * y = a ∧
    -(D + C * (V * (B + L * D))) * u + (1 + C * (V * L)) * y = b := by
  intro u y
  have hs : (B + L * D) * u - L * y = (E - L * C) * z := by
    rw [Matrix.sub_mul, Matrix.mul_assoc] at hz
    rw [Matrix.sub_mul, sub_eq_iff_eq_add.mp hz]
    simp only [u, y, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have ho : V * ((B + L * D) * u) - V * (L * y) = z := by
    rw [← Matrix.mul_sub, hs, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  constructor
  · rw [Matrix.sub_mul, Matrix.one_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_eq_iff_eq_add.mp ho, Matrix.mul_add]
    dsimp only [u]
    abel
  · have hc := congrArg (fun R => C * R) ho
    rw [Matrix.mul_sub] at hc
    rw [Matrix.neg_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [sub_eq_iff_eq_add.mp hc]
    dsimp only [y]
    abel

private theorem state_bezout (E : RatMatrix n n) (B : RatMatrix n m) (C : RatMatrix p n)
    (D : RatMatrix p m) (F : RatMatrix m n) (L : RatMatrix n p) (U V : RatMatrix n n)
    (hu : (E - B * F) * U = 1) (hv : V * (E - L * C) = 1) :
    let Z := U * B
    let W := U * (-L)
    let M := 1 + F * Z
    let Y := F * W
    fromBlocks (1 - F * (V * (B + L * D))) (-(-(F * (V * L))))
      (-(D + C * (V * (B + L * D)))) (1 + C * (V * L)) *
      fromBlocks M Y (C * Z + D * M) (1 + C * W + D * Y) = 1 := by
  intro Z W M Y
  have h₁ := state_column E B C D F L V hv 1 0 Z (by
    rw [show Z = U * B from rfl, ← Matrix.mul_assoc, hu]
    simp)
  have h₂ := state_column E B C D F L V hv 0 1 W (by
    rw [show W = U * (-L) from rfl, ← Matrix.mul_assoc, hu]
    simp)
  simp only [zero_add] at h₁ h₂
  rw [fromBlocks_multiply, blocks_eq_one]
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

/-- Stabilizing state feedback and output injection give a doubly coprime
factorization of the original plant, including when the plant is unstable. -/
theorem stateSpace_doublyCoprime (G : LTISystem n m p) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (hf : IsHurwitzPoly (G.A + G.B * F).charpoly)
    (hl : IsHurwitzPoly (G.A + L * G.C).charpoly) :
    DoublyCoprime (transferMatrix G) (stateSpaceFactors G F L) := by
  have hu := Matrix.mul_nonsing_inv _ (statePencil_unit (G.A + G.B * F))
  have hv := Matrix.nonsing_inv_mul _ (statePencil_unit (G.A + L * G.C))
  conv_lhs at hu => lhs; rw [pencil_update]
  conv_lhs at hv => rhs; rw [pencil_update]
  have su := stable_resolvent _ hf
  have sv := stable_resolvent _ hl
  have sb := stable_constMatrix G.B
  have sc := stable_constMatrix G.C
  have sd := stable_constMatrix G.D
  have sf := stable_constMatrix F
  have sl := stable_constMatrix L
  have sz := su.mul sb
  have sw := su.mul sl.neg
  have st := sv.mul (sb.add (sl.mul sd))
  have sm := MatrixOver.one.add (sf.mul sz)
  have sy := sf.mul sw
  exact ⟨proper_transferMatrix G, sm, (sc.mul sz).add (sd.mul sm), sy,
    (MatrixOver.one.add (sc.mul sw)).add (sd.mul sy), MatrixOver.one.sub (sf.mul st),
    (sf.mul (sv.mul sl)).neg, sd.add (sc.mul st), MatrixOver.one.add (sc.mul (sv.mul sl)),
    state_right _ _ _ _ _ _ (statePencil_unit G.A) hu,
    state_left _ _ _ _ _ _ (statePencil_unit G.A) hv,
    state_bezout _ _ _ _ _ _ _ _ hu hv⟩

/-- The same state-space identity with the controller numerators named
`Y = F (sI - A - BF)⁻¹ L` and `Yt = F (sI - A - LC)⁻¹ L`. These are the
numerators in the signed Bézout convention, opposite to the graph convention. -/
theorem stateSpace_signed_bezout (G : LTISystem n m p) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (hf : IsHurwitzPoly (G.A + G.B * F).charpoly)
    (hl : IsHurwitzPoly (G.A + L * G.C).charpoly) :
    let f := stateSpaceFactors G F L
    let Y := constMatrix F * ((statePencil (G.A + G.B * F))⁻¹ * constMatrix L)
    let Yt := constMatrix F * ((statePencil (G.A + L * G.C))⁻¹ * constMatrix L)
    fromBlocks f.Xt Yt (-f.Nt) f.Mt * fromBlocks f.M (-Y) f.N f.X = 1 ∧
    fromBlocks f.M (-Y) f.N f.X * fromBlocks f.Xt Yt (-f.Nt) f.Mt = 1 := by
  apply (stateSpace_doublyCoprime G F L hf hl).signed_bezout
  · simp only [stateSpaceFactors, Matrix.mul_neg, neg_neg]
  · simp only [stateSpaceFactors, neg_neg]

end StateSpace

/-- Feedback equations with independent additive inputs at the plant input and output. -/
def feedbackMatrix (P : RatMatrix p m) (K : RatMatrix m p) :=
  fromBlocks (1 : RatMatrix m m) (-K) (-P) (1 : RatMatrix p p)

/-- Proper plant and controller, a well-defined rational inverse, and stability
of every entry of all four blocks of that inverse. -/
def InternallyStabilizes (P : RatMatrix p m) (K : RatMatrix m p) : Prop :=
  ProperMatrix P ∧ ProperMatrix K ∧ IsUnit (feedbackMatrix P K).det ∧
    StableMatrix (feedbackMatrix P K)⁻¹

private theorem over_blocks {S : Subring 𝓡} {A : RatMatrix m m} {B : RatMatrix m p}
    {C : RatMatrix p m} {D : RatMatrix p p} :
    MatrixOver S (fromBlocks A B C D) ↔
      MatrixOver S A ∧ MatrixOver S B ∧ MatrixOver S C ∧ MatrixOver S D := by
  constructor
  · intro h
    exact ⟨fun i j => h (.inl i) (.inl j), fun i j => h (.inl i) (.inr j),
      fun i j => h (.inr i) (.inl j), fun i j => h (.inr i) (.inr j)⟩
  · rintro ⟨ha, hb, hc, hd⟩ (i | i) (j | j)
    · exact ha i j
    · exact hb i j
    · exact hc i j
    · exact hd i j

variable {P : RatMatrix p m} {K : RatMatrix m p} {f : YoulaFactors m p}

/-- Internal stability includes well-posedness of the algebraic loop at infinity. -/
theorem InternallyStabilizes.wellPosed (hk : InternallyStabilizes P K) :
    NonsingularAtInfinity (feedbackMatrix P K) :=
  (nonsingularAtInfinity_iff (over_blocks.mpr
    ⟨MatrixOver.one, hk.2.1.neg, hk.1.neg, MatrixOver.one⟩)).mpr
      ⟨hk.2.2.1, hk.2.2.2.proper⟩

namespace DoublyCoprime

variable (h : DoublyCoprime P f)
include h

private theorem normalized_of_inverse {A : RatMatrix m m} {B : RatMatrix m p}
    {C : RatMatrix p m} {D : RatMatrix p p}
    (hi : feedbackMatrix P K * fromBlocks A B C D = 1)
    (hs : StableMatrix (fromBlocks A B C D)) :
    ∃ (S : RatMatrix m p) (T : RatMatrix p p), StableMatrix S ∧ StableMatrix T ∧
      K * T = S ∧ f.Mt * T - f.Nt * S = 1 := by
  obtain ⟨sa, sb, sc, sd⟩ := over_blocks.mp hs
  rw [feedbackMatrix, fromBlocks_multiply, blocks_eq_one] at hi
  simp only [Matrix.one_mul, Matrix.neg_mul, neg_add_eq_sub, ← sub_eq_add_neg,
    sub_eq_zero] at hi
  obtain ⟨ha, hb, hc, hd⟩ := hi
  let S := f.Y - A * f.Y + B * f.X
  let T := D * f.X - C * f.Y
  have hk : K * T = S := by
    unfold S T
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc,
      sub_eq_iff_eq_add.mp ha, Matrix.add_mul, Matrix.one_mul]
    abel
  have ht : T - P * S = f.X - P * f.Y := by
    unfold T S
    rw [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc P B,
      hc, sub_eq_iff_eq_add.mp hd, Matrix.add_mul, Matrix.one_mul]
    abel
  refine ⟨S, T, (h.sY.sub (sa.mul h.sY)).add (sb.mul h.sX),
    (sd.mul h.sX).sub (sc.mul h.sY), hk, ?_⟩
  rw [← h.left, Matrix.mul_assoc, ← Matrix.mul_sub, ht, Matrix.mul_sub,
    ← Matrix.mul_assoc, h.left]
  exact h.identities.2.2.2

private theorem normalized (hk : InternallyStabilizes P K) :
    ∃ (S : RatMatrix m p) (T : RatMatrix p p), StableMatrix S ∧ StableMatrix T ∧
      K * T = S ∧ f.Mt * T - f.Nt * S = 1 := by
  have hi := Matrix.mul_nonsing_inv _ hk.2.2.1
  have hs := hk.2.2.2
  rw [← Matrix.fromBlocks_toBlocks (feedbackMatrix P K)⁻¹] at hi hs
  exact h.normalized_of_inverse hi hs

private theorem normalized_inverse {S : RatMatrix m p} {T : RatMatrix p p}
    (hk : K * T = S) (ht : f.Mt * T - f.Nt * S = 1) :
    feedbackMatrix P K * fromBlocks (1 + S * f.Nt) (S * f.Mt) (T * f.Nt) (T * f.Mt) = 1 := by
  have hr : T - P * S = f.Mt⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h.left, ht]
  rw [feedbackMatrix, fromBlocks_multiply, blocks_eq_one]
  simp only [Matrix.one_mul, Matrix.neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc K, hk, add_sub_cancel_right]
  · rw [← Matrix.mul_assoc K, hk, sub_self]
  · rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, sub_add_eq_sub_sub_swap,
      ← Matrix.sub_mul, hr, ← h.fractions.2, sub_self]
  · rw [← Matrix.mul_assoc, ← Matrix.sub_mul, hr, Matrix.nonsing_inv_mul _ h.denominators.2.unit]

private theorem stable_of_normalized {S : RatMatrix m p} {T : RatMatrix p p}
    (hp : ProperMatrix K) (hs : StableMatrix S) (ht : StableMatrix T)
    (hk : K * T = S) (hb : f.Mt * T - f.Nt * S = 1) : InternallyStabilizes P K := by
  have hi := h.normalized_inverse hk hb
  refine ⟨h.proper, hp, Matrix.isUnit_det_of_right_inverse hi, ?_⟩
  rw [Matrix.inv_eq_right_inv hi]
  exact over_blocks.mpr ⟨MatrixOver.one.add (hs.mul h.sNt), hs.mul h.sMt,
    ht.mul h.sNt, ht.mul h.sMt⟩

end DoublyCoprime

/-- A square matrix invertible over the stable proper subring. -/
def Unimodular (A : RatMatrix p p) : Prop :=
  StableMatrix A ∧ IsUnit A.det ∧ StableMatrix A⁻¹

/-- A right coprime fraction for a proper controller, with stable Bézout multipliers. -/
structure RightCoprimeController (K U : RatMatrix m p) (V : RatMatrix p p) : Prop where
  numerator : StableMatrix U
  denominator : StableMatrix V
  infinity : NonsingularAtInfinity V
  fraction : K * V = U
  coprime : ∃ (J : RatMatrix p m) (W : RatMatrix p p),
    StableMatrix J ∧ StableMatrix W ∧ J * U + W * V = 1

/-- The four-block test is equivalent to unimodularity of the return
difference formed from any right coprime controller and the left plant factors. -/
theorem DoublyCoprime.internallyStabilizes_iff_unimodular (h : DoublyCoprime P f)
    {U : RatMatrix m p} {V : RatMatrix p p} (c : RightCoprimeController K U V) :
    InternallyStabilizes P K ↔ Unimodular (f.Mt * V - f.Nt * U) := by
  have hv := (nonsingularAtInfinity_iff c.denominator.proper).mp c.infinity
  have hku : K = U * V⁻¹ := by
    rw [← c.fraction, Matrix.mul_nonsing_inv_cancel_right _ _ hv.1]
  constructor
  · intro hk
    obtain ⟨S, T, hs, ht, hkt, hb⟩ := h.normalized hk
    obtain ⟨J, W, hj, hw, hc⟩ := c.coprime
    have hcv : (J * K + W) * V = 1 := by
      rw [Matrix.add_mul, Matrix.mul_assoc, c.fraction, hc]
    have hvt : V * (J * S + W * T) = T := by
      rw [← hkt, ← Matrix.mul_assoc J, ← Matrix.add_mul, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp hcv, Matrix.one_mul]
    have hut : U * (J * S + W * T) = S := by
      rw [← c.fraction, Matrix.mul_assoc, hvt, hkt]
    have hi : (f.Mt * V - f.Nt * U) * (J * S + W * T) = 1 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hvt, hut, hb]
    exact ⟨(h.sMt.mul c.denominator).sub (h.sNt.mul c.numerator),
      Matrix.isUnit_det_of_right_inverse hi, by
        rw [Matrix.inv_eq_right_inv hi]
        exact (hj.mul hs).add (hw.mul ht)⟩
  · rintro ⟨_, hu, hi⟩
    have hp : ProperMatrix K := hku.symm ▸ c.numerator.proper.mul hv.2
    apply h.stable_of_normalized hp (c.numerator.mul hi) (c.denominator.mul hi)
    · rw [← Matrix.mul_assoc, c.fraction]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul,
        Matrix.mul_nonsing_inv _ hu]

namespace YoulaFactors

/-- The free parameter subtracts a stable multiple of the plant graph. -/
def shift (f : YoulaFactors m p) (Q : RatMatrix m p) : YoulaFactors m p :=
  { f with
    Y := f.Y - f.M * Q
    X := f.X - f.N * Q
    Xt := f.Xt - Q * f.Nt
    Yt := f.Yt - Q * f.Mt }

/-- Right fractional form of the Youla controller. -/
def controller (f : YoulaFactors m p) (Q : RatMatrix m p) : RatMatrix m p :=
  (f.Y - f.M * Q) * (f.X - f.N * Q)⁻¹

end YoulaFactors

namespace DoublyCoprime

variable (h : DoublyCoprime P f) {Q : RatMatrix m p}
include h

private theorem shifted_bezout (Q : RatMatrix m p) :
    let g := f.shift Q
    fromBlocks g.Xt (-g.Yt) (-g.Nt) g.Mt * fromBlocks g.M g.Y g.N g.X = 1 := by
  let R := fromBlocks (1 : RatMatrix m m) (-Q) (0 : RatMatrix p m) (1 : RatMatrix p p)
  let L := fromBlocks (1 : RatMatrix m m) Q (0 : RatMatrix p m) (1 : RatMatrix p p)
  let U := fromBlocks f.Xt (-f.Yt) (-f.Nt) f.Mt
  let V := fromBlocks f.M f.Y f.N f.X
  have hi : L * R = 1 := by
    simp [L, R, fromBlocks_multiply]
  have hb : U * V = 1 := h.bezout
  have he : L * U * (V * R) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L U V, hb, Matrix.mul_one, hi]
  simpa only [L, R, U, V, YoulaFactors.shift, fromBlocks_multiply, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, add_zero, zero_add,
    sub_eq_add_neg, neg_add, neg_neg, neg_zero, add_comm] using he

/-- The triangular change of graph coordinates preserves double coprimeness. -/
theorem shift (hq : StableMatrix Q) : DoublyCoprime P (f.shift Q) :=
  ⟨h.proper, h.sM, h.sN, h.sY.sub (h.sM.mul hq), h.sX.sub (h.sN.mul hq),
    h.sXt.sub (hq.mul h.sNt), h.sYt.sub (hq.mul h.sMt), h.sNt, h.sMt,
    h.right, h.left, h.shifted_bezout Q⟩

private theorem infinity_normalized {S : RatMatrix m p} {T : RatMatrix p p}
    (hp : ProperMatrix K) (ht : StableMatrix T) (hk : K * T = S)
    (hb : f.Mt * T - f.Nt * S = 1) : NonsingularAtInfinity T := by
  apply infinity_of_left ht.proper (h.sMt.proper.sub (h.sNt.proper.mul hp))
  rw [Matrix.sub_mul, Matrix.mul_assoc, hk, hb]

private theorem infinity_Xt (hp : ProperMatrix K) (hk : f.Xt * K = f.Yt) :
    NonsingularAtInfinity f.Xt := by
  apply infinity_of_left h.sXt.proper (h.sM.proper.sub (hp.mul h.sN.proper))
  apply mul_eq_one_comm.mp
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hk]
  exact h.identities.1

private theorem right_to_left (hx : NonsingularAtInfinity f.X) :
    f.Xt * (f.Y * f.X⁻¹) = f.Yt := by
  rw [← Matrix.mul_assoc, h.identities.2.1, Matrix.mul_nonsing_inv_cancel_right _ _ hx.unit]

private theorem infinity_iff :
    NonsingularAtInfinity f.X ↔ NonsingularAtInfinity f.Xt := by
  constructor
  · intro hx
    exact h.infinity_Xt (h.sY.proper.mul ((nonsingularAtInfinity_iff h.sX.proper).mp hx).2)
      (h.right_to_left hx)
  · intro hx
    refine h.infinity_normalized
      (((nonsingularAtInfinity_iff h.sXt.proper).mp hx).2.mul h.sYt.proper)
      h.sX ?_ h.identities.2.2.2
    rw [Matrix.mul_assoc, ← h.identities.2.1, Matrix.nonsing_inv_mul_cancel_left _ _ hx.unit]

theorem youla_denominators_iff (hq : StableMatrix Q) :
    NonsingularAtInfinity (f.X - f.N * Q) ↔ NonsingularAtInfinity (f.Xt - Q * f.Nt) :=
  (h.shift hq).infinity_iff

/-- Equality of the right and left fractional forms, in the displayed order
of multiplication for rectangular plants and controllers. -/
theorem youla_fractions (hq : StableMatrix Q) (hx : NonsingularAtInfinity (f.X - f.N * Q)) :
    (f.Y - f.M * Q) * (f.X - f.N * Q)⁻¹ =
      (f.Xt - Q * f.Nt)⁻¹ * (f.Yt - Q * f.Mt) := by
  have hg := h.shift hq
  have hu := (hg.infinity_iff.mp hx).unit
  change (f.shift Q).Y * (f.shift Q).X⁻¹ = (f.shift Q).Xt⁻¹ * (f.shift Q).Yt
  rw [← hg.right_to_left hx, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

theorem youla_stabilizes (hq : StableMatrix Q) (hx : NonsingularAtInfinity (f.X - f.N * Q)) :
    InternallyStabilizes P (f.controller Q) := by
  have hg := h.shift hq
  have hp := ((nonsingularAtInfinity_iff hg.sX.proper).mp hx).2
  exact hg.stable_of_normalized (hg.sY.proper.mul hp) hg.sY hg.sX
    (Matrix.nonsing_inv_mul_cancel_right _ _ hx.unit) hg.identities.2.2.2

/-- Explicit inverse of the parametrization. In particular the admissible
parameter is unique for a fixed plant factorization and controller. -/
theorem youla_recover (hq : StableMatrix Q) (hx : NonsingularAtInfinity (f.X - f.N * Q)) :
    (f.Yt - f.Xt * f.controller Q) * (f.Mt - f.Nt * f.controller Q)⁻¹ = Q := by
  have hg := h.shift hq
  have hk : f.controller Q * (f.shift Q).X = (f.shift Q).Y :=
    Matrix.nonsing_inv_mul_cancel_right _ _ hx.unit
  have hi : (f.Mt - f.Nt * f.controller Q) * (f.shift Q).X = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hk]
    exact hg.identities.2.2.2
  have ht : (f.Xt - Q * f.Nt) * f.controller Q = f.Yt - Q * f.Mt :=
    hg.right_to_left hx
  rw [Matrix.sub_mul, Matrix.mul_assoc] at ht
  have he : f.Yt - f.Xt * f.controller Q = Q * (f.Mt - f.Nt * f.controller Q) := by
    rw [Matrix.mul_sub, sub_eq_iff_eq_add.mp ht]
    abel
  rw [he, Matrix.mul_nonsing_inv_cancel_right _ _ (Matrix.isUnit_det_of_right_inverse hi)]

private theorem recover_graph {S : RatMatrix m p} {T : RatMatrix p p}
    (hb : f.Mt * T - f.Nt * S = 1) :
    f.Y - f.M * (f.Yt * T - f.Xt * S) = S ∧
      f.X - f.N * (f.Yt * T - f.Xt * S) = T := by
  obtain ⟨ha, hy, hn, hd⟩ := h.reverse_identities
  constructor
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hy,
      sub_eq_iff_eq_add.mp ha, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, sub_eq_iff_eq_add.mp hb, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hn,
      show f.N * f.Yt = f.X * f.Mt - 1 by rw [sub_eq_iff_eq_add.mp hd]; abel,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      sub_eq_iff_eq_add.mp hb, Matrix.mul_add, Matrix.mul_one]
    abel

/-- Necessity uses the four stable blocks of the actual inverse to recover
a stable normalized graph `[S; T]` and the parameter `Yt T - Xt S`. -/
theorem exists_youla (hk : InternallyStabilizes P K) :
    ∃ Q : RatMatrix m p, StableMatrix Q ∧ NonsingularAtInfinity (f.X - f.N * Q) ∧
      K = (f.Y - f.M * Q) * (f.X - f.N * Q)⁻¹ := by
  obtain ⟨S, T, hs, ht, hkt, hb⟩ := h.normalized hk
  have hi := h.infinity_normalized hk.2.1 ht hkt hb
  obtain ⟨hy, hx⟩ := h.recover_graph hb
  refine ⟨f.Yt * T - f.Xt * S, (h.sYt.mul ht).sub (h.sXt.mul hs), hx.symm ▸ hi, ?_⟩
  rw [hx, hy, ← hkt, Matrix.mul_nonsing_inv_cancel_right _ _ hi.unit]

/-- Youla–Kučera parametrization of all internally stabilizing proper controllers. -/
theorem youla_iff :
    InternallyStabilizes P K ↔
      ∃ Q : RatMatrix m p, StableMatrix Q ∧ NonsingularAtInfinity (f.X - f.N * Q) ∧
        K = (f.Y - f.M * Q) * (f.X - f.N * Q)⁻¹ := by
  refine ⟨h.exists_youla, ?_⟩
  rintro ⟨Q, hq, hx, rfl⟩
  exact h.youla_stabilizes hq hx

theorem youla_left_iff :
    InternallyStabilizes P K ↔
      ∃ Q : RatMatrix m p, StableMatrix Q ∧ NonsingularAtInfinity (f.Xt - Q * f.Nt) ∧
        K = (f.Xt - Q * f.Nt)⁻¹ * (f.Yt - Q * f.Mt) := by
  rw [h.youla_iff]
  constructor
  · rintro ⟨Q, hq, hx, hk⟩
    exact ⟨Q, hq, (h.youla_denominators_iff hq).mp hx, hk.trans (h.youla_fractions hq hx)⟩
  · rintro ⟨Q, hq, ht, hk⟩
    have hx := (h.youla_denominators_iff hq).mpr ht
    exact ⟨Q, hq, hx, hk.trans (h.youla_fractions hq hx).symm⟩

/-- The normalized right fraction gives an unconditional existential form of
the unimodularity criterion, even when no controller factors are supplied. -/
theorem internallyStabilizes_iff_exists_unimodular :
    InternallyStabilizes P K ↔ ∃ (U : RatMatrix m p) (V : RatMatrix p p),
      RightCoprimeController K U V ∧ Unimodular (f.Mt * V - f.Nt * U) := by
  constructor
  · intro hk
    obtain ⟨S, T, hs, ht, hkt, hb⟩ := h.normalized hk
    have hi := h.infinity_normalized hk.2.1 ht hkt hb
    have hc : RightCoprimeController K S T :=
      ⟨hs, ht, hi, hkt, -f.Nt, f.Mt, h.sNt.neg, h.sMt, by
        rw [Matrix.neg_mul, neg_add_eq_sub, hb]⟩
    exact ⟨S, T, hc, (h.internallyStabilizes_iff_unimodular hc).mp hk⟩
  · rintro ⟨U, V, hc, hu⟩
    exact (h.internallyStabilizes_iff_unimodular hc).mpr hu

/-- The four maps from the additive inputs to the plant input and output.
Each displayed block is a constant minus a linear function of `Q`. -/
theorem closedLoop_affine (hq : StableMatrix Q) (hx : NonsingularAtInfinity (f.X - f.N * Q)) :
    (feedbackMatrix P (f.controller Q))⁻¹ =
      fromBlocks (f.M * f.Xt - f.M * Q * f.Nt) (f.Y * f.Mt - f.M * Q * f.Mt)
        (f.N * f.Xt - f.N * Q * f.Nt) (f.X * f.Mt - f.N * Q * f.Mt) := by
  have hg := h.shift hq
  have hkt : f.controller Q * (f.shift Q).X = (f.shift Q).Y :=
    Matrix.nonsing_inv_mul_cancel_right _ _ hx.unit
  have hi := hg.normalized_inverse hkt hg.identities.2.2.2
  rw [Matrix.inv_eq_right_inv hi, Matrix.fromBlocks_inj]
  simp only [YoulaFactors.shift, Matrix.sub_mul, sub_eq_iff_eq_add.mp h.reverse_identities.1,
    h.reverse_identities.2.2.1, add_sub_assoc, and_self]

end DoublyCoprime

end

end ControlPaperLib.RobustAndAdaptive

