import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Rat.Cast.Lemmas

/-! Exact rational certificate checks and their real-valued semantics. -/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open scoped BigOperators Matrix

structure RatLDLT (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  L : Matrix (Fin n) (Fin n) ℚ
  d : Fin n → ℚ

namespace RatLDLT

variable {n : ℕ} (c : RatLDLT n)

def isUnitLower : Bool :=
  ((List.finRange n).all fun i => decide (c.L i i = 1)) &&
    (List.finRange n).all fun i => (List.finRange n).all fun j => decide (i < j → c.L i j = 0)

def isDiagPos : Bool := decide (∀ i, 0 < c.d i)

def matchesFactorization : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (c.A i j = ∑ k, c.L i k * c.d k * c.L j k)

private theorem factors (h : c.matchesFactorization = true) :
    ∀ i j, c.A i j = ∑ k, c.L i k * c.d k * c.L j k := by
  simpa [matchesFactorization] using h

def verify : Bool := c.isUnitLower && c.isDiagPos && c.matchesFactorization

private theorem unpack (h : c.verify = true) :
    ((∀ i : Fin n, c.L i i = 1) ∧ (∀ i j : Fin n, i < j → c.L i j = 0)) ∧
      (∀ i, 0 < c.d i) ∧ c.matchesFactorization = true := by
  simpa [verify, isUnitLower, isDiagPos, and_assoc, imp_iff_not_or] using h

theorem quadForm_eq (h : c.matchesFactorization = true) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * ((c.A i j : ℝ) * x j) =
      ∑ k, (c.d k : ℝ) * (∑ i, (c.L i k : ℝ) * x i) ^ 2 := by
  have hf := c.factors h
  simp_rw [hf, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, x i * ((c.L i k * c.d k * c.L j k : ℝ) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem quadForm_nonneg (h : c.verify = true) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * ((c.A i j : ℝ) * x j) := by
  obtain ⟨_, hd, hf⟩ := c.unpack h
  rw [c.quadForm_eq hf]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast (hd k).le) (sq_nonneg _)

theorem quadForm_pos_of_ne_zero (h : c.verify = true) (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * ((c.A i j : ℝ) * x j) := by
  classical
  obtain ⟨⟨hdiag, htri⟩, hd, hf⟩ := c.unpack h
  rw [c.quadForm_eq hf]
  let s := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    by_contra hempty
    apply hx
    funext i
    by_contra hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := s.max' hs
  have hk : x k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hcol : ∑ i, (c.L i k : ℝ) * x i = x k := by
    rw [Finset.sum_eq_single k]
    · simp [hdiag]
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · simp [htri _ _ hlt]
      · have hz : x i = 0 := by
          by_contra hi
          exact hgt.not_ge (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
        simp [hz]
    · simp
  apply Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast (hd j).le) (sq_nonneg _))
  exact ⟨k, Finset.mem_univ _, hcol ▸ mul_pos (by exact_mod_cast hd k) (sq_pos_of_ne_zero hk)⟩

/-- The verified rational matrix interpreted over the reals. -/
def realMatrix : Matrix (Fin n) (Fin n) ℝ := c.A.map (↑)

private theorem dot_quad (x : Fin n → ℝ) :
    x ⬝ᵥ (c.realMatrix *ᵥ x) = ∑ i, ∑ j, x i * ((c.A i j : ℝ) * x j) := by
  simp [dotProduct, Matrix.mulVec, realMatrix, Finset.mul_sum]

/-- Strict Lyapunov inequalities and the Lie derivative identity for the linear field
`x ↦ F *ᵥ x`. Both quadratic forms are supplied as rational certificates. -/
theorem lyapunov (p m : RatLDLT n) (F : Matrix (Fin n) (Fin n) ℝ)
    (hp : p.verify = true) (hm : m.verify = true)
    (heq : m.realMatrix = -(Fᵀ * p.realMatrix + p.realMatrix * F))
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (p.realMatrix *ᵥ x) ∧
    2 * (x ⬝ᵥ (p.realMatrix *ᵥ (F *ᵥ x))) = -(x ⬝ᵥ (m.realMatrix *ᵥ x)) ∧
    2 * (x ⬝ᵥ (p.realMatrix *ᵥ (F *ᵥ x))) < 0 := by
  have hf := p.factors (p.unpack hp).2.2
  have hsym : p.realMatrixᵀ = p.realMatrix := by
    ext i j
    change (p.A j i : ℝ) = (p.A i j : ℝ)
    rw [hf j i, hf i j]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  have hswap := Matrix.dotProduct_transpose_mulVec p.realMatrix x (F *ᵥ x)
  rw [hsym] at hswap
  have hid : 2 * (x ⬝ᵥ (p.realMatrix *ᵥ (F *ᵥ x))) = -(x ⬝ᵥ (m.realMatrix *ᵥ x)) := by
    rw [heq, Matrix.neg_mulVec, dotProduct_neg, neg_neg, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm (p.realMatrix *ᵥ x) (F *ᵥ x), ← hswap,
      two_mul]
  refine ⟨(p.dot_quad x).symm ▸ p.quadForm_pos_of_ne_zero hp x hx, hid, ?_⟩
  rw [hid, m.dot_quad]
  exact neg_lt_zero.mpr (m.quadForm_pos_of_ne_zero hm x hx)

/-- Along a differentiable trajectory of the linear field, the derivative of the
certified Lyapunov function is the negative quadratic form, including at the origin. -/
theorem lyapunov_hasDerivAt (p m : RatLDLT n) (F : Matrix (Fin n) (Fin n) ℝ)
    (heq : m.realMatrix = -(Fᵀ * p.realMatrix + p.realMatrix * F))
    (u : ℝ → Fin n → ℝ) (t : ℝ)
    (hu : ∀ i, HasDerivAt (fun s => u s i) ((F *ᵥ u t) i) t) :
    HasDerivAt (fun s => u s ⬝ᵥ (p.realMatrix *ᵥ u s))
      (-(u t ⬝ᵥ (m.realMatrix *ᵥ u t))) t := by
  have hPu (i : Fin n) : HasDerivAt (fun s => (p.realMatrix *ᵥ u s) i)
      ((p.realMatrix *ᵥ (F *ᵥ u t)) i) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hu j).const_mul (p.realMatrix i j)
  rw [heq, Matrix.neg_mulVec, dotProduct_neg, neg_neg, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm (p.realMatrix *ᵥ u t) (F *ᵥ u t)]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hu i).mul (hPu i)

section
-- Let plain `decide` unfold Lean's exact rational operations in this example.
attribute [local semireducible] Rat.add Rat.mul Rat.inv

-- L = [[1, 0], [2, 1]], d = [1/2, 3], A = [[1/2, 1], [1, 5]].
example : (RatLDLT.mk (n := 2)
    (fun i j => if i = j then (if i = 0 then 1/2 else 5) else 1)
    (fun i j => if i = j then 1 else if j < i then 2 else 0)
    (fun i => if i = 0 then 1/2 else 3)).verify = true := by decide

end

end RatLDLT

structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

namespace RatInterval

def mem (I : RatInterval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (q : ℚ) : RatInterval := ⟨q, q, le_rfl⟩

def add (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.valid J.valid⟩

def neg (I : RatInterval) : RatInterval := ⟨-I.hi, -I.lo, neg_le_neg I.valid⟩

def sub (I J : RatInterval) : RatInterval := I.add J.neg

def mul (I J : RatInterval) : RatInterval :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d),
    (min_le_left ..).trans ((min_le_left a b).trans
      ((le_max_left a b).trans (le_max_left ..)))⟩

/-- Square the least and greatest absolute values attained on the interval. -/
def sq (I : RatInterval) : RatInterval :=
  let a := max 0 (max I.lo (-I.hi))
  let b := max |I.lo| |I.hi|
  have hb : 0 ≤ b := (abs_nonneg I.lo).trans (le_max_left ..)
  have hab : a ≤ b := max_le hb (max_le ((le_abs_self _).trans (le_max_left ..))
    ((neg_le_abs _).trans (le_max_right ..)))
  ⟨a ^ 2, b ^ 2, (sq_le_sq₀ (le_max_left ..) hb).mpr hab⟩

def scale (c : ℚ) (I : RatInterval) : RatInterval := (point c).mul I

def nonneg (I : RatInterval) : Bool := decide (0 ≤ I.lo)
def pos (I : RatInterval) : Bool := decide (0 < I.lo)
def nonpos (I : RatInterval) : Bool := decide (I.hi ≤ 0)
def neg_strict (I : RatInterval) : Bool := decide (I.hi < 0)

/-- Exact rational containment of a candidate inner interval. -/
def contains (outer inner : RatInterval) : Bool :=
  decide (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi)

theorem contains_sound {outer inner : RatInterval} {x : ℝ}
    (h : outer.contains inner = true) (hx : inner.mem x) : outer.mem x := by
  have hh := of_decide_eq_true h
  exact ⟨(Rat.cast_le.mpr hh.1).trans hx.1, hx.2.trans (Rat.cast_le.mpr hh.2)⟩

variable {I J : RatInterval} {x y : ℝ}

theorem mem_point (c : ℚ) : (point c).mem (c : ℝ) := ⟨le_rfl, le_rfl⟩

theorem mem_add (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  simpa only [mem, add, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem mem_neg (hx : I.mem x) : I.neg.mem (-x) := by
  simpa only [mem, neg, Rat.cast_neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem mem_sub (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  simpa only [sub, sub_eq_add_neg] using mem_add hx (mem_neg hy)

private theorem mem_mul_right {a b t z l u : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : l ≤ a * z ∧ a * z ≤ u) (hb : l ≤ b * z ∧ b * z ≤ u) :
    l ≤ t * z ∧ t * z ≤ u := by
  rcases le_total 0 z with hz | hz
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hat hz),
      (mul_le_mul_of_nonneg_right htb hz).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right htb hz),
      (mul_le_mul_of_nonpos_right hat hz).trans ha.2⟩

theorem mem_mul (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  simp only [mem, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  apply mem_mul_right hx.1 hx.2
  all_goals
    rw [mul_comm _ y]
    apply mem_mul_right hy.1 hy.2 <;>
      simp [mul_comm (J.lo : ℝ), mul_comm (J.hi : ℝ), min_le_iff, le_max_iff]

theorem mem_sq (hx : I.mem x) : I.sq.mem (x ^ 2) := by
  simp only [sq, mem, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, Rat.cast_neg, Rat.cast_abs]
  have hl : max 0 (max (I.lo : ℝ) (-I.hi : ℝ)) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
      ((neg_le_neg hx.2).trans (neg_le_abs _)))
  have hu : |x| ≤ max |(I.lo : ℝ)| |(I.hi : ℝ)| := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg ((neg_le_abs (I.lo : ℝ)).trans (le_max_left ..))).trans
      (by simpa using hx.1), hx.2.trans ((le_abs_self _).trans (le_max_right ..))⟩
  rw [← sq_abs x]
  exact ⟨(sq_le_sq₀ (le_max_left ..) (abs_nonneg _)).mpr hl,
    (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg x).trans hu)).mpr hu⟩

theorem mem_scale (c : ℚ) (hx : I.mem x) : (scale c I).mem ((c : ℝ) * x) :=
  mem_mul (mem_point c) hx

theorem nonneg_sound (h : I.nonneg = true) (hx : I.mem x) : 0 ≤ x :=
  (Rat.cast_nonneg.mpr (of_decide_eq_true h)).trans hx.1

theorem pos_sound (h : I.pos = true) (hx : I.mem x) : 0 < x :=
  (Rat.cast_pos.mpr (of_decide_eq_true h)).trans_le hx.1

theorem nonpos_sound (h : I.nonpos = true) (hx : I.mem x) : x ≤ 0 :=
  hx.2.trans (Rat.cast_nonpos.mpr (of_decide_eq_true h))

theorem neg_strict_sound (h : I.neg_strict = true) (hx : I.mem x) : x < 0 :=
  hx.2.trans_lt (Rat.cast_lt_zero.mpr (of_decide_eq_true h))

end RatInterval

abbrev RatBox (n : ℕ) := Fin n → RatInterval

def RatBox.mem {n : ℕ} (B : RatBox n) (x : Fin n → ℝ) : Prop := ∀ i, (B i).mem (x i)

structure RatSOSCert (k : ℕ) (X : Type*) where
  weights : Fin k → ℚ
  terms : Fin k → X → ℝ

namespace RatSOSCert

variable {k : ℕ} {X : Type*} (c : RatSOSCert k X)

def verifyWeights : Bool := (List.finRange k).all fun i => decide (0 ≤ c.weights i)

noncomputable def eval (x : X) : ℝ := ∑ i, (c.weights i : ℝ) * (c.terms i x) ^ 2

theorem eval_nonneg (h : c.verifyWeights = true) (x : X) : 0 ≤ c.eval x := by
  have hw : ∀ i, 0 ≤ c.weights i := by simpa [verifyWeights] using h
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (hw i)) (sq_nonneg _)

theorem certify_nonneg_of_eq {f : X → ℝ} (hf : ∀ x, f x = c.eval x)
    (h : c.verifyWeights = true) (x : X) : 0 ≤ f x :=
  hf x ▸ c.eval_nonneg h x

end RatSOSCert

theorem RatGramSOS.eval_nonneg {n : ℕ} {X : Type*} (c : RatLDLT n)
    (h : c.verify = true) (φ : X → Fin n → ℝ) (x : X) :
    0 ≤ ∑ i, ∑ j, φ x i * (c.A i j : ℝ) * φ x j := by
  simpa only [mul_assoc] using c.quadForm_nonneg h (φ x)

end ControlPaperLib.CertificateCheckers
