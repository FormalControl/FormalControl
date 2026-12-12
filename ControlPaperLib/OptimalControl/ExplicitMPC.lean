import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.OptimalControl.BellmanAndMPC
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.LocallyFinite

/-!
# Explicit linear model predictive control

Fourier–Motzkin elimination supplies both the feasible parameter polyhedron and
the alternative used to derive the KKT multipliers. Minimal supporting row sets
give a finite closed cover even when the full tight row set is dependent.

The decision-dependent part of the cost alone need not have a convex value
function. The state-only term is retained for the convexity theorem and for
the finite-horizon specialization.
-/

set_option autoImplicit false

namespace ControlPaperLib.OptimalControl

noncomputable section

open Matrix Set Filter Topology

variable {n p q m N : ℕ}

/-- A polyhedron given by a finite list of closed linear half-spaces. -/
def IsPolyhedron (s : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (a : Fin k → Fin n → ℝ) (b : Fin k → ℝ),
    s = {x | ∀ i, a i ⬝ᵥ x ≤ b i}

private theorem poly_of_rows {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) ℝ)
    (b : ι → ℝ) : IsPolyhedron {x | A *ᵥ x ≤ b} := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun i => A (e i), b ∘ e, Set.ext fun x =>
    e.surjective.forall (p := fun i => A i ⬝ᵥ x ≤ b i)⟩

theorem IsPolyhedron.closed_convex {s : Set (Fin n → ℝ)} (h : IsPolyhedron s) :
    IsClosed s ∧ Convex ℝ s := by
  obtain ⟨k, a, b, rfl⟩ := h
  let A : Matrix (Fin k) (Fin n) ℝ := of a
  change IsClosed {x | A *ᵥ x ≤ b} ∧ Convex ℝ {x | A *ᵥ x ≤ b}
  exact ⟨isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const,
    convex_halfSpace_le A.mulVecLin.isLinear _⟩

section Elimination

variable {ι : Type} [Fintype ι]

private theorem scalar_bounds (c b : ι → ℝ) :
    (∃ t : ℝ, ∀ i, c i * t ≤ b i) ↔
    (∀ i, c i = 0 → 0 ≤ b i) ∧
      ∀ i j, c i < 0 → 0 < c j → b i / c i ≤ b j / c j := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi => by simpa [hi] using ht i, fun i j hi hj => ?_⟩
    exact ((div_le_iff_of_neg hi).mpr (by rw [mul_comm]; exact ht i)).trans
      ((le_div_iff₀ hj).mpr (by rw [mul_comm]; exact ht j))
  rintro ⟨hz, hp⟩
  have bound : ∃ t : ℝ, (∀ i, c i < 0 → b i / c i ≤ t) ∧
      ∀ i, 0 < c i → t ≤ b i / c i := by
    by_cases h : Nonempty {i // c i < 0}
    · obtain ⟨i, hi⟩ := Finite.exists_max (fun i : {i // c i < 0} => b i / c i)
      exact ⟨_, fun j hj => hi ⟨j, hj⟩, fun j hj => hp i j i.property hj⟩
    · obtain ⟨t, ht⟩ := Finite.exists_ge (fun j : {j // 0 < c j} => b j / c j)
      exact ⟨t, fun i hi => (h ⟨⟨i, hi⟩⟩).elim, fun j hj => ht ⟨j, hj⟩⟩
  obtain ⟨t, hl, hu⟩ := bound
  refine ⟨t, fun i => ?_⟩
  rw [mul_comm]
  rcases lt_trichotomy (c i) 0 with hi | hi | hi
  · exact (div_le_iff_of_neg hi).mp (hl i hi)
  · simpa [hi] using hz i hi
  · exact (le_div_iff₀ hi).mp (hu i hi)

private theorem eliminate_scalar (c : ι → ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (D : Matrix κ ι ℝ),
      ∀ b, (∃ t : ℝ, ∀ i, c i * t ≤ b i) ↔ 0 ≤ D *ᵥ b := by
  classical
  let κ := {i // c i = 0} ⊕ ({i // c i < 0} × {j // 0 < c j})
  let row : κ → (ι → ℝ) →ₗ[ℝ] ℝ
    | .inl i => LinearMap.proj i.val
    | .inr (i, j) => (c j)⁻¹ • LinearMap.proj j.val - (c i)⁻¹ • LinearMap.proj i.val
  refine ⟨κ, inferInstance, LinearMap.toMatrix' (LinearMap.pi row), fun b => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, scalar_bounds]
  constructor
  · rintro ⟨hz, hp⟩ (i | ⟨i, j⟩)
    · exact hz i i.property
    · simpa only [Pi.zero_apply, LinearMap.pi_apply, row, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, sub_nonneg, div_eq_inv_mul]
        using hp i j i.property j.property
  · intro h
    refine ⟨fun i hi => h (.inl ⟨i, hi⟩), fun i j hi hj => ?_⟩
    simpa only [Pi.zero_apply, LinearMap.pi_apply, row, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, sub_nonneg, div_eq_inv_mul]
      using h (.inr (⟨i, hi⟩, ⟨j, hj⟩))

/-- Eliminate all decision coordinates by pairing lower and upper bounds.
The same finite matrix of inequalities works for every right hand side. -/
theorem fourierMotzkin (A : Matrix ι (Fin p) ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (D : Matrix κ ι ℝ),
      ∀ b, (∃ z, A *ᵥ z ≤ b) ↔ 0 ≤ D *ᵥ b := by
  induction p generalizing ι with
  | zero =>
    classical
    refine ⟨ι, inferInstance, 1, fun b => ?_⟩
    simp [Pi.le_def]
  | succ p ih =>
    let B : Matrix ι (Fin p) ℝ := of fun i j => A i j.succ
    obtain ⟨κ, inst, D, hd⟩ := eliminate_scalar (fun i => A i 0)
    obtain ⟨τ, it, E, he⟩ := ih (D * B)
    refine ⟨τ, it, E * D, fun b => ?_⟩
    rw [← mulVec_mulVec, ← he]
    have step (y : Fin p → ℝ) :
        (D * B) *ᵥ y ≤ D *ᵥ b ↔ ∃ t, A *ᵥ Fin.cons t y ≤ b := by
      rw [← mulVec_mulVec, ← sub_nonneg, ← mulVec_sub, ← hd]
      simp only [Pi.le_def, Pi.sub_apply, le_sub_iff_add_le, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, B, of_apply]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨Fin.tail z, (step _).mpr ⟨z 0, by rwa [Fin.cons_self_tail]⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := (step y).mp hy
      exact ⟨_, ht⟩

private theorem alternative (A : Matrix ι (Fin p) ℝ) (b : ι → ℝ)
    (h : ¬ ∃ z, A *ᵥ z ≤ b) :
    ∃ w : ι → ℝ, 0 ≤ w ∧ w ⬝ᵥ b < 0 ∧ ∀ z, w ⬝ᵥ (A *ᵥ z) = 0 := by
  classical
  obtain ⟨κ, _, D, hd⟩ := fourierMotzkin A
  rw [hd] at h
  simp only [Pi.le_def, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨D i, fun j => ?_, hi, fun z => ?_⟩
  · have hj : (0 : ι → ℝ) ≤ Pi.single j 1 := by
      intro k
      by_cases hk : k = j <;> simp [hk]
    have hw : 0 ≤ D i ⬝ᵥ Pi.single j 1 :=
      (hd _).mp ⟨0, by rwa [mulVec_zero]⟩ i
    simpa only [Pi.zero_apply, dotProduct_single, mul_one] using hw
  · have hw (y : Fin p → ℝ) : 0 ≤ D i ⬝ᵥ (A *ᵥ y) := (hd _).mp ⟨y, le_rfl⟩ i
    exact le_antisymm (by simpa only [mulVec_neg, dotProduct_neg, neg_nonneg] using hw (-z))
      (hw z)

private theorem multipliers (A : Matrix ι (Fin p) ℝ) (g : Fin p → ℝ)
    (h : ∀ d, A *ᵥ d ≤ 0 → 0 ≤ g ⬝ᵥ d) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ g + Aᵀ *ᵥ μ = 0 := by
  let B : Matrix (Option ι) (Fin p) ℝ := of fun i => i.elim g (fun j => A j)
  let b : Option ι → ℝ := fun i => i.elim (-1) (fun _ => 0)
  have bad : ¬ ∃ d, B *ᵥ d ≤ b := by
    rintro ⟨d, hd⟩
    have h1 := h d (fun i => hd (some i))
    have h2 : g ⬝ᵥ d ≤ -1 := hd none
    linarith
  obtain ⟨w, hw, hb, he⟩ := alternative B b bad
  have hp : 0 < w none := by
    simpa [dotProduct, Fintype.sum_option, b] using hb
  let v := fun i => w (some i)
  refine ⟨(w none)⁻¹ • v, fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hw (some i)), ?_⟩
  apply dotProduct_eq_zero
  intro d
  rw [add_dotProduct, dotProduct_comm (Aᵀ *ᵥ _), dotProduct_transpose_mulVec, smul_dotProduct,
    smul_eq_mul, ← div_eq_inv_mul, add_div' _ _ _ hp.ne']
  have hh : w none * (g ⬝ᵥ d) + v ⬝ᵥ (A *ᵥ d) = 0 := by
    simpa only [dotProduct, Fintype.sum_option, B, Matrix.mulVec, of_apply, Option.elim_none,
      Option.elim_some, v] using he d
  rw [mul_comm, hh, zero_div]

end Elimination

/-- A strictly convex multiparametric quadratic program in condensed form. -/
structure ParametricQP (n p q : ℕ) where
  H : Matrix (Fin p) (Fin p) ℝ
  F : Matrix (Fin n) (Fin p) ℝ
  G : Matrix (Fin q) (Fin p) ℝ
  W : Fin q → ℝ
  S : Matrix (Fin q) (Fin n) ℝ
  positive : H.PosDef

namespace ParametricQP

variable (P : ParametricQP n p q)

def feasible (x : Fin n → ℝ) (z : Fin p → ℝ) : Prop := P.G *ᵥ z ≤ P.W + P.S *ᵥ x

def domain : Set (Fin n → ℝ) := {x | ∃ z, P.feasible x z}

def cost (x : Fin n → ℝ) (z : Fin p → ℝ) : ℝ :=
  (1 / 2) * (z ⬝ᵥ (P.H *ᵥ z)) + x ⬝ᵥ (P.F *ᵥ z)

def optimal (x : Fin n → ℝ) (z : Fin p → ℝ) : Prop :=
  P.feasible x z ∧ ∀ y, P.feasible x y → P.cost x z ≤ P.cost x y

theorem domain_polyhedron : IsPolyhedron P.domain := by
  obtain ⟨κ, _, D, hd⟩ := fourierMotzkin P.G
  have he : P.domain = {x | -(D * P.S) *ᵥ x ≤ D *ᵥ P.W} := by
    ext x
    simp only [domain, mem_ofPred_eq, feasible, hd, mulVec_add, neg_mulVec, ← mulVec_mulVec,
      neg_le_iff_add_nonneg]
  rw [he]
  exact poly_of_rows _ _

theorem domain_convex : Convex ℝ P.domain := P.domain_polyhedron.closed_convex.2

def gradient (x : Fin n → ℝ) (z : Fin p → ℝ) := P.H *ᵥ z + P.Fᵀ *ᵥ x

private theorem expansion (x : Fin n → ℝ) (z d : Fin p → ℝ) :
    P.cost x (z + d) = P.cost x z + P.gradient x z ⬝ᵥ d + (d ⬝ᵥ (P.H *ᵥ d)) / 2 := by
  have sym : P.Hᵀ = P.H := by simpa using P.positive.isHermitian.eq
  have cross := dotProduct_transpose_mulVec P.H z d
  rw [sym] at cross
  simp only [cost, gradient, mulVec_add, add_dotProduct, dotProduct_add, cross,
    dotProduct_comm (P.Fᵀ *ᵥ x), dotProduct_transpose_mulVec, dotProduct_comm (P.H *ᵥ z)]
  ring

private theorem positiveForm {d : Fin p → ℝ} (hd : d ≠ 0) : 0 < d ⬝ᵥ (P.H *ᵥ d) := by
  simpa only [star_trivial] using P.positive.dotProduct_mulVec_pos hd

private theorem tangent (x : Fin n → ℝ) (z y : Fin p → ℝ) :
    P.cost x z + P.gradient x z ⬝ᵥ (y - z) ≤ P.cost x y := by
  have h := P.expansion x z (y - z)
  rw [add_sub_cancel] at h
  have h0 : 0 ≤ (y - z) ⬝ᵥ (P.H *ᵥ (y - z)) := by
    simpa only [star_trivial] using P.positive.posSemidef.dotProduct_mulVec_nonneg (y - z)
  linarith

private theorem inv_cancel {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.PosDef) (v : ι → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit), one_mulVec]

/-- Tangent planes of slopes ±eᵢ bound every coordinate of a sublevel set. -/
private theorem exists_optimal {x : Fin n → ℝ} (hx : x ∈ P.domain) :
    ∃ z, P.optimal x z := by
  obtain ⟨z, hz⟩ := hx
  let w (a : Fin p → ℝ) := P.H⁻¹ *ᵥ (a - P.Fᵀ *ᵥ x)
  let b (a : Fin p → ℝ) := P.cost x z - P.cost x (w a) + a ⬝ᵥ w a
  have bound (y : Fin p → ℝ) (hy : P.cost x y ≤ P.cost x z) (a : Fin p → ℝ) :
      a ⬝ᵥ y ≤ b a := by
    have h := (P.tangent x (w a) y).trans hy
    have hgrad : P.gradient x (w a) = a := by
      dsimp only [gradient, w]
      rw [inv_cancel P.positive, sub_add_cancel]
    rw [hgrad, dotProduct_sub] at h
    dsimp only [b]
    linarith
  let lo := fun i => -b (Pi.single i (-1))
  let hi := fun i => b (Pi.single i 1)
  have box (y : Fin p → ℝ) (hy : P.cost x y ≤ P.cost x z) : y ∈ Icc lo hi := by
    constructor
    · intro i
      simpa only [lo, single_dotProduct, neg_one_mul, neg_le] using bound y hy (Pi.single i (-1))
    · intro i
      simpa only [hi, single_dotProduct, one_mul] using bound y hy (Pi.single i 1)
  have hc : IsClosed {y | P.feasible x y} :=
    isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
  have hf : Continuous (P.cost x) := by unfold cost; fun_prop
  obtain ⟨y, hy, hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn
    ⟨z, box z le_rfl, hz⟩ hf.continuousOn
  refine ⟨y, hy.2, fun v hv => ?_⟩
  rcases le_total (P.cost x v) (P.cost x z) with h | h
  · exact hmin ⟨box v h, hv⟩
  · exact (hmin ⟨box z le_rfl, hz⟩).trans h

/-- Tight rows at a feasible plan, including rows with zero multiplier. -/
def active (x : Fin n → ℝ) (z : Fin p → ℝ) : Finset (Fin q) :=
  Finset.univ.filter fun i => (P.G *ᵥ z) i = (P.W + P.S *ᵥ x) i

def rows (I : Finset (Fin q)) : Matrix I (Fin p) ℝ := of fun i => P.G i

def rhs (I : Finset (Fin q)) (x : Fin n → ℝ) : I → ℝ := fun i => (P.W + P.S *ᵥ x) i

/-- Linear independence of the selected constraint gradients. -/
def LICQ (I : Finset (Fin q)) : Prop := Function.Injective (P.rows I)ᵀ.mulVec

def KKT (x : Fin n → ℝ) (z : Fin p → ℝ) (I : Finset (Fin q)) (μ : I → ℝ) : Prop :=
  P.feasible x z ∧ P.rows I *ᵥ z = P.rhs I x ∧ 0 ≤ μ ∧
    P.gradient x z + (P.rows I)ᵀ *ᵥ μ = 0

private theorem no_descent {x : Fin n → ℝ} {z : Fin p → ℝ} (hz : P.optimal x z)
    (d : Fin p → ℝ) (hd : P.rows (P.active x z) *ᵥ d ≤ 0) :
    0 ≤ P.gradient x z ⬝ᵥ d := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, P.feasible x (z + t • d) := by
    unfold feasible
    simp only [mulVec_add, mulVec_smul, Pi.le_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply eventually_all.mpr
    intro i
    rcases (hz.1 i).eq_or_lt with hi | hi
    · have hdi : (P.G *ᵥ d) i ≤ 0 := hd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact hp.mono fun _ ht =>
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hdi)).trans hi.le
    · have hc : Continuous (fun t : ℝ => (P.G *ᵥ z) i + t * (P.G *ᵥ d) i) := by fun_prop
      exact ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
        (eventually_lt_nhds (show (P.G *ᵥ z) i + 0 * (P.G *ᵥ d) i <
          (P.W + P.S *ᵥ x) i by simpa using hi))).mono fun _ h => h.le
  by_contra! hn
  have hc : Continuous (fun t : ℝ => P.gradient x z ⬝ᵥ d + t * (d ⬝ᵥ (P.H *ᵥ d)) / 2) := by
    fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, P.gradient x z ⬝ᵥ d + t * (d ⬝ᵥ (P.H *ᵥ d)) / 2 < 0 :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (eventually_lt_nhds (by simpa using hn))
  obtain ⟨t, ht, hfeas, hde⟩ := (hp.and (hf.and he)).exists
  have h := hz.2 _ hfeas
  rw [P.expansion, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  linarith only [h, mul_neg_of_pos_of_neg ht hde]

private theorem strict_minimum {x : Fin n → ℝ} {z : Fin p → ℝ} {I : Finset (Fin q)}
    {μ : I → ℝ} (hk : P.KKT x z I μ) (y : Fin p → ℝ)
    (hy : ∀ i : I, (P.G *ᵥ y) i ≤ (P.W + P.S *ᵥ x) i) (hne : y ≠ z) :
    P.cost x z < P.cost x y := by
  have hd : P.rows I *ᵥ (y - z) ≤ 0 := by
    rw [mulVec_sub, hk.2.1, sub_nonpos]
    exact hy
  have hg : 0 ≤ P.gradient x z ⬝ᵥ (y - z) := by
    rw [eq_neg_of_add_eq_zero_left hk.2.2.2, neg_dotProduct, neg_nonneg,
      dotProduct_comm, dotProduct_transpose_mulVec]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hk.2.2.1 i) (hd i)
  have h := P.expansion x z (y - z)
  rw [add_sub_cancel] at h
  linarith only [h, hg, P.positiveForm (sub_ne_zero.mpr hne)]

/-- Necessary and sufficient optimality conditions, without a constraint qualification. -/
theorem optimal_iff_kkt (x : Fin n → ℝ) (z : Fin p → ℝ) :
    P.optimal x z ↔ ∃ (I : Finset (Fin q)) (μ : I → ℝ), P.KKT x z I μ := by
  constructor
  · intro hz
    obtain ⟨μ, hμ, he⟩ := multipliers _ _ (P.no_descent hz)
    exact ⟨_, μ, hz.1, funext fun i => (Finset.mem_filter.mp i.property).2, hμ, he⟩
  · rintro ⟨I, μ, hk⟩
    refine ⟨hk.1, fun y hy => ?_⟩
    rcases eq_or_ne y z with rfl | hn
    · exact le_rfl
    · exact (P.strict_minimum hk y (fun i => hy i) hn).le

theorem exists_unique_optimal {x : Fin n → ℝ} (hx : x ∈ P.domain) :
    ∃! z, P.optimal x z := by
  obtain ⟨z, hz⟩ := P.exists_optimal hx
  obtain ⟨I, μ, hk⟩ := (P.optimal_iff_kkt x z).mp hz
  exact ⟨z, hz, fun y hy => by
    by_contra hn
    exact (P.strict_minimum hk y (fun i => hy.1 i) hn).not_ge (hy.2 _ hz.1)⟩

/-- The optimizer, extended by zero outside the feasible domain. -/
def optimizer (x : Fin n → ℝ) : Fin p → ℝ := by
  classical
  exact if hx : x ∈ P.domain then (P.exists_unique_optimal hx).choose else 0

theorem optimizer_optimal {x : Fin n → ℝ} (hx : x ∈ P.domain) :
    P.optimal x (P.optimizer x) := by
  rw [optimizer, dite_eq_left hx]
  exact (P.exists_unique_optimal hx).choose_spec.1

theorem optimizer_eq {x : Fin n → ℝ} {z : Fin p → ℝ} (hz : P.optimal x z) :
    P.optimizer x = z :=
  (P.exists_unique_optimal ⟨z, hz.1⟩).unique (P.optimizer_optimal ⟨z, hz.1⟩) hz

def value (x : Fin n → ℝ) := P.cost x (P.optimizer x)

private theorem reduce_weights {ι : Type} [Fintype ι] (A : Matrix ι (Fin p) ℝ)
    (h : ¬ Function.Injective Aᵀ.mulVec) (μ : ι → ℝ) (hm : 0 ≤ μ) :
    ∃ (ν : ι → ℝ) (i : ι), 0 ≤ ν ∧ ν i = 0 ∧ Aᵀ *ᵥ ν = Aᵀ *ᵥ μ := by
  have ker : ∃ d : ι → ℝ, Aᵀ *ᵥ d = 0 ∧ ∃ i, 0 < d i := by
    unfold Function.Injective at h
    push Not at h
    obtain ⟨v, w, he, hn⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    rcases hi.lt_or_gt with hi | hi
    · exact ⟨w - v, by rw [mulVec_sub, he, sub_self], i, sub_pos.mpr hi⟩
    · exact ⟨v - w, by rw [mulVec_sub, he, sub_self], i, sub_pos.mpr hi⟩
  obtain ⟨d, hd, i, hi⟩ := ker
  have : Nonempty {j // 0 < d j} := ⟨i, hi⟩
  obtain ⟨j, hj⟩ := Finite.exists_min fun j : {j // 0 < d j} => μ j / d j
  let t := μ j / d j
  refine ⟨μ - t • d, j, fun k => ?_, ?_, by rw [mulVec_sub, mulVec_smul, hd, smul_zero, sub_zero]⟩
  · change 0 ≤ μ k - t * d k
    apply sub_nonneg.mpr
    rcases le_or_gt (d k) 0 with hk | hk
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hm j) j.property.le) hk).trans (hm k)
    · exact (le_div_iff₀ hk).mp (hj ⟨k, hk⟩)
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ j.property.ne').symm

/-- Select a minimal subset of tight rows ruling out strict descent.
A dependence would permit removing a row by shifting the dual weights. -/
private theorem independent_kkt {x : Fin n → ℝ} {z : Fin p → ℝ} (hz : P.optimal x z) :
    ∃ (I : Finset (Fin q)) (μ : I → ℝ), P.LICQ I ∧ P.KKT x z I μ := by
  let good := fun I : Finset (Fin q) => I ⊆ P.active x z ∧
    ∀ d, P.rows I *ᵥ d ≤ 0 → 0 ≤ P.gradient x z ⬝ᵥ d
  have : Nonempty {I // good I} := ⟨P.active x z, Finset.Subset.refl _, P.no_descent hz⟩
  obtain ⟨⟨I, hI, hn⟩, hmin⟩ := Finite.exists_min fun J : {I // good I} => J.val.card
  obtain ⟨μ, hm, he⟩ := multipliers _ _ hn
  refine ⟨I, μ, ?_, hz.1, funext fun i => (Finset.mem_filter.mp (hI i.property)).2, hm, he⟩
  by_contra h
  obtain ⟨ν, i, hv, hi, heq⟩ := reduce_weights _ h μ hm
  have smaller : good (I.erase i.val) := by
    refine ⟨(Finset.erase_subset _ _).trans hI, fun d hd => ?_⟩
    rw [eq_neg_of_add_eq_zero_left he, ← heq, neg_dotProduct, neg_nonneg, dotProduct_comm,
      dotProduct_transpose_mulVec]
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j = i
    · simp [hj, hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (hv j)
        (hd ⟨j.val, Finset.mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.property⟩⟩)
  exact (Finset.card_lt_card (Finset.erase_ssubset i.property)).not_ge (hmin ⟨_, smaller⟩)

section Regions

variable (I : Finset (Fin q))

def schur := P.rows I * P.H⁻¹ * (P.rows I)ᵀ

theorem schur_posDef (hI : P.LICQ I) : (P.schur I).PosDef := by
  simpa only [schur, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    P.positive.inv.conjTranspose_mul_mul_same (B := (P.rows I)ᵀ) hI

/-- Affine dual solution of the selected equality-constrained problem. -/
def dualLaw (x : Fin n → ℝ) :=
  -((P.schur I)⁻¹ *ᵥ (P.rhs I x + P.rows I *ᵥ (P.H⁻¹ *ᵥ (P.Fᵀ *ᵥ x))))

/-- Affine primal solution of the selected equality-constrained problem. -/
def primalLaw (x : Fin n → ℝ) :=
  -(P.H⁻¹ *ᵥ (P.Fᵀ *ᵥ x + (P.rows I)ᵀ *ᵥ P.dualLaw I x))

theorem dual_affine : ∃ (L : Matrix I (Fin n) ℝ) (l : I → ℝ),
    ∀ x, P.dualLaw I x = L *ᵥ x + l := by
  let T : Matrix I (Fin n) ℝ := of fun i => P.S i
  let b : I → ℝ := fun i => P.W i
  refine ⟨-((P.schur I)⁻¹ * (T + P.rows I * P.H⁻¹ * P.Fᵀ)), -((P.schur I)⁻¹ *ᵥ b),
    fun x => ?_⟩
  have hr : P.rhs I x = b + T *ᵥ x := rfl
  simp only [dualLaw, hr, neg_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_add]
  abel

theorem primal_affine : ∃ (K : Matrix (Fin p) (Fin n) ℝ) (k : Fin p → ℝ),
    ∀ x, P.primalLaw I x = K *ᵥ x + k := by
  obtain ⟨L, l, hl⟩ := P.dual_affine I
  refine ⟨-(P.H⁻¹ * (P.Fᵀ + (P.rows I)ᵀ * L)), -(P.H⁻¹ *ᵥ ((P.rows I)ᵀ *ᵥ l)),
    fun x => ?_⟩
  simp only [primalLaw, hl, neg_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_add]
  abel

theorem law_equations (hI : P.LICQ I) (x : Fin n → ℝ) :
    P.gradient x (P.primalLaw I x) + (P.rows I)ᵀ *ᵥ P.dualLaw I x = 0 ∧
    P.rows I *ᵥ P.primalLaw I x = P.rhs I x := by
  constructor
  · rw [gradient, primalLaw, mulVec_neg, inv_cancel P.positive]
    abel
  · have he : P.schur I *ᵥ P.dualLaw I x =
        -(P.rhs I x + P.rows I *ᵥ (P.H⁻¹ *ᵥ (P.Fᵀ *ᵥ x))) := by
      rw [dualLaw, mulVec_neg, inv_cancel (P.schur_posDef I hI)]
    simp only [schur, ← mulVec_mulVec] at he
    rw [primalLaw, mulVec_neg, mulVec_add, mulVec_add, he]
    abel

private theorem solve_kkt (hI : P.LICQ I) {x : Fin n → ℝ} {z : Fin p → ℝ}
    {μ : I → ℝ} (hk : P.KKT x z I μ) :
    z = P.primalLaw I x ∧ μ = P.dualLaw I x := by
  have hs : z = -(P.H⁻¹ *ᵥ (P.Fᵀ *ᵥ x + (P.rows I)ᵀ *ᵥ μ)) := by
    apply P.positive.mulVec_injective
    rw [mulVec_neg, inv_cancel P.positive, ← add_eq_zero_iff_eq_neg, ← add_assoc]
    exact hk.2.2.2
  have he : μ = P.dualLaw I x := by
    apply (P.schur_posDef I hI).mulVec_injective
    rw [dualLaw, mulVec_neg, inv_cancel (P.schur_posDef I hI), ← hk.2.1, hs]
    simp only [schur, ← mulVec_mulVec, mulVec_neg, mulVec_add]
    abel
  exact ⟨by rw [hs, he, primalLaw], he⟩

/-- Closed critical region. Zero multipliers and additional tight rows are
allowed on shared faces. The covering family uses independent index sets. -/
def region : Set (Fin n → ℝ) :=
  {x | P.feasible x (P.primalLaw I x) ∧ 0 ≤ P.dualLaw I x}

theorem region_polyhedron : IsPolyhedron (P.region I) := by
  obtain ⟨K, k, hk⟩ := P.primal_affine I
  obtain ⟨L, l, hl⟩ := P.dual_affine I
  let M := P.G * K - P.S
  let A : Matrix (Fin q ⊕ I) (Fin n) ℝ := of (Sum.elim (fun i => M i) (fun i => (-L) i))
  let b := Sum.elim (P.W - P.G *ᵥ k) l
  have he : P.region I = {x | A *ᵥ x ≤ b} := by
    ext x
    have hax : A *ᵥ x = Sum.elim (M *ᵥ x) ((-L) *ᵥ x) := by
      funext i
      cases i <;> rfl
    simp only [region, mem_ofPred_eq, feasible, hk, hl, hax, b, Sum.elim_le_elim_iff, M,
      sub_mulVec, ← mulVec_mulVec, neg_mulVec, mulVec_add, neg_le_iff_add_nonneg]
    rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
    simp [add_comm]
  rw [he]
  exact poly_of_rows _ _

theorem region_closed_convex : IsClosed (P.region I) ∧ Convex ℝ (P.region I) :=
  (P.region_polyhedron I).closed_convex

theorem region_kkt (hI : P.LICQ I) {x : Fin n → ℝ} (hx : x ∈ P.region I) :
    P.KKT x (P.primalLaw I x) I (P.dualLaw I x) :=
  ⟨hx.1, (P.law_equations I hI x).2, hx.2, (P.law_equations I hI x).1⟩

theorem optimizer_on_region (hI : P.LICQ I) {x : Fin n → ℝ} (hx : x ∈ P.region I) :
    P.optimizer x = P.primalLaw I x :=
  P.optimizer_eq ((P.optimal_iff_kkt _ _).mpr ⟨_, _, P.region_kkt I hI hx⟩)

/-- A finite polyhedral cover, including programs with redundant constraints. -/
theorem region_cover :
    P.domain = ⋃ J : {J : Finset (Fin q) // P.LICQ J}, P.region J.val := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨J, μ, hj, hk⟩ := P.independent_kkt (P.optimizer_optimal hx)
    obtain ⟨hz, hm⟩ := P.solve_kkt J hj hk
    exact ⟨⟨J, hj⟩, hz ▸ hk.1, hm ▸ hk.2.2.1⟩
  · rintro ⟨J, hx⟩
    exact ⟨_, hx.1⟩

/-- With LICQ on the full active set, it indexes a region containing the point. -/
theorem full_active_region {x : Fin n → ℝ} (hx : x ∈ P.domain)
    (h : P.LICQ (P.active x (P.optimizer x))) :
    x ∈ P.region (P.active x (P.optimizer x)) := by
  have hz := P.optimizer_optimal hx
  obtain ⟨μ, hm, he⟩ := multipliers _ _ (P.no_descent hz)
  obtain ⟨h1, h2⟩ := P.solve_kkt _ h (z := P.optimizer x) (x := x) (μ := μ)
    ⟨hz.1, funext fun i => (Finset.mem_filter.mp i.property).2, hm, he⟩
  exact ⟨h1 ▸ hz.1, h2 ▸ hm⟩

theorem optimizer_continuous : ContinuousOn P.optimizer P.domain := by
  rw [P.region_cover]
  apply (locallyFinite_of_finite _).continuousOn_iUnion
  · exact fun J => (P.region_closed_convex J.val).1
  · intro J
    obtain ⟨K, k, hk⟩ := P.primal_affine J.val
    have hc : Continuous (fun x => K *ᵥ x + k) := by fun_prop
    exact hc.continuousOn.congr fun x hx =>
      (P.optimizer_on_region J.val J.property hx).trans (hk x)

end Regions

/-- Restore the state-only quadratic term discarded in the condensed optimizer. -/
def totalValue (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (C *ᵥ x) + P.value x

/-- Exact quadratic coefficients on each critical region. -/
theorem quadratic_on_region (I : Finset (Fin q)) (hI : P.LICQ I)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (D : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ),
      ∀ x ∈ P.region I, P.totalValue C x = x ⬝ᵥ (D *ᵥ x) + x ⬝ᵥ d + c := by
  obtain ⟨K, k, hk⟩ := P.primal_affine I
  refine ⟨C + (1 / 2 : ℝ) • (Kᵀ * P.H * K) + P.F * K,
    Kᵀ *ᵥ (P.H *ᵥ k) + P.F *ᵥ k, k ⬝ᵥ (P.H *ᵥ k) / 2, fun x hx => ?_⟩
  have sym : P.Hᵀ = P.H := by simpa using P.positive.isHermitian.eq
  have h := dotProduct_transpose_mulVec P.H k (K *ᵥ x)
  rw [sym] at h
  simp only [totalValue, value, P.optimizer_on_region I hI hx, hk, cost, mulVec_add,
    add_dotProduct, dotProduct_add, add_mulVec, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec, h,
    dotProduct_comm (P.H *ᵥ k), dotProduct_comm (P.H *ᵥ (K *ᵥ x))]
  ring

theorem value_quadratic_on_region (I : Finset (Fin q)) (hI : P.LICQ I) :
    ∃ (D : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ),
      ∀ x ∈ P.region I, P.value x = x ⬝ᵥ (D *ᵥ x) + x ⬝ᵥ d + c := by
  simpa only [totalValue, zero_mulVec, dotProduct_zero, zero_add] using
    P.quadratic_on_region I hI 0

private theorem feasible_mix {x y : Fin n → ℝ} {u v : Fin p → ℝ}
    (hu : P.feasible x u) (hv : P.feasible y v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.feasible (a • x + b • y) (a • u + b • v) := by
  unfold feasible
  simp only [mulVec_add, mulVec_smul]
  have h := add_le_add (smul_le_smul_of_nonneg_left hu ha) (smul_le_smul_of_nonneg_left hv hb)
  rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h

private theorem jensen_identity (C : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) (u v : Fin p → ℝ) (a b : ℝ) (hab : a + b = 1) :
    let J := fun x u => x ⬝ᵥ (C *ᵥ x) + P.cost x u
    a * J x u + b * J y v - J (a • x + b • y) (a • u + b • v) =
      a * b * J (x - y) (u - v) := by
  rw [show b = 1 - a by linarith]
  simp only [cost, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Joint positive semidefiniteness of the complete quadratic cost ensures
convexity of the optimal value on the projected feasible domain. -/
theorem totalValue_convex (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ x u, 0 ≤ x ⬝ᵥ (C *ᵥ x) + P.cost x u) :
    ConvexOn ℝ P.domain (P.totalValue C) := by
  refine ⟨P.domain_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  have hf := P.feasible_mix (P.optimizer_optimal hx).1 (P.optimizer_optimal hy).1 ha hb hab
  have hmin := (P.optimizer_optimal ⟨_, hf⟩).2 _ hf
  have hj := P.jensen_identity C x y (P.optimizer x) (P.optimizer y) a b hab
  have hn := mul_nonneg (mul_nonneg ha hb) (hC (x - y) (P.optimizer x - P.optimizer y))
  dsimp only [totalValue, value, smul_eq_mul]
  linarith only [hmin, hj, hn]

/-- Completing the square restores a convex piecewise quadratic value for
arbitrary cross terms, without changing the optimizer or its regions. -/
theorem completed_value :
    let C := (1 / 2 : ℝ) • (P.F * P.H⁻¹ * P.Fᵀ)
    IsPolyhedron P.domain ∧ Convex ℝ P.domain ∧ ConvexOn ℝ P.domain (P.totalValue C) ∧
      ∀ I, P.LICQ I → ∃ (D : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ),
        ∀ x ∈ P.region I, P.totalValue C x = x ⬝ᵥ (D *ᵥ x) + x ⬝ᵥ d + c := by
  refine ⟨P.domain_polyhedron, P.domain_convex, P.totalValue_convex _ ?_,
    fun I hI => P.quadratic_on_region I hI _⟩
  intro x u
  let w := P.H⁻¹ *ᵥ (P.Fᵀ *ᵥ x)
  have hw : P.H *ᵥ w = P.Fᵀ *ᵥ x := inv_cancel P.positive _
  have sym : P.Hᵀ = P.H := by simpa using P.positive.isHermitian.eq
  have cross := dotProduct_transpose_mulVec P.H w u
  rw [sym, hw, dotProduct_transpose_mulVec] at cross
  have h : 0 ≤ (u + w) ⬝ᵥ (P.H *ᵥ (u + w)) := by
    simpa only [star_trivial] using P.positive.posSemidef.dotProduct_mulVec_nonneg (u + w)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hw,
    dotProduct_transpose_mulVec, cross] at h
  simp only [cost, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec]
  dsimp only [w] at h
  linarith only [h]

/-- A finite closed polyhedral cover with explicit affine primal and dual laws
and a quadratic reduced value on every member. -/
theorem explicit_solution :
    (∀ x ∈ P.domain, ∃! z, P.optimal x z) ∧ ContinuousOn P.optimizer P.domain ∧
    P.domain = (⋃ I : {I : Finset (Fin q) // P.LICQ I}, P.region I.val) ∧
    ∀ I, P.LICQ I → IsPolyhedron (P.region I) ∧ IsClosed (P.region I) ∧
      Convex ℝ (P.region I) ∧
      ∃ (K : Matrix (Fin p) (Fin n) ℝ) (k : Fin p → ℝ)
        (L : Matrix I (Fin n) ℝ) (l : I → ℝ)
        (D : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ),
        ∀ x ∈ P.region I, P.optimizer x = K *ᵥ x + k ∧
          P.KKT x (P.optimizer x) I (L *ᵥ x + l) ∧
          P.value x = x ⬝ᵥ (D *ᵥ x) + x ⬝ᵥ d + c := by
  refine ⟨fun _ hx => P.exists_unique_optimal hx, P.optimizer_continuous, P.region_cover,
    fun I hI => ⟨P.region_polyhedron I, (P.region_closed_convex I).1,
      (P.region_closed_convex I).2, ?_⟩⟩
  obtain ⟨K, k, hk⟩ := P.primal_affine I
  obtain ⟨L, l, hl⟩ := P.dual_affine I
  obtain ⟨D, d, c, hd⟩ := P.value_quadratic_on_region I hI
  refine ⟨K, k, L, l, D, d, c, fun x hx =>
    ⟨(P.optimizer_on_region I hI hx).trans (hk x), ?_, hd x hx⟩⟩
  rw [P.optimizer_on_region I hI hx, ← hl]
  exact P.region_kkt I hI hx

theorem value_convex_of_zero_cross (hf : P.F = 0) : ConvexOn ℝ P.domain P.value := by
  have hC (x : Fin n → ℝ) (u : Fin p → ℝ) :
      0 ≤ x ⬝ᵥ ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) + P.cost x u := by
    have hn : 0 ≤ u ⬝ᵥ (P.H *ᵥ u) := by
      simpa only [star_trivial] using P.positive.posSemidef.dotProduct_mulVec_nonneg u
    simp only [cost, hf, zero_mulVec, dotProduct_zero, add_zero, zero_add]
    exact mul_nonneg (by norm_num) hn
  have he : P.totalValue 0 = P.value := by
    funext x
    simp [totalValue]
  rw [← he]
  exact P.totalValue_convex 0 hC

/-- In one dimension with H = F = 1 and no constraints, the reduced value
is -x²/2. Strict convexity in the decision alone cannot imply convexity in x. -/
theorem reduced_value_counterexample :
    ∃ P : ParametricQP 1 1 0, P.domain = univ ∧
      (∀ x, P.value x = -(x 0)^2 / 2) ∧ ¬ ConvexOn ℝ P.domain P.value := by
  let T : ParametricQP 1 1 0 := ⟨1, 1, 0, 0, 0, PosDef.one⟩
  have hf (x z) : T.feasible x z := fun i => Fin.elim0 i
  have hu : T.domain = univ := eq_univ_of_forall fun x => ⟨0, hf x 0⟩
  have hv (x : Fin 1 → ℝ) : T.value x = -(x 0)^2 / 2 := by
    have hz : T.optimal x (-x) := by
      refine ⟨hf _ _, fun y _ => ?_⟩
      simp [T, cost, dotProduct]
      nlinarith only [sq_nonneg (x 0 + y 0)]
    rw [value, T.optimizer_eq hz]
    simp [T, cost, dotProduct]
    ring
  refine ⟨T, hu, hv, fun h => ?_⟩
  have hc := @h.2 1 (by rw [hu]; trivial) (-1) (by rw [hu]; trivial)
    (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [hv] at hc

theorem empty_licq : P.LICQ ∅ := by
  intro v w _
  exact funext fun i => (Finset.notMem_empty _ i.property).elim

private theorem empty_dual (x : Fin n → ℝ) : P.dualLaw ∅ x = 0 :=
  funext fun i => (Finset.notMem_empty _ i.property).elim

theorem empty_law (x : Fin n → ℝ) :
    P.primalLaw ∅ x = -(P.H⁻¹ *ᵥ (P.Fᵀ *ᵥ x)) := by
  rw [primalLaw, empty_dual, mulVec_zero, add_zero]

/-- The open part where the unconstrained plan satisfies every row strictly. -/
def inactive : Set (Fin n → ℝ) :=
  {x | ∀ i, (P.G *ᵥ P.primalLaw ∅ x) i < (P.W + P.S *ᵥ x) i}

theorem inactive_subset : P.inactive ⊆ P.region ∅ :=
  fun x hx => ⟨fun i => (hx i).le, (P.empty_dual x).ge⟩

theorem origin_interior (hw : ∀ i, 0 < P.W i) :
    (0 : Fin n → ℝ) ∈ interior P.inactive ∧ (0 : Fin n → ℝ) ∈ interior (P.region ∅) := by
  have h : (0 : Fin n → ℝ) ∈ interior P.inactive := by
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), ∀ i, (P.G *ᵥ P.primalLaw ∅ x) i < (P.W + P.S *ᵥ x) i
    apply eventually_all.mpr
    intro i
    have h1 : Continuous fun x => (P.G *ᵥ P.primalLaw ∅ x) i := by
      simp only [empty_law]
      fun_prop
    have h2 : Continuous fun x => (P.W + P.S *ᵥ x) i := by fun_prop
    exact (isOpen_lt h1 h2).mem_nhds (by simp [empty_law, hw i])
  exact ⟨h, interior_mono P.inactive_subset h⟩

theorem inactive_no_tight {x : Fin n → ℝ} (hx : x ∈ P.inactive) :
    P.active x (P.optimizer x) = ∅ := by
  rw [P.optimizer_on_region _ P.empty_licq (P.inactive_subset hx)]
  exact Finset.eq_empty_of_forall_notMem fun i hi =>
    (hx i).ne (Finset.mem_filter.mp hi).2

theorem empty_region_eq_minimizer {x : Fin n → ℝ} (hx : x ∈ P.region ∅)
    {z : Fin p → ℝ} (hz : ∀ y, P.cost x z ≤ P.cost x y) : P.optimizer x = z := by
  rw [P.optimizer_on_region _ P.empty_licq hx]
  by_contra h
  exact (P.strict_minimum (P.region_kkt _ P.empty_licq hx) z
    (fun i => (Finset.notMem_empty _ i.property).elim) (Ne.symm h)).not_ge (hz _)

end ParametricQP

/-- LTI dynamics and the three weights of a finite-horizon quadratic cost. -/
structure LinearMPC (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  Q : Matrix (Fin n) (Fin n) ℝ
  R : Matrix (Fin m) (Fin m) ℝ
  terminal : Matrix (Fin n) (Fin n) ℝ
  state_psd : Q.PosSemidef
  input_pd : R.PosDef
  terminal_psd : terminal.PosSemidef

/-- Each row may involve any predicted states and inputs, including the terminal state. -/
structure HorizonConstraints (n m N q : ℕ) where
  X : Fin (N + 1) → Matrix (Fin q) (Fin n) ℝ
  U : Fin N → Matrix (Fin q) (Fin m) ℝ
  W : Fin q → ℝ

namespace LinearMPC

variable (L : LinearMPC n m)

def dynamics (x : Fin n → ℝ) (u : Fin m → ℝ) := L.A *ᵥ x + L.B *ᵥ u

def horizonCost (x : Fin n → ℝ) (u : Fin N → Fin m → ℝ) :=
  finiteHorizonCost L.dynamics (fun y v => y ⬝ᵥ (L.Q *ᵥ y) + v ⬝ᵥ (L.R *ᵥ v))
    (fun y => y ⬝ᵥ (L.terminal *ᵥ y)) x u

/-- Select the block of the stacked control vector at time i. -/
def selector (m : ℕ) (i : Fin N) : Matrix (Fin m) (Fin (N * m)) ℝ :=
  of fun j => Pi.single (finProdFinEquiv (i, j)) 1

def controls (N m : ℕ) (z : Fin (N * m) → ℝ) (i : Fin N) := selector m i *ᵥ z

def stack (u : Fin N → Fin m → ℝ) (k : Fin (N * m)) :=
  Function.uncurry u (finProdFinEquiv.symm k)

@[simp] theorem controls_stack (u : Fin N → Fin m → ℝ) : controls N m (stack u) = u := by
  funext i j
  change Pi.single (finProdFinEquiv (i, j)) (1 : ℝ) ⬝ᵥ stack u = _
  simp [single_dotProduct, stack]

@[simp] theorem stack_controls (z : Fin (N * m) → ℝ) : stack (controls N m z) = z := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp [stack, controls, selector, Matrix.mulVec, single_dotProduct]

/-- Forced response matrices, generated by the same recursion as the state. -/
def response (i : Fin (N + 1)) : Matrix (Fin n) (Fin (N * m)) ℝ :=
  rollout (fun D U => L.A * D + L.B * U) 0 (selector m) i

theorem prediction (x : Fin n → ℝ) (z : Fin (N * m) → ℝ) (i : Fin (N + 1)) :
    rollout L.dynamics x (controls N m z) i = (L.A ^ i.val) *ᵥ x + L.response i *ᵥ z := by
  induction i using Fin.induction with
  | zero => simp [response]
  | succ i ih =>
    rw [rollout_succ, dynamics, ih]
    simp only [response, rollout_succ, Fin.val_succ, Fin.val_castSucc, pow_succ', controls,
      add_mulVec, ← mulVec_mulVec, mulVec_add, add_assoc]

def weight (i : Fin (N + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.lastCases (motive := fun _ => Matrix (Fin n) (Fin n) ℝ) L.terminal (fun _ => L.Q) i

private theorem weight_psd (i : Fin (N + 1)) : (L.weight i).PosSemidef := by
  induction i using Fin.lastCases with
  | last => simpa only [weight, Fin.lastCases_last] using L.terminal_psd
  | cast i => simpa only [weight, Fin.lastCases_castSucc] using L.state_psd

private theorem real_nonneg {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosSemidef)
    (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using h.dotProduct_mulVec_nonneg v

private theorem real_symm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosSemidef) :
    Mᵀ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

def stateMatrix (N : ℕ) :=
  ∑ i : Fin (N + 1), (L.A ^ i.val)ᵀ * L.weight i * (L.A ^ i.val)

def crossMatrix (N : ℕ) :=
  (2 : ℝ) • ∑ i : Fin (N + 1), (L.A ^ i.val)ᵀ * L.weight i * L.response i

def hessian (N : ℕ) :=
  (2 : ℝ) • ((∑ i : Fin (N + 1), (L.response i)ᵀ * L.weight i * L.response i) +
    ∑ i : Fin N, (selector m i)ᵀ * L.R * selector m i)

private theorem gram {r s : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (D : Matrix (Fin n) (Fin s) ℝ)
    (x : Fin r → ℝ) (z : Fin s → ℝ) :
    x ⬝ᵥ ((Xᵀ * M * D) *ᵥ z) = (X *ᵥ x) ⬝ᵥ (M *ᵥ (D *ᵥ z)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

private theorem hessian_form (z : Fin (N * m) → ℝ) :
    z ⬝ᵥ (L.hessian N *ᵥ z) =
    2 * ((∑ i : Fin (N + 1), (L.response i *ᵥ z) ⬝ᵥ (L.weight i *ᵥ (L.response i *ᵥ z))) +
      ∑ i : Fin N, controls N m z i ⬝ᵥ (L.R *ᵥ controls N m z i)) := by
  simp only [hessian, smul_mulVec, add_mulVec, sum_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_sum, smul_eq_mul, gram, controls]

theorem hessian_posDef (N : ℕ) : (L.hessian N).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · unfold IsHermitian
    have hs (i : Fin (N + 1)) := real_symm (L.weight_psd i)
    simp only [conjTranspose_eq_transpose_of_trivial, hessian, transpose_smul, transpose_add,
      transpose_sum, transpose_mul, transpose_transpose, hs, real_symm L.input_pd.posSemidef,
      Matrix.mul_assoc]
  · intro z hz
    rw [star_trivial, L.hessian_form]
    apply mul_pos (by norm_num)
    apply add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => real_nonneg (L.weight_psd i) _)
    apply Finset.sum_pos' (fun _ _ => real_nonneg L.input_pd.posSemidef _)
    have hu : controls N m z ≠ 0 := by
      intro h
      apply hz
      rw [← stack_controls z, h]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa only [star_trivial] using L.input_pd.dotProduct_mulVec_pos hi

variable (C : HorizonConstraints n m N q)

/-- Substitute the prediction equations into every state and input constraint. -/
def condensed : ParametricQP n (N * m) q where
  H := L.hessian N
  F := L.crossMatrix N
  G := (∑ i, C.X i * L.response i) + ∑ i, C.U i * selector m i
  W := C.W
  S := -(∑ i, C.X i * (L.A ^ i.val))
  positive := L.hessian_posDef N

/-- Left hand sides of the original horizon constraints. -/
def constraintValues (x : Fin n → ℝ) (u : Fin N → Fin m → ℝ) :=
  (∑ i, C.X i *ᵥ rollout L.dynamics x u i) + ∑ i, C.U i *ᵥ u i

theorem constraint_identity (x : Fin n → ℝ) (z : Fin (N * m) → ℝ) :
    L.constraintValues C x (controls N m z) =
      (L.condensed C).G *ᵥ z - (L.condensed C).S *ᵥ x := by
  simp only [constraintValues, L.prediction, mulVec_add, Finset.sum_add_distrib, condensed,
    add_mulVec, neg_mulVec, sum_mulVec, ← mulVec_mulVec, controls, sub_neg_eq_add]
  abel

theorem condensed_feasible_iff (x : Fin n → ℝ) (z : Fin (N * m) → ℝ) :
    (L.condensed C).feasible x z ↔ L.constraintValues C x (controls N m z) ≤ C.W := by
  rw [L.constraint_identity, sub_le_iff_le_add]
  rfl

private theorem cost_sum (x : Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    L.horizonCost x u =
      (∑ i : Fin (N + 1), rollout L.dynamics x u i ⬝ᵥ (L.weight i *ᵥ rollout L.dynamics x u i)) +
      ∑ i, u i ⬝ᵥ (L.R *ᵥ u i) := by
  rw [Fin.sum_univ_castSucc]
  simp only [horizonCost, finiteHorizonCost, Finset.sum_add_distrib, weight,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  ring

private theorem state_expansion (M : Matrix (Fin n) (Fin n) ℝ) (h : M.PosSemidef)
    (v w : Fin n → ℝ) :
    (v + w) ⬝ᵥ (M *ᵥ (v + w)) =
      v ⬝ᵥ (M *ᵥ v) + w ⬝ᵥ (M *ᵥ w) + 2 * (v ⬝ᵥ (M *ᵥ w)) := by
  have he := dotProduct_transpose_mulVec M w v
  rw [real_symm h] at he
  simp only [mulVec_add, add_dotProduct, dotProduct_add, he]
  ring

/-- Exact condensation, including the state-only quadratic needed for convexity. -/
theorem condensed_cost (x : Fin n → ℝ) (z : Fin (N * m) → ℝ) :
    L.horizonCost x (controls N m z) =
      x ⬝ᵥ (L.stateMatrix N *ᵥ x) + (L.condensed C).cost x z := by
  have hs (i : Fin (N + 1)) := state_expansion _ (L.weight_psd i)
    ((L.A ^ i.val) *ᵥ x) (L.response i *ᵥ z)
  rw [L.cost_sum]
  change _ = _ + (1 / 2 * (z ⬝ᵥ (L.hessian N *ᵥ z)) + x ⬝ᵥ (L.crossMatrix N *ᵥ z))
  simp only [L.prediction, hs, Finset.sum_add_distrib, ← Finset.mul_sum, L.hessian_form,
    stateMatrix, crossMatrix, smul_mulVec, sum_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_sum, gram]
  ring

theorem optimal_cost_convex :
    ConvexOn ℝ (L.condensed C).domain ((L.condensed C).totalValue (L.stateMatrix N)) := by
  apply ParametricQP.totalValue_convex
  intro x z
  rw [← L.condensed_cost C, L.cost_sum]
  exact add_nonneg (Finset.sum_nonneg fun i _ => real_nonneg (L.weight_psd i) _)
    (Finset.sum_nonneg fun _ _ => real_nonneg L.input_pd.posSemidef _)

/-- The condensed solution is a feasible and optimal sequence in the original dynamics. -/
theorem optimal_plan {x : Fin n → ℝ} (hx : x ∈ (L.condensed C).domain) :
    let u := controls N m ((L.condensed C).optimizer x)
    L.constraintValues C x u ≤ C.W ∧
    L.horizonCost x u = (L.condensed C).totalValue (L.stateMatrix N) x ∧
    ∀ v, L.constraintValues C x v ≤ C.W → L.horizonCost x u ≤ L.horizonCost x v := by
  have ho := (L.condensed C).optimizer_optimal hx
  refine ⟨(L.condensed_feasible_iff C x _).mp ho.1, L.condensed_cost C x _, fun v hv => ?_⟩
  have hf := (L.condensed_feasible_iff C x (stack v)).mpr (by rwa [controls_stack])
  have h := add_le_add_right (ho.2 _ hf) (x ⬝ᵥ (L.stateMatrix N *ᵥ x))
  rwa [← L.condensed_cost, ← L.condensed_cost, controls_stack] at h

/-- Riccati matrix with k control moves remaining, initialized at the terminal weight. -/
def riccati : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  Nat.rec L.terminal fun _ P =>
    lqrRiccatiUpdate L.Q L.A L.B P (lqrInputWeight L.R L.B P)⁻¹

@[simp] theorem riccati_zero : L.riccati 0 = L.terminal := rfl

theorem riccati_succ (k : ℕ) :
    L.riccati (k + 1) = lqrRiccatiUpdate L.Q L.A L.B (L.riccati k)
      (lqrInputWeight L.R L.B (L.riccati k))⁻¹ := rfl

private theorem input_weight_pd {M : Matrix (Fin n) (Fin n) ℝ} (h : M.PosSemidef) :
    (lqrInputWeight L.R L.B M).PosDef := by
  apply L.input_pd.add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same L.B

private theorem inverse_identity {M : Matrix (Fin m) (Fin m) ℝ} (h : M.PosDef) :
    M * M⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit)

theorem riccati_psd (k : ℕ) : (L.riccati k).PosSemidef := by
  induction k with
  | zero => exact L.terminal_psd
  | succ k ih =>
    have hs := L.input_weight_pd ih
    rw [riccati_succ]
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · unfold IsHermitian
      have hinv := real_symm hs.inv.posSemidef
      simp only [conjTranspose_eq_transpose_of_trivial, lqrRiccatiUpdate, transpose_sub,
        transpose_add, transpose_mul, transpose_transpose, real_symm L.state_psd,
        real_symm ih, hinv, Matrix.mul_assoc]
    · intro x
      have he := (lqr_bellman_minimum (Q := L.Q) (A := L.A) (real_symm ih)
        (real_symm L.input_pd.posSemidef) (inverse_identity hs) hs.posSemidef x).1
      rw [star_trivial, ← he]
      exact add_nonneg (add_nonneg (real_nonneg L.state_psd _)
        (real_nonneg L.input_pd.posSemidef _)) (real_nonneg ih _)

/-- Feedback gain indexed by the number of moves after the current one. -/
def gain (k : ℕ) :=
  lqrGain L.A L.B (L.riccati k) (lqrInputWeight L.R L.B (L.riccati k))⁻¹

def lqrPlan (N : ℕ) (x : Fin n → ℝ) :=
  feedbackControl L.dynamics (fun (i : Fin N) y => L.gain (N - i.succ.val) *ᵥ y) x

/-- Instantiate the Bellman verification theorem with the recursively computed
weights and their actual inverses. -/
theorem lqr_plan_optimal (x : Fin n → ℝ) (u : Fin N → Fin m → ℝ) :
    L.horizonCost x (L.lqrPlan N x) ≤ L.horizonCost x u := by
  let V := fun i : Fin (N + 1) => L.riccati (N - i.val)
  let inv := fun i : Fin N => (lqrInputWeight L.R L.B (V i.succ))⁻¹
  have hs (i : Fin N) := L.input_weight_pd (L.riccati_psd (N - i.succ.val))
  have hr (i : Fin N) : V i.castSucc = lqrRiccatiUpdate L.Q L.A L.B (V i.succ) (inv i) := by
    have hi : N - i.castSucc.val = N - i.succ.val + 1 := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    dsimp only [V, inv]
    rw [hi, riccati_succ]
  have he := (lqr_finite_horizon_optimal V inv
    (fun i => real_symm (L.riccati_psd (N - i.succ.val))) (real_symm L.input_pd.posSemidef)
    (fun i => inverse_identity (hs i)) (fun i => (hs i).posSemidef) hr x).2 u
  have ht : V (Fin.last N) = L.terminal := by simp [V]
  rw [ht] at he
  exact he

/-- The entire open-loop optimizer agrees with the finite-horizon LQR plan
wherever the unconstrained optimizer is feasible, including shared faces. -/
theorem empty_region_lqr {x : Fin n → ℝ} (hx : x ∈ (L.condensed C).region ∅) :
    controls N m ((L.condensed C).optimizer x) = L.lqrPlan N x := by
  have hmin (y : Fin (N * m) → ℝ) :
      (L.condensed C).cost x (stack (L.lqrPlan N x)) ≤ (L.condensed C).cost x y := by
    have h := L.lqr_plan_optimal x (controls N m y)
    rw [← controls_stack (L.lqrPlan N x), L.condensed_cost C, L.condensed_cost C] at h
    exact le_of_add_le_add_left h
  rw [(L.condensed C).empty_region_eq_minimizer hx hmin, controls_stack]

theorem first_input_on_empty_region (D : HorizonConstraints n m (N + 1) q)
    {x : Fin n → ℝ} (hx : x ∈ (L.condensed D).region ∅) :
    controls (N + 1) m ((L.condensed D).optimizer x) 0 = L.gain N *ᵥ x := by
  rw [L.empty_region_lqr D hx]
  change L.gain (N + 1 - (0 : Fin (N + 1)).succ.val) *ᵥ x = _
  simp

/-- Strict slack at the origin gives an interior unconstrained region. On it,
every original horizon inequality is strict and the first input is exactly the
Riccati feedback for a horizon of N + 1 moves. -/
theorem explicit_mpc_first_input (D : HorizonConstraints n m (N + 1) q)
    (hw : ∀ i, 0 < D.W i) :
    let P := L.condensed D
    (0 : Fin n → ℝ) ∈ interior (P.region ∅) ∧ (0 : Fin n → ℝ) ∈ interior P.inactive ∧
    ∀ x ∈ P.inactive, let u := controls (N + 1) m (P.optimizer x)
      (∀ i, L.constraintValues D x u i < D.W i) ∧ u 0 = L.gain N *ᵥ x := by
  let P := L.condensed D
  have h := P.origin_interior hw
  refine ⟨h.2, h.1, fun x hx => ⟨fun i => ?_, ?_⟩⟩
  · rw [L.constraint_identity, P.optimizer_on_region _ P.empty_licq (P.inactive_subset hx)]
    exact sub_lt_iff_lt_add.mpr (hx i)
  · exact L.first_input_on_empty_region D (P.inactive_subset hx)

end LinearMPC

end

end ControlPaperLib.OptimalControl
