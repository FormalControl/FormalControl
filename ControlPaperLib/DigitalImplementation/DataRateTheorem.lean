import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.DigitalImplementation.EventAndQuantization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Data rates for noise-free discrete-time feedback

A converse uses only the number of possible input histories. No measurability of
the encoder is required. The constructive results use synchronized decoder memory
and one symbol per step, including during range acquisition.

References: Tatikonda and Mitter (IEEE TAC, 2004), Wong and Brockett (IEEE TAC, 1999).
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open MeasureTheory Matrix Filter Set
open scoped ENNReal Topology

noncomputable section

variable {N n m d s : ℕ} {X U M α : Type}

/-- At horizon `k`, the control histories factor through at most `N^k` words.
The word assignments need not be consistent between horizons for the converse. -/
def FiniteControl (N : ℕ) (u : X → ℕ → U) : Prop :=
  ∀ k : ℕ, ∃ word : X → Fin k → Fin N,
    ∀ x y, word x = word y → ∀ j < k, u x j = u y j

/-- Only the encoder sees the plant state. The receiver computes both the input
and the new shared memory from the old memory and the received symbol. -/
structure FeedbackCodec (X U M α : Type) where
  encode : M → X → α
  decode : M → α → U
  update : M → α → M

namespace FeedbackCodec

variable (c : FeedbackCodec X U M α) (f : X → U → X)

/-- Joint plant and codec transition. -/
def step (p : X × M) : X × M :=
  let w := c.encode p.2 p.1
  (f p.1 (c.decode p.2 w), c.update p.2 w)

/-- The applied control as a function of the initial plant state and time. -/
def input (m₀ : M) (x : X) (k : ℕ) : U :=
  let p := (c.step f)^[k] (x, m₀)
  c.decode p.2 (c.encode p.2 p.1)

/-- A synchronized decoder cannot produce more input histories than words. -/
theorem finiteControl [Fintype α] (m₀ : M) (h : Fintype.card α = N) :
    FiniteControl N (c.input f m₀) := by
  let e := Fintype.equivFinOfCardEq h
  let p (x : X) (k : ℕ) := (c.step f)^[k] (x, m₀)
  let w (x : X) (k : ℕ) := c.encode (p x k).2 (p x k).1
  intro k
  refine ⟨fun x i => e (w x i), ?_⟩
  intro x y he
  have hw (i : ℕ) (hi : i < k) : w x i = w y i :=
    e.injective (congrFun he ⟨i, hi⟩)
  have hm (i : ℕ) (hi : i ≤ k) : (p x i).2 = (p y i).2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg₂ c.update (ih (by omega)) (hw i hi)
  intro j hj
  exact congrArg₂ c.decode (hm j hj.le) (hw j hj)

end FeedbackCodec

section Volume

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  {S K : Set X} {u : X → ℕ → U} {z : X → ℕ → X}

/-- A fixed word gives a common translation of the free response. Subtracting
the same linear function of the initial state from both responses preserves
this translation. The shifted free image needs at most `N^k` translates of `K`. -/
private theorem volume_cover (F : Module.End ℝ X) (G : U → X) (H : Module.End ℝ X)
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = F (z x j) + G (u x j))
    (k : ℕ) (hk : ∀ x ∈ S, z x k - H x ∈ K) :
    ENNReal.ofReal |LinearMap.det (F ^ k - H)| * volume S ≤ (N : ℝ≥0∞) ^ k * volume K := by
  classical
  obtain ⟨word, hw⟩ := hu k
  have offset (x y : X) (h : word x = word y) (j : ℕ) (hj : j ≤ k) :
      z x j - (F ^ j) x = z y j - (F ^ j) y := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [hs, hs, hw x y h j hj, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        add_sub_right_comm, add_sub_right_comm (F (z y j)), ← map_sub, ← map_sub, ih (by omega)]
  have trans (w : Fin k → Fin N) : ∃ b : X, ∀ x, word x = w → z x k - (F ^ k) x = b := by
    by_cases h : ∃ y, word y = w
    · obtain ⟨y, rfl⟩ := h
      exact ⟨_, fun x hx => offset x y hx k le_rfl⟩
    · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  choose b hb using trans
  let T (w : Fin k → Fin N) := (fun y => y + b w) ⁻¹' K
  have cover : (F ^ k - H) '' S ⊆ ⋃ w, T w := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion.mpr ⟨word x, ?_⟩
    change (F ^ k) x - H x + b (word x) ∈ K
    rw [sub_add_eq_add_sub, ← hb _ x rfl, add_sub_cancel]
    exact hk x hx
  have h := (measure_mono (μ := volume) cover).trans (measure_iUnion_fintype_le volume T)
  rw [Measure.addHaar_image_linearMap] at h
  simpa only [T, measure_preimage_add_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] using h

private theorem volume_zero_of_common_bound (F : Module.End ℝ X) (G : U → X) (H : Module.End ℝ X)
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = F (z x j) + G (u x j))
    {a c : ℝ} (hN : (N : ℝ) < a) (hc : 0 < c) (hS : Bornology.IsBounded S)
    (hK : Bornology.IsBounded K) (hk : ∀ x ∈ S, ∀ k, z x k - H x ∈ K)
    (hg : ∀ᶠ k : ℕ in atTop, c * a ^ k ≤ |LinearMap.det (F ^ k - H)|) :
    volume S = 0 := by
  have hd : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg _) hN
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Nat.cast_nonneg N) hd.le) ((div_lt_one hd).mpr hN)).mul_const (volume K).toReal
  rw [zero_mul] at hlim
  have hle : c * (volume S).toReal ≤ 0 := by
    apply ge_of_tendsto hlim
    apply hg.mono
    intro k hk'
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)) hK.measure_lt_top.ne)
      (volume_cover F G H hu hz hs k (fun x hx => hk x hx k))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd k), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hk' ENNReal.toReal_nonneg).trans h
  by_contra h
  exact (mul_pos hc (ENNReal.toReal_pos h hS.measure_lt_top.ne)).not_ge hle

/-- Below the determinant rate even the set of individually bounded trajectories
has zero volume, by taking a countable union over integer radii. -/
private theorem exists_unbounded_shift (F : Module.End ℝ X) (G : U → X) (H : Module.End ℝ X)
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = F (z x j) + G (u x j))
    {a c : ℝ} (hN : (N : ℝ) < a) (hc : 0 < c) (hS : Bornology.IsBounded S)
    (hpos : 0 < volume S)
    (hg : ∀ᶠ k : ℕ in atTop, c * a ^ k ≤ |LinearMap.det (F ^ k - H)|) :
    ∃ x ∈ S, ¬ Bornology.IsBounded (range (z x)) := by
  let T (r : ℕ) := {x ∈ S | ∀ k, z x k - H x ∈ Metric.closedBall 0 (r : ℝ)}
  have hnull (r : ℕ) : volume (T r) = 0 :=
    volume_zero_of_common_bound F G H hu hz hs hN hc (hS.subset fun _ h => h.1)
      Metric.isBounded_closedBall (fun _ h => h.2) hg
  by_contra! hb
  apply hpos.not_ge
  rw [← measure_iUnion_null hnull]
  apply measure_mono
  intro x hx
  have hshift : Bornology.IsBounded (range fun k => z x k - H x) := by
    apply ((hb x hx).isCompact_closure.image (continuous_id.sub
      (continuous_const (y := H x)))).isBounded.subset
    rintro _ ⟨k, rfl⟩
    exact ⟨z x k, subset_closure (mem_range_self k), rfl⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hshift
  obtain ⟨j, hj⟩ := exists_nat_gt r
  exact mem_iUnion.mpr ⟨j, hx, fun k =>
    Metric.closedBall_subset_closedBall hj.le (hr (mem_range_self k))⟩

private theorem exists_unbounded (F : Module.End ℝ X) (G : U → X)
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = F (z x j) + G (u x j))
    (hN : (N : ℝ) < |LinearMap.det F|) (hS : Bornology.IsBounded S)
    (hpos : 0 < volume S) :
    ∃ x ∈ S, ¬ Bornology.IsBounded (range (z x)) := by
  apply exists_unbounded_shift F G 0 hu hz hs hN zero_lt_one hS hpos
  exact Eventually.of_forall fun k => by rw [sub_zero, map_pow, abs_pow, one_mul]

end Volume

/-- Determinant form of the volume converse for arbitrary input matrices. -/
theorem dataRate_det_necessity
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {u : (Fin n → ℝ) → ℕ → Fin m → ℝ} {z : (Fin n → ℝ) → ℕ → Fin n → ℝ}
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = A *ᵥ z x j + B *ᵥ u x j)
    (hN : (N : ℝ) < |A.det|) {S : Set (Fin n → ℝ)}
    (hS : Bornology.IsBounded S) (hpos : 0 < volume S) :
    ∃ x ∈ S, ¬ Bornology.IsBounded (range (z x)) :=
  exists_unbounded A.toLin' B.mulVec hu hz hs (by rwa [LinearMap.det_toLin']) hS hpos

section Spectrum

/-- Complex eigenvalues, counted with their algebraic multiplicities. -/
def complexModes (A : Matrix (Fin n) (Fin n) ℝ) : Multiset ℂ :=
  (A.charpoly.map Complex.ofRealHom).roots

/-- Sum of the base-two logarithms of all eigenvalue moduli at least one. -/
def unstableBitRate (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (((complexModes A).filter fun w => 1 ≤ ‖w‖).map fun w => Real.logb 2 ‖w‖).sum

private theorem log_modes (t : Multiset ℂ) (h : ∀ w ∈ t, 1 ≤ ‖w‖) :
    0 < ‖t.prod‖ ∧ Real.logb 2 ‖t.prod‖ = (t.map fun w => Real.logb 2 ‖w‖).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons w t ih =>
    have hw := lt_of_lt_of_le zero_lt_one (h w (Multiset.mem_cons_self _ _))
    obtain ⟨hp, he⟩ := ih fun v hv => h v (Multiset.mem_cons_of_mem hv)
    rw [Multiset.prod_cons, norm_mul, Real.logb_mul hw.ne' hp.ne', he,
      Multiset.map_cons, Multiset.sum_cons]
    exact ⟨mul_pos hw hp, rfl⟩

open Polynomial in
/-- Factor a monic polynomial into linear factors before evaluating it on
the matrix. Multiplicativity of the determinant handles repeated roots. -/
private theorem det_poly_norm (T : Matrix (Fin n) (Fin n) ℂ)
    (p : ℂ[X]) (hp : p.Monic) :
    ‖(aeval T p).det‖ = (T.charpoly.roots.map fun z => ‖p.eval z‖).prod := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp]
  generalize p.roots = t
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons w t ih =>
    have he : ‖(T - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w).det‖ =
        (T.charpoly.roots.map fun z => ‖z - w‖).prod := by
      have heval := (IsAlgClosed.splits T.charpoly).eval_eq_prod_roots_of_monic
        T.charpoly_monic w
      rw [eval_charpoly] at heval
      change ‖(T - Matrix.scalar _ w).det‖ = _
      rw [← neg_sub, det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        heval, Multiset.norm_prod, Multiset.map_map]
      simp only [Function.comp_def, norm_sub_rev w]
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X,
      aeval_C, det_mul, norm_mul, eval_mul, eval_sub, eval_X, eval_C, he, ih,
      Multiset.prod_map_mul]

private theorem shift_norm (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k ≠ 0) :
    |LinearMap.det (A.toLin' ^ k - (1 + 1))| =
      ((A.charpoly.map Complex.ofRealHom).roots.map fun z => ‖z ^ k - 2‖).prod := by
  have hd : A.toLin' ^ k - (1 + 1) = (A ^ k - (1 + 1)).toLin' := by
    rw [map_sub, map_add, toLin'_pow, toLin'_one]; rfl
  rw [hd, LinearMap.det_toLin', ← Real.norm_eq_abs, ← Complex.norm_real]
  let T := Complex.ofRealHom.mapMatrix A
  have h := det_poly_norm T _ (Polynomial.monic_X_pow_sub_C (2 : ℂ) hk)
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] at h
  change ‖Complex.ofRealHom _‖ = _
  rw [RingHom.map_det, map_sub, map_pow, map_add, map_one, one_add_one_eq_two, h]
  simp only [T, RingHom.mapMatrix_apply, charpoly_map, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

/-- The shift by two keeps factors on the closed unit disk away from zero.
Every strictly expanding factor eventually retains at least half its size. -/
private theorem mode_growth (t : Multiset ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * ‖(t.filter fun w => 1 ≤ ‖w‖).prod‖ ^ k ≤ (t.map fun z => ‖z ^ k - 2‖).prod := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @cons w t ih =>
    obtain ⟨c, hc, ht⟩ := ih
    have hu : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) * (if 1 ≤ ‖w‖ then ‖w‖ else 1) ^ k ≤
        ‖w ^ k - 2‖ := by
      rcases lt_or_ge 1 ‖w‖ with hw | hw
      · have he := tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hw) 4
        apply he.mono
        intro k hk
        have h := norm_sub_norm_le (w ^ k) 2
        rw [norm_pow, Complex.norm_ofNat] at h
        rw [ite_eq_left hw.le]
        linarith
      · apply Eventually.of_forall
        intro k
        have h := norm_sub_norm_le 2 (w ^ k)
        rw [norm_pow, Complex.norm_ofNat, norm_sub_rev] at h
        have h1 : (if 1 ≤ ‖w‖ then ‖w‖ else 1) = 1 := by split <;> linarith
        rw [h1, one_pow]
        linarith [show ‖w‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg w) hw]
    refine ⟨1 / 2 * c, by positivity, (hu.and ht).mono ?_⟩
    rintro k ⟨hw, h⟩
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hp : ‖((w ::ₘ t).filter fun z => 1 ≤ ‖z‖).prod‖ =
        (if 1 ≤ ‖w‖ then ‖w‖ else 1) * ‖(t.filter fun z => 1 ≤ ‖z‖).prod‖ := by
      split <;> rename_i h' <;> simp [h']
    rw [hp, mul_pow, mul_mul_mul_comm]
    exact mul_le_mul hw h (by positivity) (norm_nonneg _)

/-- The volume converse for every real matrix, without a supplied invariant
splitting. A bounded orbit remains bounded after subtracting twice its initial
state. The determinant of `A^k - 2I` grows at least as fast as the unstable
product to the power `k`, up to a fixed positive factor. -/
theorem dataRate_volume_necessity
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {u : (Fin n → ℝ) → ℕ → Fin m → ℝ} {z : (Fin n → ℝ) → ℕ → Fin n → ℝ}
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = A *ᵥ z x j + B *ᵥ u x j)
    (hN : 1 ≤ N) (hrate : Real.logb 2 N < unstableBitRate A)
    {S : Set (Fin n → ℝ)} (hS : Bornology.IsBounded S) (hpos : 0 < volume S) :
    ∃ x ∈ S, ¬ Bornology.IsBounded (range (z x)) := by
  obtain ⟨hp, hl⟩ := log_modes ((complexModes A).filter fun w => 1 ≤ ‖w‖)
    (fun _ hw => (Multiset.mem_filter.mp hw).2)
  unfold unstableBitRate at hrate
  rw [← hl, Real.logb_lt_logb_iff (by norm_num) (Nat.cast_pos.mpr hN) hp] at hrate
  obtain ⟨c, hc, hg⟩ := mode_growth (complexModes A)
  apply exists_unbounded_shift A.toLin' B.mulVec (1 + 1) hu hz hs hrate hc hS hpos
  apply (hg.and (eventually_ne_atTop 0)).mono
  rintro k ⟨hk, hk'⟩
  rw [shift_norm A hk']
  exact hk

variable (A : Matrix (Fin n) (Fin n) ℝ)
  (D : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin s) (Fin s) ℝ)
  (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × (Fin s → ℝ))

/-- A real invariant splitting suffices even with complex conjugate eigenpairs
or nontrivial Jordan blocks. The stable block may be singular. -/
theorem unstableBitRate_of_blocks
    (he : e.conj A.toLin' = D.toLin'.prodMap C.toLin')
    (hD : ∀ w ∈ complexModes D, 1 ≤ ‖w‖) (hC : ∀ w ∈ complexModes C, ‖w‖ < 1) :
    0 < |D.det| ∧ unstableBitRate A = Real.logb 2 |D.det| := by
  have hp : A.charpoly = D.charpoly * C.charpoly := by
    rw [← charpoly_toLin', ← e.charpoly_conj, he, LinearMap.charpoly_prodMap,
      charpoly_toLin', charpoly_toLin']
  have hr : complexModes A = complexModes D + complexModes C := by
    unfold complexModes
    rw [hp, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero
      (D.charpoly_monic.map _).ne_zero (C.charpoly_monic.map _).ne_zero)]
  have hd : (complexModes D).prod = (D.det : ℂ) := by
    change _ = Complex.ofRealHom D.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, det_eq_prod_roots_charpoly, charpoly_map]
    rfl
  have hl := log_modes _ hD
  rw [hd, Complex.norm_real, Real.norm_eq_abs] at hl
  unfold unstableBitRate
  rw [hr, Multiset.filter_add, Multiset.filter_eq_self.mpr hD,
    Multiset.filter_eq_nil.mpr (fun w hw => (hC w hw).not_ge), add_zero]
  exact ⟨hl.1, hl.2.symm⟩

/-- Volume converse on the unstable projection. Keep the initial stable coordinate
fixed in an auxiliary trajectory, so the volume argument is in the original
space and no regularity of projected sets or coding cells is needed. -/
theorem dataRate_volume_necessity_of_blocks
    (B : Matrix (Fin n) (Fin m) ℝ)
    (he : e.conj A.toLin' = D.toLin'.prodMap C.toLin')
    (hD : ∀ w ∈ complexModes D, 1 ≤ ‖w‖) (hC : ∀ w ∈ complexModes C, ‖w‖ < 1)
    {u : (Fin n → ℝ) → ℕ → Fin m → ℝ} {z : (Fin n → ℝ) → ℕ → Fin n → ℝ}
    (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = A *ᵥ z x j + B *ᵥ u x j)
    (hN : 1 ≤ N) (hrate : Real.logb 2 N < unstableBitRate A)
    {S : Set (Fin n → ℝ)} (hS : Bornology.IsBounded S) (hpos : 0 < volume S) :
    ∃ x ∈ S, ¬ Bornology.IsBounded (range (z x)) := by
  obtain ⟨hd, hr⟩ := unstableBitRate_of_blocks A D C e he hD hC
  rw [hr, Real.logb_lt_logb_iff (by norm_num) (Nat.cast_pos.mpr hN) hd] at hrate
  let F := e.symm.conj (D.toLin'.prodMap (LinearMap.id : Module.End ℝ (Fin s → ℝ)))
  let G (v : Fin m → ℝ) := e.symm ((e (B *ᵥ v)).1, 0)
  let y (x : Fin n → ℝ) (k : ℕ) := e.symm ((e (z x k)).1, (e x).2)
  have hdet : LinearMap.det F = D.det := by
    exact (LinearMap.det_conj (D.toLin'.prodMap
      (LinearMap.id : Module.End ℝ (Fin s → ℝ))) e.symm).trans (by
        rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_toLin'])
  have hA (x : Fin n → ℝ) : (e (A *ᵥ x)).1 = D *ᵥ (e x).1 := by
    have h := LinearMap.congr_fun he (e x)
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply] at h
    exact congrArg Prod.fst h
  have hy (x : Fin n → ℝ) (j : ℕ) : y x (j+1) = F (y x j) + G (u x j) := by
    apply e.injective
    simp only [y, F, G, hs, map_add, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, Prod.fst_add, Prod.mk_add_mk, hA, toLin'_apply, add_zero]
  obtain ⟨x, hx, hb⟩ := exists_unbounded F G hu
    (show ∀ x, y x 0 = x by simp [y, hz]) hy (by rwa [hdet]) hS hpos
  refine ⟨x, hx, fun h => hb ?_⟩
  let g (v : Fin n → ℝ) := e.symm ((e v).1, (e x).2)
  have hg : Continuous g := e.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (e.toLinearMap.continuous_of_finiteDimensional.fst.prodMk continuous_const)
  apply (h.isCompact_closure.image hg).isBounded.subset
  rintro _ ⟨k, rfl⟩
  exact ⟨z x k, subset_closure (mem_range_self k), rfl⟩

end Spectrum

section Scalar

variable {a L : ℝ}

/-- Even at equality, pointwise convergence on a positive-volume set is
impossible. The time after which a state remains in a small ball may depend
on the initial state. Continuity from below handles this dependence. -/
theorem scalar_dataRate_necessity (ha : 1 < |a|) (hN : (N : ℝ) ≤ |a|)
    {u z : ℝ → ℕ → ℝ} (hu : FiniteControl N u) (hz : ∀ x, z x 0 = x)
    (hs : ∀ x j, z x (j + 1) = a * z x j + u x j)
    {S : Set ℝ} (hS : Bornology.IsBounded S) (hpos : 0 < volume S) :
    ¬ ∀ x ∈ S, Tendsto (z x) atTop (𝓝 0) := by
  intro h
  let r := (volume S).toReal / 4
  have hp := ENNReal.toReal_pos hpos.ne' hS.measure_lt_top.ne
  have hr : 0 < r := by unfold r; positivity
  let K := Metric.closedBall (0 : ℝ) r
  let T (k : ℕ) := {x ∈ S | ∀ j ≥ k, z x j ∈ K}
  have hmono : Monotone T := fun _ _ hkl _ hx =>
    ⟨hx.1, fun j hj => hx.2 j (hkl.trans hj)⟩
  have hsub : S ⊆ ⋃ k, T k := by
    intro x hx
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((h x hx).eventually
      (show ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ K from Metric.closedBall_mem_nhds _ hr))
    exact mem_iUnion.mpr ⟨k, hx, hk⟩
  have hle : volume S ≤ volume K := by
    apply (measure_mono hsub).trans
    rw [hmono.measure_iUnion]
    apply iSup_le
    intro k
    have hb := volume_cover (a • (LinearMap.id : Module.End ℝ ℝ)) id 0 hu hz hs k
      (S := T k) (K := K) (fun x hx => by simpa using hx.2 k le_rfl)
    rw [sub_zero, map_pow, abs_pow, ENNReal.ofReal_pow (abs_nonneg _),
      LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one] at hb
    have hcast : (N : ℝ≥0∞) ≤ ENNReal.ofReal |a| := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hN
    have hd := ENNReal.ofReal_pos.mpr (zero_lt_one.trans ha)
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero k hd.ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
        (hb.trans (mul_le_mul_left (pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ N) hcast k) _))
  unfold K at hle
  rw [Real.volume_closedBall] at hle
  have hsmall : ENNReal.ofReal (2 * r) < volume S := by
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by unfold r; linarith) |>.trans_eq
      (ENNReal.ofReal_toReal hS.measure_lt_top.ne)
  exact hsmall.not_ge hle

/-- A uniform cell index, with the right endpoint assigned to the last cell. -/
private def cell (hN : 0 < N) (L x : ℝ) : Fin N :=
  ⟨min ⌊(x + L) / (2 * (L / N))⌋₊ (N - 1), by omega⟩

private def center (L : ℝ) (i : Fin N) : ℝ :=
  (i.val : ℝ) * (2 * (L / N)) + L / N - L

private theorem cell_error (hN : 0 < N) {x : ℝ} (hx : |x| ≤ L) :
    |x - center L (cell hN L x)| ≤ L / N := by
  have hL := (abs_nonneg x).trans hx
  rcases hL.eq_or_lt with h | h
  · subst L
    simpa [center] using hx
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let b := 2 * (L / N)
  have hb : 0 < b := by unfold b; positivity
  let t := (x + L) / b
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have ht : 0 ≤ t := div_nonneg (by linarith) hb.le
  have ht' : t ≤ N := by
    apply (div_le_iff₀ hb).mpr
    have he : (N : ℝ) * b = 2 * L := by unfold b; field_simp
    rw [he]
    linarith
  let j := ((cell hN L x).val : ℝ)
  have hj : j = min (⌊t⌋₊ : ℝ) ((N : ℝ) - 1) := by
    unfold j cell
    rw [Nat.cast_min, Nat.cast_pred hN]
  have h₁ : j * b ≤ x + L := by
    apply (le_div_iff₀ hb).mp
    rw [hj]
    exact (min_le_left _ _).trans (Nat.floor_le ht)
  have h₂ : x + L ≤ (j + 1) * b := by
    apply (div_le_iff₀ hb).mp
    change t ≤ j + 1
    rw [hj, ← min_add_add_right]
    exact le_min (Nat.lt_floor_add_one t).le (by linarith)
  change |x - (j * b + L / N - L)| ≤ L / N
  unfold b at *
  rw [abs_le]
  constructor <;> linarith

/-- During search, zero requests a larger range and one acknowledges capture.
In tracking mode all symbols index cells. No overflow symbol is reserved then. -/
def scalarZoom (a : ℝ) (hN : 2 ≤ N) : FeedbackCodec ℝ ℝ (ℝ ⊕ ℝ) (Fin N) where
  encode
    | .inl r, x => if |x| ≤ r then ⟨1, hN⟩ else ⟨0, by omega⟩
    | .inr r, x => cell (by omega) r x
  decode
    | .inl _, _ => 0
    | .inr r, i => -(a * center r i)
  update
    | .inl r, i =>
      if i.val = 0 then .inl (2 * |a| * r) else .inr (|a| * r)
    | .inr r, _ => .inr (|a| / N * r)

/-- The scalar plant with unit input gain. -/
def scalarPlant (a x u : ℝ) : ℝ := a * x + u

private theorem tracking_bound (hN : 2 ≤ N) {x : ℝ} (hx : |x| ≤ L) (k : ℕ) :
    |(((scalarZoom a hN).step (scalarPlant a))^[k] (x, .inr L)).1| ≤
      (|a| / N) ^ k * L := by
  induction k generalizing x L with
  | zero => simpa using hx
  | succ k ih =>
    have hstep : |a * x + -(a * center L (cell (show 0 < N by omega) L x))| ≤
        |a| / N * L := by
      rw [← sub_eq_add_neg, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left (cell_error _ hx) (abs_nonneg a)).trans_eq
        (by ring)
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact ih hstep

private theorem geometric_tendsto {E : Type} [NormedAddCommGroup E] {x : ℕ → E}
    {ρ R : ℝ} (hp : 0 ≤ ρ) (hr : ρ < 1) (hx : ∀ k, ‖x k‖ ≤ ρ ^ k * R) :
    Tendsto x atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).mul_const R
  rw [zero_mul] at h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) hx)

/-- An unstable scalar plant above the rate threshold has at least two symbols. -/
theorem two_le_alphabet (ha : 1 < |a|) (hN : |a| < N) : 2 ≤ N := by
  have h : (1 : ℝ) < N := ha.trans hN
  exact_mod_cast h

private theorem rate_bounds (ha : 1 < |a|) (hN : |a| < N) :
    0 < |a| / N ∧ |a| / N < 1 := by
  have hp := zero_lt_one.trans ha
  exact ⟨div_pos hp (hp.trans hN), (div_lt_one (hp.trans hN)).mpr hN⟩

/-- With a shared initial bound, tracking starts at time zero. The exact
contraction factor is the expansion divided by the number of cells. -/
theorem scalar_dataRate_sufficiency (ha : 1 < |a|) (hN : |a| < N) {x : ℝ}
    (hx : |x| ≤ L) :
    let c := scalarZoom a (two_le_alphabet ha hN)
    let z := fun k : ℕ => ((c.step (scalarPlant a))^[k] (x, .inr L)).1
    0 < |a| / N ∧ |a| / N < 1 ∧
      (∀ k, |z k| ≤ (|a| / N) ^ k * L) ∧ Tendsto z atTop (𝓝 0) := by
  obtain ⟨hp, hr⟩ := rate_bounds ha hN
  have hb := tracking_bound (a := a) (two_le_alphabet ha hN) hx
  exact ⟨hp, hr, hb, geometric_tendsto hp.le hr hb⟩

/-- The sharp scalar threshold for a causal encoder and a decoder with
arbitrary memory. The converse also holds under the weaker history bound. -/
theorem scalar_dataRate_iff (ha : 1 < |a|) (hL : 0 < L) :
    (∃ (M : Type) (c : FeedbackCodec ℝ ℝ M (Fin N)) (m₀ : M),
      ∀ x ∈ Icc (-L) L, Tendsto
        (fun k : ℕ => ((c.step (scalarPlant a))^[k] (x, m₀)).1) atTop (𝓝 0)) ↔
      |a| < N := by
  constructor
  · rintro ⟨M, c, m₀, h⟩
    by_contra! hN
    apply scalar_dataRate_necessity ha hN
      (c.finiteControl (scalarPlant a) m₀ (Fintype.card_fin N))
      (z := fun x k => ((c.step (scalarPlant a))^[k] (x, m₀)).1)
      (fun _ => rfl) _ (Metric.isBounded_Icc (-L) L) _ h
    · intro x j
      rw [Function.iterate_succ_apply']
      rfl
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
  · intro hN
    exact ⟨_, scalarZoom a (two_le_alphabet ha hN), .inr L,
      fun _ hx => (scalar_dataRate_sufficiency ha hN (abs_le.mpr hx)).2.2.2⟩

private theorem prepend_bound {E : Type} (f : E → E) (g : E → ℝ) (p : E)
    {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∃ C : ℝ, ∀ k : ℕ, |g (f^[k] (f p))| ≤ ρ ^ k * C) :
    ∃ C : ℝ, ∀ k : ℕ, |g (f^[k] p)| ≤ ρ ^ k * C := by
  obtain ⟨C, hc⟩ := h
  refine ⟨max |g p| (C / ρ), ?_⟩
  rintro (_ | k)
  · simpa only [pow_zero, one_mul, Function.iterate_zero_apply] using
      (le_max_left |g p| (C / ρ))
  · rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (hc k).trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' hρ).mp (le_max_right _ _)) (pow_nonneg hρ.le k))

/-- A search radius grows twice as fast as the uncontrolled state. After
capture the acknowledgment step is followed by uniform quantization. -/
private theorem search_bound (ha : 1 < |a|) (hN : |a| < N)
    (t : ℕ) {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ 2 ^ t * r) :
    ∃ C : ℝ, ∀ k : ℕ,
      |(((scalarZoom a (two_le_alphabet ha hN)).step (scalarPlant a))^[k] (x, .inl r)).1| ≤
        (|a| / N) ^ k * C := by
  let f := (scalarZoom a (two_le_alphabet ha hN)).step (scalarPlant a)
  have captured (y b : ℝ) (hy : |y| ≤ b) :
      ∃ C : ℝ, ∀ k : ℕ, |(f^[k] (y, .inl b)).1| ≤ (|a| / N) ^ k * C := by
    apply prepend_bound f Prod.fst _ (rate_bounds ha hN).1
    have he : f (y, .inl b) = (a * y, .inr (|a| * b)) := by
      simp [f, FeedbackCodec.step, scalarZoom, scalarPlant, hy]
    rw [he]
    exact ⟨_, tracking_bound _ (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))⟩
  induction t generalizing r x with
  | zero => exact captured x r (by simpa using hx)
  | succ t ih =>
    by_cases h : |x| ≤ r
    · exact captured x r h
    apply prepend_bound f Prod.fst _ (rate_bounds ha hN).1
    have he : f (x, .inl r) = (a * x, .inl (2 * |a| * r)) := by
      simp [f, FeedbackCodec.step, scalarZoom, scalarPlant, h]
    rw [he]
    have hp := zero_lt_one.trans ha
    apply ih (by positivity)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)

/-- A single initialization independent of the state achieves the same
exponential rate globally, with a prefactor depending on the initial state. -/
theorem scalarZoom_global (ha : 1 < |a|) (hN : |a| < N) (x : ℝ) :
    let c := scalarZoom a (two_le_alphabet ha hN)
    let z := fun k : ℕ => ((c.step (scalarPlant a))^[k] (x, .inl 1)).1
    (∃ C : ℝ, ∀ k : ℕ, |z k| ≤ (|a| / N) ^ k * C) ∧ Tendsto z atTop (𝓝 0) := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt |x| (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨C, hc⟩ := search_bound ha hN t (r := 1) zero_lt_one (x := x) (by simpa using ht.le)
  obtain ⟨hp, hr⟩ := rate_bounds ha hN
  exact ⟨⟨C, hc⟩, geometric_tendsto hp.le hr hc⟩

end Scalar

section Diagonal

variable (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (R : Matrix (Fin m) (Fin n) ℝ) (lam : Fin n → ℝ) (sizes : Fin n → ℕ)
  (ha : ∀ i, 1 < |lam i|) (hN : ∀ i, |lam i| < sizes i)

/-- The original state-space plant, before changing coordinates. -/
def matrixPlant (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- One independent search and tracking memory per modal coordinate.
The receiver lifts the vector of decoded scalar inputs through `R`. -/
def diagonalZoom : FeedbackCodec (Fin n → ℝ) (Fin m → ℝ)
    (Fin n → ℝ ⊕ ℝ) ((i : Fin n) → Fin (sizes i)) where
  encode b x i :=
    (scalarZoom (lam i) (two_le_alphabet (ha i) (hN i))).encode (b i) ((P⁻¹ *ᵥ x) i)
  decode b w := R *ᵥ fun i =>
    (scalarZoom (lam i) (two_le_alphabet (ha i) (hN i))).decode (b i) (w i)
  update b w i :=
    (scalarZoom (lam i) (two_le_alphabet (ha i) (hN i))).update (b i) (w i)

/-- Cardinality of the simultaneous symbol alphabet. -/
theorem diagonalZoom_card :
    Fintype.card ((i : Fin n) → Fin (sizes i)) = ∏ i, sizes i := by
  simp only [Fintype.card_pi, Fintype.card_fin]

private theorem modal_step (hP : IsUnit P.det) (hA : A = P * diagonal lam * P⁻¹)
    (hB : B * R = P) (x v : Fin n → ℝ) :
    P⁻¹ *ᵥ matrixPlant A B x (R *ᵥ v) = diagonal lam *ᵥ (P⁻¹ *ᵥ x) + v := by
  have he : P⁻¹ * A = diagonal lam * P⁻¹ := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul P hP, one_mul]
  rw [matrixPlant, mulVec_add, mulVec_mulVec, he, mulVec_mulVec v, hB, mulVec_mulVec,
    nonsing_inv_mul P hP, one_mulVec, mulVec_mulVec]

private theorem modal_run (hP : IsUnit P.det) (hA : A = P * diagonal lam * P⁻¹)
    (hB : B * R = P) (x : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    let c := diagonalZoom P R lam sizes ha hN
    let p := (c.step (matrixPlant A B))^[k] (x, fun _ => .inl 1)
    let b := scalarZoom (lam i) (two_le_alphabet (ha i) (hN i))
    ((P⁻¹ *ᵥ p.1) i, p.2 i) =
      (b.step (scalarPlant (lam i)))^[k] ((P⁻¹ *ᵥ x) i, .inl 1) := by
  let c := diagonalZoom P R lam sizes ha hN
  let b := scalarZoom (lam i) (two_le_alphabet (ha i) (hN i))
  let g (p : (Fin n → ℝ) × (Fin n → ℝ ⊕ ℝ)) := ((P⁻¹ *ᵥ p.1) i, p.2 i)
  have hs (p) : g (c.step (matrixPlant A B) p) = b.step (scalarPlant (lam i)) (g p) := by
    simp only [g, c, FeedbackCodec.step, diagonalZoom, modal_step A P B R lam hP hA hB,
      Pi.add_apply, mulVec_diagonal]
    rfl
  exact Function.Semiconj.iterate_right (show Function.Semiconj g (c.step (matrixPlant A B))
    (b.step (scalarPlant (lam i))) from hs) k (x, fun _ => .inl 1)

/-- For a real diagonalization and arbitrary modal actuation (`B R = P`),
the product alphabet gives exponential convergence from every initial state.
For an invertible square `B` take `R = B⁻¹ P`. The prefactor includes the
finite search transient and the change of basis. -/
theorem diagonal_dataRate_sufficiency [NeZero n]
    (hP : IsUnit P.det) (hA : A = P * diagonal lam * P⁻¹) (hB : B * R = P) :
    let c := diagonalZoom P R lam sizes ha hN
    let f := matrixPlant A B
    let m₀ : Fin n → ℝ ⊕ ℝ := fun _ => .inl 1
    let ρ := Finset.univ.sup' Finset.univ_nonempty (fun i => |lam i| / sizes i)
    FiniteControl (∏ i, sizes i) (c.input f m₀) ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ x : Fin n → ℝ, let z := fun k : ℕ => ((c.step f)^[k] (x, m₀)).1
        (∃ C : ℝ, ∀ k : ℕ, ‖z k‖ ≤ ρ ^ k * C) ∧ Tendsto z atTop (𝓝 0) := by
  let c := diagonalZoom P R lam sizes ha hN
  let r := fun i => |lam i| / sizes i
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  have hi (i) : r i ≤ ρ := Finset.le_sup' r (Finset.mem_univ i)
  have hp : 0 < ρ := ((rate_bounds (ha 0) (hN 0)).1).trans_le (hi 0)
  have hr : ρ < 1 := (Finset.sup'_lt_iff _).mpr fun i _ => (rate_bounds (ha i) (hN i)).2
  refine ⟨c.finiteControl _ _ (diagonalZoom_card sizes), hp, hr, ?_⟩
  intro x
  let z := fun k : ℕ => ((c.step (matrixPlant A B))^[k] (x, fun _ => .inl 1)).1
  have hb (i : Fin n) : ∃ C : ℝ, ∀ k, |(P⁻¹ *ᵥ z k) i| ≤ (r i) ^ k * C := by
    obtain ⟨C, h⟩ := (scalarZoom_global (ha i) (hN i) ((P⁻¹ *ᵥ x) i)).1
    refine ⟨C, fun k => ?_⟩
    have he := congrArg Prod.fst (modal_run A P B R lam sizes ha hN hP hA hB x i k)
    exact (congrArg abs he).trans_le (h k)
  choose C hC using hb
  have hy (k : ℕ) : ‖P⁻¹ *ᵥ z k‖ ≤ ρ ^ k * ‖C‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hc : C i ≤ ‖C‖ := (le_abs_self _).trans (norm_le_pi_norm C i)
    have hri := (rate_bounds (ha i) (hN i)).1.le
    exact (hC i k).trans ((mul_le_mul_of_nonneg_left hc (pow_nonneg hri k)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hri (hi i) k) (norm_nonneg _)))
  let T := LinearMap.toContinuousLinearMap P.toLin'
  have hz (k : ℕ) : ‖z k‖ ≤ ρ ^ k * (‖T‖ * ‖C‖) := by
    have he : T (P⁻¹ *ᵥ z k) = z k := by
      change P *ᵥ (P⁻¹ *ᵥ z k) = z k
      rw [mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec]
    calc
      _ = ‖T (P⁻¹ *ᵥ z k)‖ := congrArg norm he.symm
      _ ≤ ‖T‖ * ‖P⁻¹ *ᵥ z k‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (ρ ^ k * ‖C‖) := mul_le_mul_of_nonneg_left (hy k) (norm_nonneg _)
      _ = _ := by ring
  exact ⟨⟨_, hz⟩, geometric_tendsto hp.le hr hz⟩

end Diagonal

end

end ControlPaperLib.DigitalImplementation
