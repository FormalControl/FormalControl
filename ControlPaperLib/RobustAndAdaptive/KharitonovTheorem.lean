import ControlPaperLib.Foundations.RouthHurwitz
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Lagrange

/-! # Hermite–Biehler and Kharitonov stability criteria

The proof rotates the imaginary axis to the real line. A polynomial with all roots
above that line has positive phase derivative there. Conversely, Lagrange interpolation
at the real zeros of one component expresses the quotient of the other component by
it as a sum of simple fractions. This gives a one-component criterion suitable for
varying the even and odd coefficients independently.

References: V. L. Kharitonov (1978), B. D. O. Anderson, E. I. Jury and M. Mansour
(low-order reductions), and S. P. Bhattacharyya, H. Chapellat and L. H. Keel (1995).
-/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open Polynomial ControlPaperLib.Foundations
open scoped ComplexConjugate

noncomputable section

/-- Recombine the even and odd coefficient polynomials as `h(s²) + s g(s²)`. -/
def parityPolynomial (h g : ℝ[X]) : ℝ[X] := h.comp (X ^ 2) + X * g.comp (X ^ 2)

/-- Real part on the imaginary axis. -/
def evenFrequency (h : ℝ[X]) : ℝ[X] := h.comp (-(X ^ 2))

/-- Imaginary part on the imaginary axis, including its zero at the origin. -/
def oddFrequency (g : ℝ[X]) : ℝ[X] := X * evenFrequency g

private abbrev liftPoly (q : ℝ[X]) := q.map (algebraMap ℝ ℂ)

private def pair (q r : ℝ[X]) := liftPoly q + C Complex.I * liftPoly r

private def Upper (P : ℂ[X]) : Prop :=
  ∀ z : ℂ, P.eval z = 0 → 0 < z.im

private theorem lift_eval (q : ℝ[X]) (x : ℝ) :
    (liftPoly q).eval (x : ℂ) = ↑(q.eval x) :=
  eval_map_apply (algebraMap ℝ ℂ) x

private theorem pair_eval (q r : ℝ[X]) (z : ℂ) :
    (pair q r).eval z = (liftPoly q).eval z + Complex.I * (liftPoly r).eval z := by
  simp [pair]

private theorem pair_rotate (q r : ℝ[X]) :
    Upper (pair q r) ↔ Upper (pair r (-q)) := by
  have aux (z : ℂ) : Complex.I * (pair r (-q)).eval z = (pair q r).eval z := by
    rw [pair_eval, pair_eval, show liftPoly (-q) = -liftPoly q from Polynomial.map_neg _, eval_neg, mul_add,
      ← mul_assoc, Complex.I_mul_I]
    simp [liftPoly, add_comm]
  unfold Upper
  simp_rw [← aux, mul_eq_zero, Complex.I_ne_zero, false_or]

private theorem pair_parity (h g : ℝ[X]) (z : ℂ) :
    (pair (evenFrequency h) (oddFrequency g)).eval z =
    (liftPoly (parityPolynomial h g)).eval (Complex.I * z) := by
  simp only [pair_eval, liftPoly, parityPolynomial, evenFrequency, oddFrequency, map_comp,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_neg, eval_add, eval_mul, eval_X, eval_comp, eval_neg, eval_pow,
    mul_pow, Complex.I_sq, neg_one_mul, mul_assoc]

/-- Evaluation of the parity decomposition on the imaginary axis. -/
theorem parityPolynomial_eval_imaginary (h g : ℝ[X]) (x : ℝ) :
    ((parityPolynomial h g).map (algebraMap ℝ ℂ)).eval (Complex.I * x) =
      ↑(h.eval (-(x ^ 2))) + Complex.I * ↑(x * g.eval (-(x ^ 2))) := by
  change (liftPoly _).eval _ = _
  rw [← pair_parity, pair_eval, lift_eval, lift_eval]
  simp [evenFrequency, oddFrequency, eval_comp]

private theorem parity_iff (h g : ℝ[X]) :
    IsHurwitzPoly (parityPolynomial h g) ↔ Upper (pair (evenFrequency h) (oddFrequency g)) := by
  constructor
  · intro hp z hz
    rw [pair_parity] at hz
    simpa using hp.2 _ hz
  · intro hu
    have hr (z : ℂ) (hz : (liftPoly (parityPolynomial h g)).eval z = 0) : z.re < 0 := by
      have e : Complex.I * (-(Complex.I * z)) = z := by
        rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
      simpa using hu (-(Complex.I * z)) (by rw [pair_parity, e, hz])
    refine ⟨fun e => ?_, hr⟩
    simpa using hr 0 (by simp [liftPoly, e])

private theorem Upper.ne {P : ℂ[X]} (hu : Upper P) : P ≠ 0 := by
  intro h
  simpa using hu 0 (by simp [h])

private theorem roots_nonempty {P : ℂ[X]} (hd : P.natDegree ≠ 0) :
    P.roots ≠ 0 := by
  intro h
  exact hd (by rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, h]; rfl)

private theorem Upper.strict {P : ℂ[X]} (hu : Upper P) (hd : P.natDegree ≠ 0)
    {z : ℂ} (hz : z.im < 0) :
    Complex.normSq (P.eval (conj z)) < Complex.normSq (P.eval z) := by
  have hne : P.eval z ≠ 0 := fun e => (hu z e).not_ge hz.le
  by_cases e : P.eval (conj z) = 0
  · rw [e, map_zero]
    exact Complex.normSq_pos.mpr hne
  have sp := IsAlgClosed.splits P
  rw [sp.eval_eq_prod_roots] at e
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  apply mul_lt_mul_of_pos_left _ (Complex.normSq_pos.mpr (leadingCoeff_ne_zero.mpr hu.ne))
  apply Multiset.prod_map_lt_prod_map (roots_nonempty hd)
  · intro a ha
    apply Complex.normSq_pos.mpr
    intro he
    apply e
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, he⟩), mul_zero]
  · intro a ha
    have h := hu a ((mem_roots hu.ne).mp ha)
    simp only [Function.comp_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith [mul_neg_of_neg_of_pos hz h]

private theorem conj_eval (q : ℝ[X]) (z : ℂ) :
    (liftPoly q).eval (conj z) = conj ((liftPoly q).eval z) := by
  simp only [liftPoly, eval_map, eval₂_eq_sum_range, map_sum, map_mul, map_pow,
    Complex.coe_algebraMap, Complex.conj_ofReal]

private theorem Upper.realRoots {q r : ℝ[X]} (hu : Upper (pair q r))
    (hd : (pair q r).natDegree ≠ 0) : q.Splits := by
  have aux (z : ℂ) (hz : (liftPoly q).eval z = 0) : 0 ≤ z.im := by
    by_contra! hn
    have h := hu.strict hd hn
    rw [pair_eval, pair_eval, conj_eval, conj_eval, hz, map_zero, zero_add, zero_add,
      map_mul, map_mul, Complex.normSq_conj] at h
    exact lt_irrefl _ h
  apply Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro z hz
  have he : (liftPoly q).eval z = 0 := (mem_roots'.mp hz).2
  have hl := aux z he
  have hr := aux (conj z) (by rw [conj_eval, he, map_zero])
  simp only [Complex.conj_im] at hr
  exact ⟨z.re, Complex.ext rfl (by simp; linarith)⟩

private theorem im_sum_pos (s : Multiset ℂ) (hs : s ≠ 0)
    (hp : ∀ a ∈ s, 0 < a.im) : 0 < s.sum.im := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_im]
    apply add_pos_of_pos_of_nonneg (hp _ (Multiset.mem_cons_self ..))
    by_cases he : s = 0
    · simp [he]
    exact (ih he fun b hb => hp _ (Multiset.mem_cons_of_mem hb)).le

private theorem Upper.phase {P : ℂ[X]} (hu : Upper P) (hd : P.natDegree ≠ 0) (x : ℝ) :
    0 < (P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im := by
  have hx : P.eval (x : ℂ) ≠ 0 := fun h => lt_irrefl 0 (hu _ h)
  rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hx]
  apply im_sum_pos _ (by simpa using roots_nonempty hd)
  intro a ha
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
  have h := hu _ ((mem_roots hu.ne).mp hz)
  have he : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun e => by rw [← e] at h; simp at h
  rw [one_div, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_pos h (Complex.normSq_pos.mpr he)

/-- All roots are real and simple. Nonzero constants are allowed. -/
def RealSimpleRoots (q : ℝ[X]) : Prop := q ≠ 0 ∧ q.Splits ∧ q.roots.Nodup

private def Crosses (q r : ℝ[X]) : Prop :=
  ∀ x : ℝ, q.eval x = 0 → q.derivative.eval x * r.eval x < 0

private theorem Upper.crosses {q r : ℝ[X]} (hu : Upper (pair q r))
    (hd : (pair q r).natDegree ≠ 0) : Crosses q r := by
  intro x hx
  have h := hu.phase hd x
  have e : derivative (pair q r) = pair q.derivative r.derivative := by
    simp [pair, liftPoly, derivative_map]
  rw [e, pair_eval, pair_eval, lift_eval, lift_eval, lift_eval, lift_eval, hx,
    Complex.div_im] at h
  simp only [Complex.ofReal_zero, zero_add, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_im, Complex.ofReal_re, neg_zero, mul_zero, zero_div, zero_sub,
    Complex.add_re, add_zero] at h
  exact neg_of_div_neg_left (neg_pos.mp h) (Complex.normSq_nonneg _)

private theorem Upper.simple {q r : ℝ[X]} (hu : Upper (pair q r))
    (hd : (pair q r).natDegree ≠ 0) : RealSimpleRoots q := by
  have hq : q ≠ 0 := by
    intro e
    have h := hu.crosses hd 0 (by simp [e])
    simp [e] at h
  refine ⟨hq, hu.realRoots hd, Multiset.nodup_iff_count_le_one.mpr fun x => ?_⟩
  rw [count_roots]
  by_contra! h
  obtain ⟨h₁, h₂⟩ := (one_lt_rootMultiplicity_iff_isRoot hq).mp h
  simpa [IsRoot.def.mp h₂] using hu.crosses hd x h₁

private theorem RealSimpleRoots.factor {q : ℝ[X]} (hq : RealSimpleRoots q) :
    q = C q.leadingCoeff * Lagrange.nodal q.roots.toFinset id := by
  have h : q.roots.toFinset.val = q.roots :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hq.2.2)
  rw [Lagrange.nodal, Finset.prod, h]
  exact hq.2.1.eq_prod_roots

private def cofactor (q : ℝ[X]) (x : ℝ) : ℝ[X] :=
  C q.leadingCoeff * Lagrange.nodal (q.roots.toFinset.erase x) id

private theorem RealSimpleRoots.cofactor_eq {q : ℝ[X]} (hq : RealSimpleRoots q)
    {x : ℝ} (hx : x ∈ q.roots.toFinset) : (X - C x) * cofactor q x = q := by
  unfold cofactor
  rw [mul_left_comm]
  exact (congrArg (C q.leadingCoeff * ·)
    (Lagrange.nodal_eq_mul_nodal_erase (v := id) hx).symm).trans hq.factor.symm

private theorem RealSimpleRoots.at_root {q : ℝ[X]} (hq : RealSimpleRoots q)
    {x : ℝ} (hx : x ∈ q.roots.toFinset) : (cofactor q x).eval x = q.derivative.eval x := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval x) (hq.cofactor_eq hx)
  simpa [derivative_mul] using h

private theorem RealSimpleRoots.interpolate {q r : ℝ[X]} (hq : RealSimpleRoots q)
    (hc : Crosses q r) :
    r % q = ∑ x ∈ q.roots.toFinset, C (r.eval x / q.derivative.eval x) * cofactor q x := by
  have card : q.degree = ↑q.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hq.2.2, hq.2.1.degree_eq_card_roots hq.1]
  apply eq_of_degrees_lt_of_eval_index_eq q.roots.toFinset (Function.injective_id.injOn)
  · rw [← card]
    exact degree_mod_lt _ hq.1
  · apply lt_of_le_of_lt (degree_sum_le ..)
    apply (Finset.sup_lt_iff (by simp)).mpr
    intro x hx
    have h := hc x ((mem_roots hq.1).mp (Multiset.mem_toFinset.mp hx))
    rw [degree_C_mul (div_ne_zero (right_ne_zero_of_mul h.ne) (left_ne_zero_of_mul h.ne)),
      cofactor, degree_C_mul (leadingCoeff_ne_zero.mpr hq.1)]
    rw [Lagrange.degree_nodal]
    exact WithBot.coe_lt_coe.mpr (Finset.card_erase_lt_of_mem hx)
  intro x hx
  have he : q.eval x = 0 := (mem_roots hq.1).mp (Multiset.mem_toFinset.mp hx)
  have hn := left_ne_zero_of_mul (hc x he).ne
  have eq := congrArg (eval x) (EuclideanDomain.div_add_mod r q)
  simp only [eval_add, eval_mul, he, zero_mul, zero_add] at eq
  simp only [id_eq, eval_finsetSum, eval_mul, eval_C]
  rw [eq, Finset.sum_eq_single_of_mem x hx, hq.at_root hx, div_mul_cancel₀ _ hn]
  intro y _ hy
  have hxy : x ∈ q.roots.toFinset.erase y := Finset.mem_erase.mpr ⟨hy.symm, hx⟩
  have hz : (Lagrange.nodal (q.roots.toFinset.erase y) id).eval x = 0 :=
    Lagrange.eval_nodal_at_node hxy
  simp [cofactor, hz]

private theorem RealSimpleRoots.fractions {q r : ℝ[X]} (hq : RealSimpleRoots q)
    (hc : Crosses q r) (z : ℂ) (hz : (liftPoly q).eval z ≠ 0) :
    (liftPoly r).eval z / (liftPoly q).eval z = (liftPoly (r / q)).eval z +
      ∑ x ∈ q.roots.toFinset, (↑(r.eval x / q.derivative.eval x) : ℂ) / (z - x) := by
  have eq := EuclideanDomain.div_add_mod r q
  rw [hq.interpolate hc] at eq
  have h := congrArg (fun p : ℝ[X] => (liftPoly p).eval z) eq
  simp only [liftPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
    map_C, eval_add, eval_mul, eval_finsetSum, eval_C, Complex.coe_algebraMap] at h
  rw [← h, add_div, mul_div_cancel_left₀ _ hz, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have e := congrArg (fun p : ℝ[X] => (liftPoly p).eval z) (hq.cofactor_eq hx)
  simp only [liftPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, map_C,
    eval_mul, eval_sub, eval_X, eval_C, Complex.coe_algebraMap] at e
  rw [← e, mul_div_mul_right _ _ (right_ne_zero_of_mul (e.trans_ne hz))]

private def Slope (q r : ℝ[X]) : Prop :=
  r.natDegree < q.natDegree ∨
  (r.natDegree = q.natDegree + 1 ∧ 0 < r.leadingCoeff * q.leadingCoeff)

private theorem Slope.im_nonpos {q r : ℝ[X]} (hd : Slope q r) (hq : q ≠ 0)
    {z : ℂ} (hz : z.im ≤ 0) : ((liftPoly (r / q)).eval z).im ≤ 0 := by
  rcases hd with h | ⟨h, hl⟩
  · rw [(Polynomial.div_eq_zero_iff hq).mpr (degree_lt_degree h)]
    simp [liftPoly]
  have hr := ne_zero_of_natDegree_gt (show 0 < r.natDegree by omega)
  have hle : q.degree ≤ r.degree := (degree_lt_degree (by omega : q.natDegree < r.natDegree)).le
  have hn : r / q ≠ 0 := mt (Polynomial.div_eq_zero_iff hq).mp (not_lt.mpr hle)
  have he := degree_add_div hq hle
  rw [degree_eq_natDegree hq, degree_eq_natDegree hn, degree_eq_natDegree hr,
    ← Nat.cast_add, Nat.cast_inj] at he
  have hd' : (r / q).natDegree = 1 := by omega
  have hc : 0 < (r / q).coeff 1 := by
    rw [← hd', ← leadingCoeff, leadingCoeff_div hle]
    exact (div_pos_iff.mpr (mul_pos_iff.mp hl))
  rw [eq_X_add_C_of_natDegree_le_one hd'.le]
  simpa [liftPoly] using mul_nonpos_of_nonneg_of_nonpos hc.le hz

private theorem upper_of_crosses {q r : ℝ[X]} (hq : RealSimpleRoots q)
    (hc : Crosses q r) (hd : Slope q r) : Upper (pair q r) := by
  intro z he
  rw [pair_eval] at he
  by_contra! hz
  by_cases h : (liftPoly q).eval z = 0
  · obtain ⟨x, rfl⟩ := hq.2.1.mem_range_of_isRoot hq.1 (i := algebraMap ℝ ℂ) h
    change (liftPoly q).eval (x : ℂ) = 0 at h
    rw [Complex.coe_algebraMap, h, zero_add] at he
    rw [lift_eval, Complex.ofReal_eq_zero] at h
    have hx := right_ne_zero_of_mul (hc _ h).ne
    exact hx (Complex.ofReal_eq_zero.mp (by
      rw [← lift_eval]
      exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero))
  have ei : (liftPoly r).eval z / (liftPoly q).eval z = Complex.I := by
    apply (div_eq_iff h).mpr
    rw [eq_neg_of_add_eq_zero_left he, mul_neg, ← mul_assoc, Complex.I_mul_I]
    ring
  have hi := congrArg Complex.im ((hq.fractions hc z h).symm.trans ei)
  rw [Complex.add_im, Complex.im_sum, Complex.I_im] at hi
  have hs : (∑ x ∈ q.roots.toFinset,
      ((↑(r.eval x / q.derivative.eval x) : ℂ) / (z - x)).im) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have hx' := hc x ((mem_roots hq.1).mp (Multiset.mem_toFinset.mp hx))
    have hneg : r.eval x / q.derivative.eval x < 0 := by
      rw [div_neg_iff]
      exact mul_neg_iff.mp (by rwa [mul_comm])
    rw [Complex.div_im, Complex.ofReal_im, zero_mul, zero_div, zero_sub, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg_of_nonpos_of_nonpos hneg.le hz)
      (Complex.normSq_nonneg _))
  linarith [hd.im_nonpos hq.1 hz]

private theorem pair_degree {q r : ℝ[X]} (h : q.natDegree ≠ r.natDegree) :
    (pair q r).natDegree ≠ 0 := by
  have e : (C Complex.I * liftPoly r).natDegree = r.natDegree := by
    rw [natDegree_C_mul Complex.I_ne_zero, natDegree_map]
  have e' : (liftPoly q).natDegree = q.natDegree := natDegree_map _
  unfold pair
  rcases lt_or_gt_of_ne h with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega), e]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega), e']
    omega

private theorem simple_of_crosses {q r : ℝ[X]} (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : q.Splits) (hs' : r.Splits) (hc : Crosses q r) (hc' : Crosses r (-q)) :
    RealSimpleRoots (q * r) := by
  have hn := mul_ne_zero hq hr
  refine ⟨hn, hs.mul hs', Multiset.nodup_iff_count_le_one.mpr fun x => ?_⟩
  rw [count_roots]
  by_contra! h
  obtain ⟨hx, he⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp h
  rw [IsRoot.def, eval_mul, mul_eq_zero] at hx
  rw [IsRoot.def, derivative_mul, eval_add, eval_mul, eval_mul] at he
  rcases hx with hx | hx
  · rw [hx, zero_mul, add_zero] at he
    exact (hc x hx).ne he
  · have hu := hc' x hx
    rw [eval_neg, mul_neg] at hu
    rw [hx, mul_zero, zero_add, mul_comm] at he
    exact (neg_neg_iff_pos.mp hu).ne' he

/-- Strict interlacing with the higher-degree polynomial first. In the combined
decreasing order, roots of `q` occupy positions 0, 2, 4, ... and roots of `r`
occupy positions 1, 3, 5, ... . Simplicity of the product excludes shared roots. -/
def StrictlyInterlace (q r : ℝ[X]) : Prop :=
  q.natDegree = r.natDegree + 1 ∧ RealSimpleRoots (q * r) ∧
    ∀ x : ℝ, (q * r).eval x = 0 →
      (q.eval x = 0 ↔ Even ((q * r).roots.toFinset.filter (x < ·)).card)

private theorem RealSimpleRoots.sign {p : ℝ[X]} (hp : RealSimpleRoots p)
    (hl : p.leadingCoeff < 0) {x : ℝ} (hx : p.eval x = 0) :
    p.derivative.eval x < 0 ↔ Even (p.roots.toFinset.filter (x < ·)).card := by
  have hm : x ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp.1).mpr hx)
  let s := p.roots.toFinset.erase x
  have he : (s.filter (x < ·)) = p.roots.toFinset.filter (x < ·) := by
    ext a
    simp only [s, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  have eq : (∏ a ∈ s, (x - a)) =
      (-1 : ℝ) ^ (p.roots.toFinset.filter (x < ·)).card * ∏ a ∈ s, |x - a| := by
    rw [← he, ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    split
    · rename_i h
      rw [abs_of_neg (sub_neg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)), one_mul]
  have hp' : 0 < ∏ a ∈ s, |x - a| := Finset.prod_pos fun a ha =>
    abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm)
  rw [← hp.at_root hm, cofactor, eval_mul, eval_C, Lagrange.eval_nodal]
  change p.leadingCoeff * (∏ a ∈ s, (x - a)) < 0 ↔ _
  rw [eq, ← mul_assoc, mul_neg_iff, mul_neg_iff]
  simp [hl, hp', not_lt.mpr hl.le, not_lt.mpr hp'.le, neg_one_pow_eq_ite]
  split <;> simp_all only [zero_lt_one, not_lt.mpr (neg_nonpos.mpr zero_le_one)]

private theorem upper_iff_interlace {q r : ℝ[X]} (hd : q.natDegree = r.natDegree + 1)
    (hl : q.leadingCoeff * r.leadingCoeff < 0) :
    Upper (pair q r) ↔ StrictlyInterlace q r := by
  have hn : q.natDegree ≠ r.natDegree := by omega
  constructor
  · intro hu
    have hr := (pair_rotate q r).mp hu
    have hd' := pair_degree (q := r) (r := -q) (by rw [natDegree_neg]; exact Ne.symm hn)
    have hc := hu.crosses (pair_degree hn)
    have hc' := hr.crosses hd'
    obtain ⟨hq, hs, _⟩ := hu.simple (pair_degree hn)
    obtain ⟨hr', hs', _⟩ := hr.simple hd'
    have hp := simple_of_crosses hq hr' hs hs' hc hc'
    refine ⟨hd, hp, fun x hx => ?_⟩
    rw [← hp.sign (by rw [leadingCoeff_mul]; exact hl) hx, derivative_mul, eval_add,
      eval_mul, eval_mul]
    constructor
    · intro h
      rw [h, zero_mul, add_zero]
      exact hc x h
    · intro h
      by_contra hq'
      rw [eval_mul, mul_eq_zero] at hx
      have e := hx.resolve_left hq'
      have h' := hc' x e
      rw [eval_neg, mul_neg] at h'
      rw [e, mul_zero, zero_add, mul_comm] at h
      linarith
  · rintro ⟨_, hp, h⟩
    have ⟨hq, hr⟩ := mul_ne_zero_iff.mp hp.1
    have hs := ((splits_mul hq hr).mp hp.2.1).1
    have hc : Crosses q r := by
      intro x hx
      have he : (q * r).eval x = 0 := by rw [eval_mul, hx, zero_mul]
      have ht := (hp.sign (by rw [leadingCoeff_mul]; exact hl) he).mpr ((h x he).mp hx)
      simpa only [derivative_mul, eval_add, eval_mul, hx, zero_mul, add_zero] using ht
    apply upper_of_crosses _ hc (.inl (by omega))
    refine ⟨hq, hs, Multiset.nodup_iff_count_le_one.mpr fun x => ?_⟩
    rw [count_roots]
    by_contra! h'
    obtain ⟨hx, he⟩ := (one_lt_rootMultiplicity_iff_isRoot hq).mp h'
    simpa [IsRoot.def.mp he] using hc x hx

private theorem interlace_neg (q r : ℝ[X]) :
    StrictlyInterlace q (-r) ↔ StrictlyInterlace q r := by
  simp [StrictlyInterlace, RealSimpleRoots, splits_iff_card_roots]

private theorem even_coeff (h g : ℝ[X]) (j : ℕ) :
    (parityPolynomial h g).coeff (2 * j) = h.coeff j := by
  unfold parityPolynomial
  rw [coeff_add, ← expand_eq_comp_X_pow, coeff_expand_mul' (by decide : 0 < 2)]
  cases j with
  | zero => simp
  | succ j =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, coeff_X_mul,
      ← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), add_zero]

private theorem odd_coeff (h g : ℝ[X]) (j : ℕ) :
    (parityPolynomial h g).coeff (2 * j + 1) = g.coeff j := by
  unfold parityPolynomial
  rw [coeff_add, coeff_X_mul, ← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2),
    ite_eq_right (by omega), zero_add, ← expand_eq_comp_X_pow, coeff_expand_mul' (by decide : 0 < 2)]

private theorem coeff_sign {p : ℝ[X]} (hp : IsHurwitzPoly p) {k : ℕ} (hk : k ≤ p.natDegree) :
    0 < p.coeff k * p.leadingCoeff := by
  have hc : IsHurwitzPoly (C p.leadingCoeff⁻¹) := by
    simp [IsHurwitzPoly, hp.1, IsRoot]
  have ht := isHurwitzPoly_coeff_pos_of_monic (monic_mul_leadingCoeff_inv hp.1)
    (isHurwitzPoly_mul_iff.mpr ⟨hp, hc⟩) (k := k)
    (by rw [natDegree_mul_leadingCoeff_inv _ hp.1]; exact hk)
  rw [coeff_mul_C, ← div_eq_mul_inv] at ht
  exact mul_pos_iff.mpr (div_pos_iff.mp ht)

private theorem parity_data {h g : ℝ[X]} (hp : IsHurwitzPoly (parityPolynomial h g))
    (hn : 0 < (parityPolynomial h g).natDegree) :
    (h.natDegree = g.natDegree ∨ h.natDegree = g.natDegree + 1) ∧
    0 < h.leadingCoeff * g.leadingCoeff := by
  let n := (parityPolynomial h g).natDegree
  have he := coeff_sign hp (k := 2 * (n / 2)) (by unfold n; omega)
  have ho := coeff_sign hp (k := 2 * ((n - 1) / 2) + 1) (by unfold n; omega)
  rw [even_coeff] at he
  rw [odd_coeff] at ho
  have eh : h.natDegree = n / 2 := by
    apply le_antisymm _ (le_natDegree_of_ne_zero (left_ne_zero_of_mul he.ne'))
    by_contra! ht
    have hne := ne_zero_of_natDegree_gt (show 0 < h.natDegree by omega)
    have e := coeff_eq_zero_of_natDegree_lt
      (show (parityPolynomial h g).natDegree < 2 * h.natDegree by change n < _; omega)
    rw [even_coeff] at e
    exact leadingCoeff_ne_zero.mpr hne e
  have eg : g.natDegree = (n - 1) / 2 := by
    apply le_antisymm _ (le_natDegree_of_ne_zero (left_ne_zero_of_mul ho.ne'))
    by_contra! ht
    have hne := ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega)
    have e := coeff_eq_zero_of_natDegree_lt
      (show (parityPolynomial h g).natDegree < 2 * g.natDegree + 1 by change n < _; omega)
    rw [odd_coeff] at e
    exact leadingCoeff_ne_zero.mpr hne e
  refine ⟨by omega, ?_⟩
  rw [leadingCoeff, leadingCoeff, eh, eg]
  rcases mul_pos_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases mul_pos_iff.mp ho with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact mul_pos h₁ h₃
  · exact (h₂.not_ge h₄.le).elim
  · exact (h₄.not_ge h₂.le).elim
  · exact mul_pos_of_neg_of_neg h₁ h₃

private theorem freq_deg (h : ℝ[X]) : (evenFrequency h).natDegree = 2 * h.natDegree := by
  simp [evenFrequency, natDegree_comp, mul_comm]

private theorem freq_lc (h : ℝ[X]) :
    (evenFrequency h).leadingCoeff = h.leadingCoeff * (-1) ^ h.natDegree := by
  rw [evenFrequency, leadingCoeff_comp (by simp)]
  simp

private theorem freq_ne {h : ℝ[X]} (hh : h ≠ 0) : evenFrequency h ≠ 0 := by
  apply leadingCoeff_ne_zero.mp
  rw [freq_lc]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hh) (pow_ne_zero _ (by norm_num))

private theorem odd_deg {g : ℝ[X]} (hg : g ≠ 0) :
    (oddFrequency g).natDegree = 2 * g.natDegree + 1 := by
  rw [oddFrequency, natDegree_X_mul (freq_ne hg), freq_deg]

private theorem freq_orientation {h g : ℝ[X]} (hp : 0 < h.leadingCoeff * g.leadingCoeff) :
    (h.natDegree = g.natDegree →
      0 < (oddFrequency g).leadingCoeff * (evenFrequency h).leadingCoeff) ∧
    (h.natDegree = g.natDegree + 1 →
      (evenFrequency h).leadingCoeff * (oddFrequency g).leadingCoeff < 0) := by
  have he : (oddFrequency g).leadingCoeff = g.leadingCoeff * (-1) ^ g.natDegree := by
    rw [oddFrequency, leadingCoeff_mul, leadingCoeff_X, one_mul, freq_lc]
  have hs := mul_pos hp (sq_pos_of_ne_zero (pow_ne_zero g.natDegree
    (by norm_num : (-1 : ℝ) ≠ 0)))
  constructor
  · intro hd
    rw [he, freq_lc, hd]
    convert hs using 1
    ring
  · intro hd
    rw [he, freq_lc, hd, pow_succ]
    convert neg_lt_zero.mpr hs using 1
    ring

/-- Hermite–Biehler for every nonconstant real polynomial in parity form. The
higher-degree component supplies both extreme roots. The leading coefficients of
the two coefficient polynomials have the same nonzero sign. This formulation
also covers negative leading coefficients by sign invariance. -/
theorem hermiteBiehler (h g : ℝ[X]) (hn : 0 < (parityPolynomial h g).natDegree) :
    IsHurwitzPoly (parityPolynomial h g) ↔
    0 < h.leadingCoeff * g.leadingCoeff ∧
      (StrictlyInterlace (evenFrequency h) (oddFrequency g) ∨
        StrictlyInterlace (oddFrequency g) (evenFrequency h)) := by
  constructor
  · intro hp
    obtain ⟨hd, hl⟩ := parity_data hp hn
    have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
    have hu := (parity_iff h g).mp hp
    refine ⟨hl, ?_⟩
    rcases hd with hd | hd
    · right
      rw [← interlace_neg, ← upper_iff_interlace (by rw [natDegree_neg, odd_deg hg, freq_deg, hd])
        (by rw [leadingCoeff_neg, mul_neg]; exact neg_lt_zero.mpr ((freq_orientation hl).1 hd))]
      exact (pair_rotate _ _).mp hu
    · left
      exact (upper_iff_interlace (by rw [freq_deg, odd_deg hg]; omega)
        ((freq_orientation hl).2 hd)).mp hu
  · rintro ⟨hl, hi⟩
    have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
    apply (parity_iff _ _).mpr
    rcases hi with hi | hi
    · have hd := hi.1
      rw [freq_deg, odd_deg hg] at hd
      exact (upper_iff_interlace hi.1 ((freq_orientation hl).2 (by omega))).mpr hi
    · have hd := hi.1
      rw [freq_deg, odd_deg hg] at hd
      apply (pair_rotate _ _).mpr
      rw [upper_iff_interlace (by rw [natDegree_neg]; exact hi.1) (by
        rw [leadingCoeff_neg, mul_neg]
        exact neg_lt_zero.mpr ((freq_orientation hl).1 (by omega)))]
      exact (interlace_neg _ _).mpr hi

/-- The degree-zero case has no phase crossings and the odd component vanishes. -/
theorem hermiteBiehler_constant (c : ℝ) : IsHurwitzPoly (C c) ↔ c ≠ 0 := by
  by_cases h : c = 0 <;> simp [IsHurwitzPoly, IsRoot, h]

/-- The polynomial formed by the coefficients with indices `2j + d ≤ n`,
where the parity offset `d` is 0 or 1. -/
def coefficientPart (n d : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range ((n + 2 - d) / 2), C (a (2 * j + d)) * X ^ j

/-- The real polynomial with the supplied coefficients from 0 through `n`. -/
def intervalPolynomial (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  parityPolynomial (coefficientPart n 0 a) (coefficientPart n 1 a)

private theorem part_coeff (n d : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (coefficientPart n d a).coeff j = if 2 * j + d ≤ n then a (2 * j + d) else 0 := by
  simp [coefficientPart, coeff_X_pow, mul_ite,
    show j < (n + 2 - d) / 2 ↔ 2 * j + d ≤ n by omega]

/-- Every coefficient inside the prescribed range is reproduced exactly. -/
theorem intervalPolynomial_coeff (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    (intervalPolynomial n a).coeff i = if i ≤ n then a i else 0 := by
  unfold intervalPolynomial
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show i = 2 * j by omega, even_coeff, part_coeff, Nat.add_zero]
  · rw [hj, odd_coeff, part_coeff]

/-- Canonical decomposition into even and odd coefficients, for any real polynomial. -/
theorem parityPolynomial_decomposition (p : ℝ[X]) :
    p = parityPolynomial (coefficientPart p.natDegree 0 p.coeff)
      (coefficientPart p.natDegree 1 p.coeff) := by
  change p = intervalPolynomial p.natDegree p.coeff
  ext i
  rw [intervalPolynomial_coeff]
  split
  · rfl
  · rename_i hi
    exact coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)

/-- The usual positive-leading-coefficient form, including the constant case.
The two component polynomials are extracted from the actual coefficients of `p`. -/
theorem hermiteBiehler_of_positive (p : ℝ[X]) (hp : 0 < p.leadingCoeff) :
    let h := coefficientPart p.natDegree 0 p.coeff
    let g := coefficientPart p.natDegree 1 p.coeff
    IsHurwitzPoly p ↔ p.natDegree = 0 ∨
      (0 < h.leadingCoeff ∧ 0 < g.leadingCoeff ∧
        (StrictlyInterlace (evenFrequency h) (oddFrequency g) ∨
          StrictlyInterlace (oddFrequency g) (evenFrequency h))) := by
  let h := coefficientPart p.natDegree 0 p.coeff
  let g := coefficientPart p.natDegree 1 p.coeff
  have he : p = parityPolynomial h g := parityPolynomial_decomposition p
  by_cases hn : p.natDegree = 0
  · have hne := leadingCoeff_ne_zero.mp hp.ne'
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hn
    have hs : IsHurwitzPoly p := by
      rw [← hc, hermiteBiehler_constant]
      exact fun hzero => hne (by rw [← hc, hzero, C_0])
    exact iff_of_true hs (.inl hn)
  have hd : 0 < (parityPolynomial h g).natDegree := he ▸ Nat.pos_of_ne_zero hn
  have hb : IsHurwitzPoly p ↔ _ := (show IsHurwitzPoly p ↔
    IsHurwitzPoly (parityPolynomial h g) by rw [he]).trans (hermiteBiehler h g hd)
  constructor
  · intro hs
    obtain ⟨hl, hi⟩ := hb.mp hs
    have hne := leadingCoeff_ne_zero.mp (left_ne_zero_of_mul hl.ne')
    have hle : 2 * h.natDegree ≤ p.natDegree := le_natDegree_of_ne_zero (by
      rw [he, even_coeff]
      exact leadingCoeff_ne_zero.mpr hne)
    have hpos := pos_of_mul_pos_left (coeff_sign hs hle) hp.le
    rw [he, even_coeff] at hpos
    exact .inr ⟨hpos, pos_of_mul_pos_right hl hpos.le, hi⟩
  · rintro (hz | ⟨hh, hg, hi⟩)
    · exact (hn hz).elim
    · exact hb.mpr ⟨mul_pos hh hg, hi⟩

private theorem interval_degree {n : ℕ} {a : ℕ → ℝ} (ha : a n ≠ 0) :
    (intervalPolynomial n a).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [intervalPolynomial_coeff, ite_eq_right hi.not_ge]
  · simpa [intervalPolynomial_coeff] using ha

/-- Independent coefficient bounds on the entire finite index range. -/
def InCoefficientBox (n : ℕ) (l u a : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, l i ≤ a i ∧ a i ≤ u i

/-- Robust Hurwitz stability of the closed interval polynomial family. -/
def IntervalHurwitz (n : ℕ) (l u : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, InCoefficientBox n l u a → IsHurwitzPoly (intervalPolynomial n a)

/-- Choose lower, upper, lower, ... in each parity subsequence when `high`
is false, and upper, lower, upper, ... when it is true. -/
def alternatingBound (l u : ℕ → ℝ) (high : Bool) (i : ℕ) : ℝ :=
  if Even (i / 2) then (if high then u i else l i) else (if high then l i else u i)

/-- Combine either of the two real-part bounds with either imaginary-part bound. -/
def kharitonovVertex (n : ℕ) (l u : ℕ → ℝ) (e o : Bool) : ℝ[X] :=
  parityPolynomial (coefficientPart n 0 (alternatingBound l u e))
    (coefficientPart n 1 (alternatingBound l u o))

/-- K₁ starts with `l₀, l₁, u₂, u₃`. -/
def K₁ (n : ℕ) (l u : ℕ → ℝ) := kharitonovVertex n l u false false

/-- K₂ starts with `u₀, u₁, l₂, l₃`. -/
def K₂ (n : ℕ) (l u : ℕ → ℝ) := kharitonovVertex n l u true true

/-- K₃ starts with `u₀, l₁, l₂, u₃`. -/
def K₃ (n : ℕ) (l u : ℕ → ℝ) := kharitonovVertex n l u true false

/-- K₄ starts with `l₀, u₁, u₂, l₃`. -/
def K₄ (n : ℕ) (l u : ℕ → ℝ) := kharitonovVertex n l u false true

private theorem bound_mem {n : ℕ} {l u : ℕ → ℝ} (h : ∀ i ≤ n, l i ≤ u i) (b : Bool) :
    InCoefficientBox n l u (alternatingBound l u b) := by
  intro i hi
  cases b <;> unfold alternatingBound <;> split <;> simp [h i hi]

/-- The vertex coefficient sequence uses independent choices on the even and odd indices. -/
theorem kharitonovVertex_eq (n : ℕ) (l u : ℕ → ℝ) (e o : Bool) :
    kharitonovVertex n l u e o = intervalPolynomial n
      (fun i => if Even i then alternatingBound l u e i else alternatingBound l u o i) := by
  let a (i : ℕ) := if Even i then alternatingBound l u e i else alternatingBound l u o i
  have he : coefficientPart n 0 a = coefficientPart n 0 (alternatingBound l u e) := by
    simp [coefficientPart, a]
  have ho : coefficientPart n 1 a = coefficientPart n 1 (alternatingBound l u o) := by
    simp [coefficientPart, a, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _)]
  change _ = intervalPolynomial n a
  rw [intervalPolynomial, he, ho]
  rfl

private theorem vertex_mem {n : ℕ} {l u : ℕ → ℝ} (h : ∀ i ≤ n, l i ≤ u i)
    (hf : IntervalHurwitz n l u) (e o : Bool) : IsHurwitzPoly (kharitonovVertex n l u e o) := by
  rw [kharitonovVertex_eq]
  apply hf
  intro i hi
  dsimp only
  split
  · exact bound_mem h e i hi
  · exact bound_mem h o i hi

/-- At every squared frequency the alternating endpoints bound both coefficient
polynomials, including at frequency zero. -/
theorem kharitonov_bounds {n d : ℕ} {l u a : ℕ → ℝ} (ha : InCoefficientBox n l u a)
    (hd : d ≤ 1) (x : ℝ) :
    (coefficientPart n d (alternatingBound l u false)).eval (-(x ^ 2)) ≤
      (coefficientPart n d a).eval (-(x ^ 2)) ∧
    (coefficientPart n d a).eval (-(x ^ 2)) ≤
      (coefficientPart n d (alternatingBound l u true)).eval (-(x ^ 2)) := by
  simp only [coefficientPart, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  constructor <;> apply Finset.sum_le_sum <;> intro j hj <;>
    rw [Finset.mem_range] at hj <;>
    obtain ⟨hl, hu⟩ := ha (2 * j + d) (by omega) <;>
    simp only [alternatingBound, show (2 * j + d) / 2 = j by omega, Bool.false_eq_true,
      ite_false, ite_true] <;> by_cases h : Even j
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hl (h.pow_nonneg _)
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_pow]
    exact mul_le_mul_of_nonpos_right hu (neg_nonpos.mpr (by positivity))
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hu (h.pow_nonneg _)
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_pow]
    exact mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr (by positivity))

private theorem part_degree {n d : ℕ} {a : ℕ → ℝ} (hd : d ≤ n)
    (ha : a (2 * ((n - d) / 2) + d) ≠ 0) :
    (coefficientPart n d a).natDegree = (n - d) / 2 ∧
    (coefficientPart n d a).leadingCoeff = a (2 * ((n - d) / 2) + d) := by
  have e : (coefficientPart n d a).natDegree = (n - d) / 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [part_coeff, ite_eq_right (by omega)]
    · rw [part_coeff, ite_eq_left (by omega)]
      exact ha
  exact ⟨e, by rw [leadingCoeff, e, part_coeff, ite_eq_left (by omega)]⟩

private theorem sandwich_crosses {q r s t : ℝ[X]} (hl : Crosses q r) (hu : Crosses q t)
    (hb : ∀ x : ℝ, (r.eval x ≤ s.eval x ∧ s.eval x ≤ t.eval x) ∨
      (t.eval x ≤ s.eval x ∧ s.eval x ≤ r.eval x)) : Crosses q s := by
  intro x hx
  have hl' := hl x hx
  have hu' := hu x hx
  rcases hb x with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases le_total 0 (q.derivative.eval x) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ h) hu'
  · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left h₁ h) hl'
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ h) hl'
  · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left h₁ h) hu'

private theorem freq_degree_ne (h : ℝ[X]) {g : ℝ[X]} (hg : g ≠ 0) :
    (evenFrequency h).natDegree ≠ (oddFrequency g).natDegree := by
  rw [freq_deg, odd_deg hg]
  omega

private theorem odd_certificate {h g : ℝ[X]} (hp : IsHurwitzPoly (parityPolynomial h g))
    (hg : g ≠ 0) :
    RealSimpleRoots (oddFrequency g) ∧ Crosses (oddFrequency g) (-(evenFrequency h)) := by
  have hu := (pair_rotate _ _).mp ((parity_iff _ _).mp hp)
  have hd := pair_degree (q := oddFrequency g) (r := -evenFrequency h)
    (by rw [natDegree_neg]; exact (freq_degree_ne h hg).symm)
  exact ⟨hu.simple hd, hu.crosses hd⟩

private theorem from_odd {h g : ℝ[X]}
    (hd : h.natDegree = g.natDegree ∨ h.natDegree = g.natDegree + 1)
    (hl : 0 < h.leadingCoeff * g.leadingCoeff) (hs : RealSimpleRoots (oddFrequency g))
    (hc : Crosses (oddFrequency g) (-(evenFrequency h))) :
    IsHurwitzPoly (parityPolynomial h g) := by
  have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
  rw [parity_iff, pair_rotate]
  apply upper_of_crosses hs hc
  unfold Slope
  rw [natDegree_neg, odd_deg hg, freq_deg, leadingCoeff_neg, neg_mul]
  rcases hd with hd | hd
  · exact .inl (by omega)
  · exact .inr ⟨by omega, neg_pos.mpr ((freq_orientation hl).2 hd)⟩

private theorem from_even {h g : ℝ[X]}
    (hd : h.natDegree = g.natDegree ∨ h.natDegree = g.natDegree + 1)
    (hl : 0 < h.leadingCoeff * g.leadingCoeff) (hs : RealSimpleRoots (evenFrequency h))
    (hc : Crosses (evenFrequency h) (oddFrequency g)) :
    IsHurwitzPoly (parityPolynomial h g) := by
  have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
  rw [parity_iff]
  apply upper_of_crosses hs hc
  unfold Slope
  rw [odd_deg hg, freq_deg]
  rcases hd with hd | hd
  · exact .inr ⟨by omega, (freq_orientation hl).1 hd⟩
  · exact .inl (by omega)

/-- Hermite–Biehler with the odd part fixed. It suffices to inspect the
sign of the real part at the zeros of the imaginary part. -/
theorem hermiteBiehler_odd {h g : ℝ[X]}
    (hd : h.natDegree = g.natDegree ∨ h.natDegree = g.natDegree + 1)
    (hl : 0 < h.leadingCoeff * g.leadingCoeff) :
    IsHurwitzPoly (parityPolynomial h g) ↔ RealSimpleRoots (oddFrequency g) ∧
      ∀ x : ℝ, (oddFrequency g).eval x = 0 →
        0 < (oddFrequency g).derivative.eval x * (evenFrequency h).eval x := by
  have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
  have eq : IsHurwitzPoly (parityPolynomial h g) ↔
      RealSimpleRoots (oddFrequency g) ∧ Crosses (oddFrequency g) (-evenFrequency h) :=
    ⟨fun hp => odd_certificate hp hg, fun ⟨hs, hc⟩ => from_odd hd hl hs hc⟩
  simpa only [Crosses, eval_neg, mul_neg, neg_lt_zero] using eq

/-- Hermite–Biehler with the even part fixed. -/
theorem hermiteBiehler_even {h g : ℝ[X]}
    (hd : h.natDegree = g.natDegree ∨ h.natDegree = g.natDegree + 1)
    (hl : 0 < h.leadingCoeff * g.leadingCoeff) :
    IsHurwitzPoly (parityPolynomial h g) ↔ RealSimpleRoots (evenFrequency h) ∧
      ∀ x : ℝ, (evenFrequency h).eval x = 0 →
        (evenFrequency h).derivative.eval x * (oddFrequency g).eval x < 0 := by
  constructor
  · intro hp
    have hu := (parity_iff _ _).mp hp
    have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
    have hn := pair_degree (freq_degree_ne h hg)
    exact ⟨hu.simple hn, hu.crosses hn⟩
  · exact fun ⟨hs, hc⟩ => from_even hd hl hs hc

private theorem box_sign {n : ℕ} {l u : ℕ → ℝ} (h : ∀ i ≤ n, l i ≤ u i)
    (ht : 0 < l n ∨ u n < 0) (h₁ : IsHurwitzPoly (K₁ n l u)) (h₂ : IsHurwitzPoly (K₂ n l u)) :
    (∀ i ≤ n, 0 < l i) ∨ (∀ i ≤ n, u i < 0) := by
  have hc (b : Bool) (i : ℕ) (hi : i ≤ n) :
      0 < alternatingBound l u b i * alternatingBound l u b n := by
    have hp : IsHurwitzPoly (intervalPolynomial n (alternatingBound l u b)) := by
      cases b
      · exact h₁
      · exact h₂
    have hm := bound_mem h b n le_rfl
    have hn : alternatingBound l u b n ≠ 0 := ht.elim (fun hl => (hl.trans_le hm.1).ne')
      (fun hu => (hm.2.trans_lt hu).ne)
    have hd := interval_degree hn
    have hp' := coeff_sign hp (k := i) (by omega)
    simpa only [leadingCoeff, hd, intervalPolynomial_coeff, ite_eq_left hi,
      ite_eq_left (le_refl n)] using hp'
  rcases ht with ht | ht
  · left
    intro i hi
    have hp (b : Bool) := pos_of_mul_pos_left (hc b i hi)
      (ht.trans_le (bound_mem h b n le_rfl).1).le
    by_cases he : Even (i / 2)
    · simpa [alternatingBound, he] using hp false
    · simpa [alternatingBound, he] using hp true
  · right
    intro i hi
    have hp (b : Bool) : alternatingBound l u b i < 0 := by
      have hneg := (bound_mem h b n le_rfl).2.trans_lt ht
      exact ((mul_pos_iff.mp (hc b i hi)).resolve_left (fun hh => hneg.not_ge hh.2.le)).1
    by_cases he : Even (i / 2)
    · simpa [alternatingBound, he] using hp true
    · simpa [alternatingBound, he] using hp false

private theorem box_data {n : ℕ} {l u a b : ℕ → ℝ} (hn : 0 < n)
    (hs : (∀ i ≤ n, 0 < l i) ∨ (∀ i ≤ n, u i < 0))
    (ha : InCoefficientBox n l u a) (hb : InCoefficientBox n l u b) :
    ((coefficientPart n 0 a).natDegree = (coefficientPart n 1 b).natDegree ∨
      (coefficientPart n 0 a).natDegree = (coefficientPart n 1 b).natDegree + 1) ∧
    0 < (coefficientPart n 0 a).leadingCoeff * (coefficientPart n 1 b).leadingCoeff := by
  have hmul (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : 0 < a i * b j := by
    rcases hs with hs | hs
    · exact mul_pos ((hs i hi).trans_le (ha i hi).1) ((hs j hj).trans_le (hb j hj).1)
    · exact mul_pos_of_neg_of_neg ((ha i hi).2.trans_lt (hs i hi))
        ((hb j hj).2.trans_lt (hs j hj))
  have hl := hmul (2 * ((n - 0) / 2) + 0) (2 * ((n - 1) / 2) + 1) (by omega) (by omega)
  obtain ⟨hd, he⟩ := part_degree (n := n) (d := 0) (a := a) (by omega)
    (left_ne_zero_of_mul hl.ne')
  obtain ⟨hd', he'⟩ := part_degree (n := n) (d := 1) (a := b) hn (right_ne_zero_of_mul hl.ne')
  exact ⟨by omega, by rwa [he, he']⟩

/-- Kharitonov's four-vertex theorem for independent closed intervals of
fixed degree, for either sign of the leading interval. -/
theorem kharitonov {n : ℕ} {l u : ℕ → ℝ} (h : ∀ i ≤ n, l i ≤ u i)
    (ht : 0 < l n ∨ u n < 0) :
    IntervalHurwitz n l u ↔ IsHurwitzPoly (K₁ n l u) ∧ IsHurwitzPoly (K₂ n l u) ∧
      IsHurwitzPoly (K₃ n l u) ∧ IsHurwitzPoly (K₄ n l u) := by
  constructor
  · intro hf
    exact ⟨vertex_mem h hf false false, vertex_mem h hf true true,
      vertex_mem h hf true false, vertex_mem h hf false true⟩
  rintro ⟨h₁, h₂, h₃, h₄⟩ a ha
  by_cases hn : n = 0
  · subst n
    have he : intervalPolynomial 0 a = C (a 0) := by
      ext i
      cases i <;> simp [intervalPolynomial_coeff, coeff_C]
    rw [he, hermiteBiehler_constant]
    exact ht.elim (fun hl => (hl.trans_le (ha 0 le_rfl).1).ne')
      (fun hu => ((ha 0 le_rfl).2.trans_lt hu).ne)
  have hs := box_sign h ht h₁ h₂
  have hd {a b : ℕ → ℝ} (ha' : InCoefficientBox n l u a) (hb' : InCoefficientBox n l u b) :=
    box_data (Nat.pos_of_ne_zero hn) hs ha' hb'
  have row (o : Bool) :
      IsHurwitzPoly (parityPolynomial (coefficientPart n 0 a)
        (coefficientPart n 1 (alternatingBound l u o))) := by
    have hb := bound_mem h o
    have lo : IsHurwitzPoly (kharitonovVertex n l u false o) := by
      cases o
      · exact h₁
      · exact h₄
    have hi : IsHurwitzPoly (kharitonovVertex n l u true o) := by
      cases o
      · exact h₃
      · exact h₂
    obtain ⟨hd', hl⟩ := hd ha hb
    have hg := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hl.ne')
    obtain ⟨hr, hc⟩ := odd_certificate lo hg
    have hc' := (odd_certificate hi hg).2
    apply from_odd hd' hl hr
    apply sandwich_crosses hc hc'
    intro x
    have hx := kharitonov_bounds ha (d := 0) (by decide) x
    right
    simpa only [eval_neg, evenFrequency, eval_comp, eval_pow, eval_X, neg_le_neg_iff]
      using And.intro hx.2 hx.1
  have ev (b : Bool) := (hermiteBiehler_even (hd ha (bound_mem h b)).1
    (hd ha (bound_mem h b)).2).mp (row b)
  apply (hermiteBiehler_even (hd ha ha).1 (hd ha ha).2).mpr
  refine ⟨(ev false).1, sandwich_crosses (ev false).2 (ev true).2 ?_⟩
  intro x
  have hx := kharitonov_bounds ha (d := 1) (by decide) x
  simp only [oddFrequency, evenFrequency, eval_mul, eval_X, eval_comp, eval_neg, eval_pow]
  rcases le_total 0 x with hx' | hx'
  · exact .inl ⟨mul_le_mul_of_nonneg_left hx.1 hx', mul_le_mul_of_nonneg_left hx.2 hx'⟩
  · exact .inr ⟨mul_le_mul_of_nonpos_left hx.2 hx', mul_le_mul_of_nonpos_left hx.1 hx'⟩

private theorem cubic_criterion {a b c d : ℝ} (hd : 0 < d) :
    IsHurwitzPoly (C d * X ^ 3 + C c * X ^ 2 + C b * X + C a) ↔
    0 < c ∧ 0 < b ∧ 0 < a ∧ a * d < c * b := by
  have eq : C d * X ^ 3 + C c * X ^ 2 + C b * X + C a =
      C d * (X ^ 3 + C (c / d) * X ^ 2 + C (b / d) * X + C (a / d)) := by
    rw [mul_add, mul_add, mul_add, ← mul_assoc _ (C _), ← mul_assoc _ (C _),
      ← C_mul, ← C_mul, ← C_mul, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne',
      mul_div_cancel₀ _ hd.ne']
  rw [eq, isHurwitzPoly_mul_iff, hermiteBiehler_constant, and_iff_right hd.ne',
    routhHurwitz_deg3, div_pos_iff_of_pos_right hd, div_pos_iff_of_pos_right hd,
    div_pos_iff_of_pos_right hd]
  congr! 3
  field_simp

private theorem quartic_criterion {a b c d e : ℝ} (he : 0 < e) :
    IsHurwitzPoly (C e * X ^ 4 + C d * X ^ 3 + C c * X ^ 2 + C b * X + C a) ↔
    0 < d ∧ 0 < c ∧ 0 < b ∧ 0 < a ∧ e * b ^ 2 + d ^ 2 * a < d * c * b := by
  have eq : C e * X ^ 4 + C d * X ^ 3 + C c * X ^ 2 + C b * X + C a =
      C e * (X ^ 4 + C (d / e) * X ^ 3 + C (c / e) * X ^ 2 +
        C (b / e) * X + C (a / e)) := by
    simp only [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ he.ne']
  rw [eq, isHurwitzPoly_mul_iff, hermiteBiehler_constant, and_iff_right he.ne',
    routhHurwitz_deg4, div_pos_iff_of_pos_right he, div_pos_iff_of_pos_right he,
    div_pos_iff_of_pos_right he, div_pos_iff_of_pos_right he]
  congr! 4
  field_simp

private theorem cubic_shape (a : ℕ → ℝ) :
    intervalPolynomial 3 a = C (a 3) * X ^ 3 + C (a 2) * X ^ 2 + C (a 1) * X + C (a 0) := by
  norm_num [intervalPolynomial, parityPolynomial, coefficientPart, Finset.sum_range_succ,
    add_comp, mul_comp]
  ring

private theorem cubic_vertex (l u : ℕ → ℝ) :
    K₃ 3 l u = C (u 3) * X ^ 3 + C (l 2) * X ^ 2 + C (l 1) * X + C (u 0) := by
  norm_num [K₃, kharitonovVertex, parityPolynomial, coefficientPart, Finset.sum_range_succ,
    add_comp, mul_comp, alternatingBound, Nat.even_iff]
  ring

/-- Anderson–Jury–Mansour for cubics. With the constant and leading intervals
strictly positive, the single test is `u₀ + l₁ s + l₂ s² + u₃ s³`. -/
theorem andersonJuryMansour_deg3 {l u : ℕ → ℝ} (h : ∀ i ≤ 3, l i ≤ u i)
    (h₀ : 0 < l 0) (h₃ : 0 < l 3) :
    IntervalHurwitz 3 l u ↔ IsHurwitzPoly (K₃ 3 l u) := by
  refine ⟨fun hf => vertex_mem h hf true false, ?_⟩
  rw [cubic_vertex, cubic_criterion (h₃.trans_le (h 3 le_rfl))]
  rintro ⟨hc, hb, _, hd⟩ a ha
  have ha₀ := h₀.trans_le (ha 0 (by decide)).1
  have ha₃ := h₃.trans_le (ha 3 le_rfl).1
  have ha₁ := hb.trans_le (ha 1 (by decide)).1
  have ha₂ := hc.trans_le (ha 2 (by decide)).1
  rw [cubic_shape, cubic_criterion ha₃]
  refine ⟨ha₂, ha₁, ha₀, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul (ha 0 (by decide)).2 (ha 3 le_rfl).2 ha₃.le
    (h₀.trans_le (h 0 (by decide))).le)
    (hd.trans_le (mul_le_mul (ha 2 (by decide)).1 (ha 1 (by decide)).1 hb.le ha₂.le))

private theorem quartic_shape (l u : ℕ → ℝ) (e o : Bool) :
    kharitonovVertex 4 l u e o =
    C (if e then u 4 else l 4) * X ^ 4 + C (if o then l 3 else u 3) * X ^ 3 +
    C (if e then l 2 else u 2) * X ^ 2 + C (if o then u 1 else l 1) * X +
    C (if e then u 0 else l 0) := by
  norm_num [kharitonovVertex, parityPolynomial, coefficientPart, Finset.sum_range_succ,
    add_comp, mul_comp, alternatingBound, Nat.even_iff]
  ring

/-- Anderson–Jury–Mansour for quartics. Both tests use the upper real-part
envelope, with opposite choices for the odd coefficients. -/
theorem andersonJuryMansour_deg4 {l u : ℕ → ℝ} (h : ∀ i ≤ 4, l i ≤ u i)
    (h₀ : 0 < l 0) (h₄ : 0 < l 4) :
    IntervalHurwitz 4 l u ↔ IsHurwitzPoly (K₂ 4 l u) ∧ IsHurwitzPoly (K₃ 4 l u) := by
  refine ⟨fun hf => ⟨vertex_mem h hf true true, vertex_mem h hf true false⟩, ?_⟩
  rintro ⟨h₂, h₃⟩
  have lower (o : Bool) (hu : IsHurwitzPoly (kharitonovVertex 4 l u true o)) :
      IsHurwitzPoly (kharitonovVertex 4 l u false o) := by
    rw [quartic_shape] at hu ⊢
    simp only [Bool.false_eq_true, ite_false, ite_true] at hu ⊢
    rw [quartic_criterion (h₄.trans_le (h 4 le_rfl))] at hu
    rw [quartic_criterion h₄]
    obtain ⟨hd, hc, hb, _, hm⟩ := hu
    refine ⟨hd, hc.trans_le (h 2 (by decide)), hb, h₀, ?_⟩
    exact lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_right (h 4 le_rfl) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (h 0 (by decide)) (sq_nonneg _)))
      (hm.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h 2 (by decide)) hd.le) hb.le))
  exact (kharitonov h (.inl h₄)).mpr ⟨lower false h₃, h₂, h₃, lower true h₂⟩

-- On the squared-frequency axis the two parts of a quintic are quadratics.
private def quad (a b c t : ℝ) := a - b * t + c * t ^ 2

private theorem quad_secant (a b c x y : ℝ) :
    quad a b c y - quad a b c x = (y - x) * (c * (x + y) - b) := by
  unfold quad
  ring

private theorem quad_reflect {a b c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : 0 < x) (he : quad a b c x = 0) :
    ∃ y, 0 < y ∧ quad a b c y = 0 ∧ c * (x + y) = b := by
  let y := b / c - x
  have h : c * (x + y) = b := by
    dsimp [y]
    rw [add_sub_cancel, mul_div_cancel₀ _ hc.ne']
  have hxy : c * x * y = a := by
    unfold quad at he
    linear_combination x * h - he
  have hy := pos_of_mul_pos_right (hxy.trans_gt ha) (mul_pos hc hx).le
  refine ⟨y, hy, ?_, h⟩
  have h' := quad_secant a b c x y
  rwa [h, sub_self, mul_zero, he, sub_zero] at h'

private theorem quad_tail {a b c u v y : ℝ} (hc : 0 < c) (huv : u < v)
    (hu : quad a b c u < 0) (hv : 0 < quad a b c v) (hy : v ≤ y) :
    0 < quad a b c y := by
  have h := sub_pos.mpr (hu.trans hv)
  rw [quad_secant] at h
  have hp := pos_of_mul_pos_right h (sub_pos.mpr huv).le
  have he : 0 < c * (v + y) - b :=
    hp.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left
      (add_le_add huv.le hy) hc.le) (le_refl b))
  exact hv.trans_le (sub_nonneg.mp (by
    rw [quad_secant]
    exact mul_nonneg (sub_nonneg.mpr hy) he.le))

private theorem quad_transfer {a b c d e f : ℝ} (ha : 0 < a) (hc : 0 < c) (hf : 0 < f)
    (hex : ∃ x, 0 < x ∧ quad a b c x = 0)
    (hs : ∀ x, 0 < x → quad a b c x = 0 → 0 < (2 * c * x - b) * quad d e f x)
    {y : ℝ} (hy : 0 ≤ quad a b c y) (hdy : 0 < 2 * c * y - b) :
    0 < quad d e f y := by
  obtain ⟨x, hx, he⟩ := hex
  obtain ⟨z, hz, he', hsum⟩ := quad_reflect ha hc hx he
  have h₁ := hs x hx he
  have h₂ := hs z hz he'
  have step (u v : ℝ) (huv : u < v) (h : c * (u + v) = b) (hv : quad a b c v = 0)
      (hu' : 0 < (2 * c * u - b) * quad d e f u)
      (hv' : 0 < (2 * c * v - b) * quad d e f v) : 0 < quad d e f y := by
    have ht := mul_lt_mul_of_pos_left huv hc
    have hneg : 2 * c * u - b < 0 := by linarith only [ht, h]
    have hpos : 0 < 2 * c * v - b := by linarith only [ht, h]
    have hgu : quad d e f u < 0 :=
      ((mul_pos_iff.mp hu').resolve_left (fun k => hneg.not_ge k.1.le)).2
    have hgv := pos_of_mul_pos_right hv' hpos.le
    have hp : 0 < c * (v + y) - b := by linarith only [hpos, hdy]
    have heq := quad_secant a b c v y
    rw [hv, sub_zero] at heq
    rw [heq] at hy
    have hle := nonneg_of_mul_nonneg_left hy hp
    exact quad_tail hf huv hgu hgv (sub_nonneg.mp hle)
  rcases lt_trichotomy x z with h | h | h
  · exact step x z h hsum he' h₁ h₂
  · subst z
    have hzero : 2 * c * x - b = 0 := by linarith only [hsum]
    simp [hzero] at h₁
  · exact step z x h (by rwa [add_comm]) he h₂ h₁

private theorem quintic_eval (a : ℕ → ℝ) (d : ℕ) (hd : d ≤ 1) (x : ℝ) :
    (evenFrequency (coefficientPart 5 d a)).eval x =
      quad (a d) (a (2 + d)) (a (4 + d)) (x ^ 2) := by
  interval_cases d <;>
    norm_num [evenFrequency, eval_comp, coefficientPart, Finset.sum_range_succ, quad] <;> ring

private theorem quintic_odd (a : ℕ → ℝ) (x : ℝ) :
    (oddFrequency (coefficientPart 5 1 a)).eval x =
      x * quad (a 1) (a 3) (a 5) (x ^ 2) := by
  rw [oddFrequency, eval_mul, eval_X, quintic_eval a 1 le_rfl]

private theorem quintic_deriv (a : ℕ → ℝ) (x : ℝ) :
    (oddFrequency (coefficientPart 5 1 a)).derivative.eval x =
      quad (a 1) (a 3) (a 5) (x ^ 2) + 2 * x ^ 2 * (2 * a 5 * x ^ 2 - a 3) := by
  rw [oddFrequency, derivative_mul, evenFrequency, derivative_comp]
  norm_num [coefficientPart, Finset.sum_range_succ, derivative_mul, derivative_X_pow,
    eval_comp, quad]
  ring

private theorem quintic_root {b : ℕ → ℝ} (hb₁ : 0 < b 1) (hb₅ : 0 < b 5)
    (hs : RealSimpleRoots (oddFrequency (coefficientPart 5 1 b))) :
    ∃ t, 0 < t ∧ quad (b 1) (b 3) (b 5) t = 0 := by
  have hd : (coefficientPart 5 1 b).natDegree = 2 :=
    (part_degree (n := 5) (d := 1) (a := b) (by decide) hb₅.ne').1
  have hd' : (evenFrequency (coefficientPart 5 1 b)).natDegree = 4 := by
    rw [freq_deg, hd]
  have hn := ne_zero_of_natDegree_gt (show
    0 < (evenFrequency (coefficientPart 5 1 b)).natDegree by omega)
  have sp := ((splits_mul X_ne_zero hn).mp hs.2.1).2
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (sp.roots_ne_zero (by omega))
  have he := IsRoot.def.mp ((mem_roots hn).mp hx)
  rw [quintic_eval b 1 le_rfl] at he
  refine ⟨x ^ 2, sq_pos_of_ne_zero ?_, he⟩
  intro e
  subst x
  simp [quad, hb₁.ne'] at he

private theorem quintic_crossing {a b : ℕ → ℝ}
    (hc : ∀ x : ℝ, (oddFrequency (coefficientPart 5 1 b)).eval x = 0 →
      0 < (oddFrequency (coefficientPart 5 1 b)).derivative.eval x *
        (evenFrequency (coefficientPart 5 0 a)).eval x)
    (t : ℝ) (ht : 0 < t) (he : quad (b 1) (b 3) (b 5) t = 0) :
    0 < (2 * b 5 * t - b 3) * quad (a 0) (a 2) (a 4) t := by
  have h := hc (Real.sqrt t) (by rw [quintic_odd, Real.sq_sqrt ht.le, he, mul_zero])
  rw [quintic_deriv, quintic_eval a 0 (by decide), Real.sq_sqrt ht.le, he, zero_add,
    mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private theorem quad_mono {a b c d e f t : ℝ} (ha : a ≤ d) (hb : e ≤ b)
    (hc : c ≤ f) (ht : 0 ≤ t) : quad a b c t ≤ quad d e f t :=
  add_le_add (sub_le_sub ha (mul_le_mul_of_nonneg_right hb ht))
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

private theorem quintic_missing {a b : ℕ → ℝ}
    (ha₀ : 0 < a 0) (ha₁ : 0 < a 1) (ha₄ : 0 < a 4) (ha₅ : 0 < a 5)
    (hb₁ : 0 < b 1) (hb₅ : 0 < b 5)
    (h₀ : a 0 ≤ b 0) (h₁ : a 1 ≤ b 1) (h₂ : b 2 ≤ a 2)
    (h₃ : b 3 ≤ a 3) (h₄ : a 4 ≤ b 4) (h₅ : a 5 ≤ b 5)
    (hk₃ : IsHurwitzPoly (parityPolynomial (coefficientPart 5 0 b) (coefficientPart 5 1 a)))
    (hk₄ : IsHurwitzPoly (parityPolynomial (coefficientPart 5 0 a) (coefficientPart 5 1 b))) :
    IsHurwitzPoly (intervalPolynomial 5 a) := by
  have data (u v : ℕ → ℝ) (hu : 0 < u 4) (hv : 0 < v 5) :
      (coefficientPart 5 0 u).natDegree = (coefficientPart 5 1 v).natDegree ∧
      0 < (coefficientPart 5 0 u).leadingCoeff * (coefficientPart 5 1 v).leadingCoeff := by
    obtain ⟨h, h'⟩ := part_degree (n := 5) (d := 0) (a := u) (by decide) hu.ne'
    obtain ⟨g, g'⟩ := part_degree (n := 5) (d := 1) (a := v) (by decide) hv.ne'
    exact ⟨by rw [h, g], by rw [h', g']; exact mul_pos hu hv⟩
  have hba := data b a (ha₄.trans_le h₄) ha₅
  have hab := data a b ha₄ hb₅
  have haa := data a a ha₄ ha₅
  obtain ⟨hs, hc⟩ := (hermiteBiehler_odd (.inl hba.1) hba.2).mp hk₃
  obtain ⟨hs', hc'⟩ := (hermiteBiehler_odd (.inl hab.1) hab.2).mp hk₄
  apply (hermiteBiehler_odd (.inl haa.1) haa.2).mpr
  refine ⟨hs, fun x hx => ?_⟩
  rw [quintic_odd, mul_eq_zero] at hx
  rw [quintic_deriv, quintic_eval a 0 (by decide)]
  rcases hx with hx | he
  · subst x
    simpa [quad] using mul_pos ha₁ ha₀
  have hn : x ≠ 0 := by
    intro e
    subst x
    simp [quad, ha₁.ne'] at he
  have ht := sq_pos_of_ne_zero hn
  rw [he, zero_add, mul_assoc]
  apply mul_pos (by positivity)
  have hp := quintic_crossing (a := b) (b := a) hc _ ht he
  rcases mul_pos_iff.mp hp with ⟨hd, _⟩ | ⟨hd, hneg⟩
  · have hge := quad_mono h₁ h₃ h₅ ht.le
    rw [he] at hge
    have hder := hd.trans_le (sub_le_sub
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0 : ℝ) ≤ 2))
        ht.le) h₃)
    exact mul_pos hd (quad_transfer hb₁ hb₅ ha₄ (quintic_root hb₁ hb₅ hs')
      (quintic_crossing (a := a) (b := b) hc') hge hder)
  · exact mul_pos_of_neg_of_neg hd ((quad_mono h₀ h₂ h₄ ht.le).trans_lt hneg)

private theorem positive_coefficients {n : ℕ} {a : ℕ → ℝ} (hn : 0 < a n)
    (hp : IsHurwitzPoly (intervalPolynomial n a)) (i : ℕ) (hi : i ≤ n) : 0 < a i := by
  have hd := interval_degree hn.ne'
  have h := coeff_sign hp (k := i) (by omega)
  rw [leadingCoeff, hd, intervalPolynomial_coeff, intervalPolynomial_coeff, ite_eq_left hi,
    ite_eq_left le_rfl] at h
  exact pos_of_mul_pos_left h hn.le

/-- Anderson–Jury–Mansour for quintics. K₁ is redundant. The other three
vertices already imply positivity of all lower endpoints. -/
theorem andersonJuryMansour_deg5 {l u : ℕ → ℝ} (h : ∀ i ≤ 5, l i ≤ u i)
    (h₅ : 0 < l 5) :
    IntervalHurwitz 5 l u ↔ IsHurwitzPoly (K₂ 5 l u) ∧ IsHurwitzPoly (K₃ 5 l u) ∧
      IsHurwitzPoly (K₄ 5 l u) := by
  refine ⟨fun hf => ((kharitonov h (.inl h₅)).mp hf).2, ?_⟩
  rintro ⟨h₂, h₃, h₄⟩
  have pos (e o : Bool) (hk : IsHurwitzPoly (kharitonovVertex 5 l u e o))
      (i : ℕ) (hi : i ≤ 5) :
      0 < (if Even i then alternatingBound l u e i else alternatingBound l u o i) := by
    rw [kharitonovVertex_eq] at hk
    apply positive_coefficients _ hk i hi
    simp only [show ¬ Even 5 by decide, ite_false]
    exact h₅.trans_le (bound_mem h o 5 le_rfl).1
  have hp₀ := pos false true h₄ 0 (by decide)
  have hp₁ := pos true false h₃ 1 (by decide)
  have hp₄ := pos false true h₄ 4 (by decide)
  norm_num [alternatingBound, Nat.even_iff] at hp₀ hp₁ hp₄
  refine (kharitonov h (.inl h₅)).mpr ⟨?_, h₂, h₃, h₄⟩
  apply quintic_missing (a := alternatingBound l u false) (b := alternatingBound l u true)
    _ _ _ _ _ _ _ _ _ _ _ _ h₃ h₄
  all_goals norm_num [alternatingBound, Nat.even_iff]
  all_goals first
    | exact hp₀
    | exact hp₁
    | exact hp₄
    | exact h₅
    | exact hp₁.trans_le (h 1 (by decide))
    | exact h₅.trans_le (h 5 le_rfl)
    | exact h _ (by decide)

private theorem constant_positive {n : ℕ} {l u : ℕ → ℝ} (h : ∀ i ≤ n, l i ≤ u i)
    (hn : 0 < l n) (hf : IntervalHurwitz n l u) : 0 < l 0 :=
  positive_coefficients hn (hf l fun i hi => ⟨le_rfl, h i hi⟩) 0 (Nat.zero_le _)

/-- The exact cubic test when zero is allowed as a lower endpoint. -/
theorem andersonJuryMansour_deg3_iff {l u : ℕ → ℝ} (h : ∀ i ≤ 3, l i ≤ u i)
    (h₃ : 0 < l 3) :
    IntervalHurwitz 3 l u ↔ 0 < l 0 ∧ IsHurwitzPoly (K₃ 3 l u) := by
  exact ⟨fun hf => ⟨constant_positive h h₃ hf, vertex_mem h hf true false⟩,
    fun ⟨h₀, hk⟩ => (andersonJuryMansour_deg3 h h₀ h₃).mpr hk⟩

/-- The exact quartic test when zero is allowed as a lower endpoint. -/
theorem andersonJuryMansour_deg4_iff {l u : ℕ → ℝ} (h : ∀ i ≤ 4, l i ≤ u i)
    (h₄ : 0 < l 4) :
    IntervalHurwitz 4 l u ↔ 0 < l 0 ∧ IsHurwitzPoly (K₂ 4 l u) ∧ IsHurwitzPoly (K₃ 4 l u) := by
  exact ⟨fun hf => ⟨constant_positive h h₄ hf, vertex_mem h hf true true, vertex_mem h hf true false⟩,
    fun ⟨h₀, hk⟩ => (andersonJuryMansour_deg4 h h₀ h₄).mpr hk⟩

end

end ControlPaperLib.RobustAndAdaptive
