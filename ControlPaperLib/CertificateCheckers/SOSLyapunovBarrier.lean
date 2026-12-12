import ControlPaperLib.CertificateCheckers.SOSCertificates
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.Safety.ControlBarrierFunctions

/-!
# Polynomial Lyapunov and barrier certificates

The real theorems concern forward solutions on the whole nonnegative time axis.
The barrier uses the continuous-flow conditions of Prajna and Jadbabaie (HSCC 2004).
The executable checks use sparse rational coefficients, including for the formal
Lie derivative. Their specifications are equalities in the multivariate polynomial ring.
-/

set_option autoImplicit false

namespace ControlPaperLib.CertificateCheckers

open MvPolynomial ControlPaperLib.Foundations ControlPaperLib.Stability Filter Set
open scoped Topology

variable {n k l m : ℕ}

section RealPolynomials

/-- Real-coefficient counterpart of the rational formal Lie derivative. -/
noncomputable def realPolyLieDerivative (p : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, pderiv i p * f i

/-- The Fréchet derivative also gives the chain rule at the initial endpoint of a solution. -/
theorem realPolyLieDerivative_hasFDerivAt (p : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    ∃ D : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => eval y p) D z ∧
      D (fun i => eval z (f i)) = eval z (realPolyLieDerivative p f) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, by simpa only [eval_C] using hasFDerivAt_const (𝕜 := ℝ) a z,
      by simp [realPolyLieDerivative]⟩
  | add p q hp hq =>
    obtain ⟨P, hP, eP⟩ := hp
    obtain ⟨Q, hQ, eQ⟩ := hq
    refine ⟨P + Q, by simpa only [map_add] using hP.fun_add hQ, ?_⟩
    rw [add_apply, eP, eQ]
    simp only [realPolyLieDerivative, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    obtain ⟨P, hP, eP⟩ := hp
    have h := hP.fun_mul (hasFDerivAt_apply j z)
    simp only [map_mul, eval_X]
    refine ⟨_, h, ?_⟩
    rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.proj_apply, eP]
    simp only [realPolyLieDerivative, pderiv_mul, pderiv_X, Pi.single_apply, add_mul,
      Finset.sum_add_distrib, map_add, map_mul, eval_X, map_sum, smul_eq_mul]
    simp [ite_mul, Finset.mul_sum, mul_left_comm, mul_comm, add_comm]

private theorem eval_sos_nonneg {p : MvPolynomial (Fin n) ℝ} (h : IsSumSq p)
    (z : Fin n → ℝ) : 0 ≤ eval z p := by
  induction h with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

/-- A class K bound on the variation from the constant term, valid at every radius. -/
private theorem polynomial_classK_bound (p : MvPolynomial (Fin n) ℝ) :
    ∃ α, IsClassK α ∧ ∀ z, |eval z p - eval 0 p| ≤ α ‖z‖ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun r => r, ⟨rfl, continuousOn_id, fun _ _ _ _ h => h⟩, ?_⟩
    intro z
    simp only [eval_C, sub_self, abs_zero, norm_nonneg]
  | add p q hp hq =>
    obtain ⟨α, ha, hpa⟩ := hp
    obtain ⟨β, hb, hqb⟩ := hq
    refine ⟨fun r => α r + β r, ⟨by simp [ha.zero_eq, hb.zero_eq],
      ha.continuousOn.add hb.continuousOn, fun _ hr _ hs h =>
        add_lt_add (ha.strictMonoOn hr hs h) (hb.strictMonoOn hr hs h)⟩, fun z => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hpa z) (hqb z))
  | mul_X p j hp =>
    obtain ⟨α, ha, hpa⟩ := hp
    refine ⟨fun r => (α r + |eval 0 p|) * r,
      ⟨mul_zero _, (ha.continuousOn.add continuousOn_const).mul continuousOn_id, ?_⟩,
      fun z => ?_⟩
    · intro r hr s hs h
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (add_lt_add_left (ha.strictMonoOn hr hs h) _) h.le
        (add_nonneg (ha.nonneg hr) (abs_nonneg _)) (lt_of_le_of_lt hr h)
    · simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, sub_zero, abs_mul]
      apply mul_le_mul _ (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j)
        (abs_nonneg _) (add_nonneg (ha.nonneg (norm_nonneg z)) (abs_nonneg _))
      simpa only [sub_add_cancel] using (abs_add_le (eval z p - eval 0 p) (eval 0 p)).trans
        (add_le_add_left (hpa z) _)

private theorem norm_sq_le_sum_sq (z : Fin n → ℝ) : ‖z‖ ^ 2 ≤ ∑ i, z i ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg z) (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The origin is a Lyapunov stable equilibrium. Every solution defined on the whole
nonnegative time axis converges to the origin, for arbitrary initial data. -/
def GloballyAsymptoticallyStableOrigin (vf : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  vf 0 = 0 ∧ IsLyapunovStable vf ∧
    ∀ a x, IsForwardSolutionIci vf a x → Tendsto x atTop (𝓝 0)

/-- Global SOS Lyapunov theorem with one positive quadratic margin for both inequalities. -/
theorem sos_lyapunov_global_asymptotic_stability (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf : ∀ i, eval 0 (f i) = 0) (hV : eval 0 V = 0)
    (hpos : IsSumSq (V - C ε * ∑ i : Fin n, X i ^ 2))
    (hdec : IsSumSq (-realPolyLieDerivative V f - C ε * ∑ i : Fin n, X i ^ 2)) :
    GloballyAsymptoticallyStableOrigin (fun z i => eval z (f i)) := by
  choose D hd hLie using realPolyLieDerivative_hasFDerivAt V f
  have hlow (z : Fin n → ℝ) : ε * ‖z‖ ^ 2 ≤ eval z V := by
    have h := eval_sos_nonneg hpos z
    simp only [map_sub, map_mul, eval_C, map_sum, map_pow, eval_X] at h
    exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hε.le).trans (sub_nonneg.mp h)
  have hflow (z : Fin n → ℝ) : D z (fun i => eval z (f i)) ≤ -(ε * ‖z‖ ^ 2) := by
    rw [hLie, le_neg]
    have h := eval_sos_nonneg hdec z
    simp only [map_sub, map_neg, map_mul, eval_C, map_sum, map_pow, eval_X] at h
    exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) hε.le).trans (sub_nonneg.mp h)
  have hK : IsClassK (fun r => ε * r ^ 2) :=
    ⟨by simp, (continuous_const.mul (continuous_id.pow 2)).continuousOn,
      fun _ hr _ hs h => mul_lt_mul_of_pos_left ((sq_lt_sq₀ hr hs).mpr h) hε⟩
  have hw (z : Fin n → ℝ) (hz : z ≠ 0) : 0 < ε * ‖z‖ ^ 2 :=
    hK.pos (norm_pos_iff.mpr hz)
  refine ⟨funext hf, ?_, fun a x hx => ?_⟩
  · obtain ⟨α, hα, hu⟩ := polynomial_classK_bound V
    refine lyapunov_stability_of_nonincreasing_energy hK hα (fun z => ⟨hlow z, ?_⟩) hd
      (fun z => (hflow z).trans (neg_nonpos.mpr (hK.nonneg (norm_nonneg z))))
    exact (le_abs_self _).trans (by simpa only [hV, sub_zero] using hu z)
  · have hc : Continuous (fun z => eval z V) :=
      continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
    have hcompact : IsCompact {z | eval z V ≤ eval a V} := by
      refine (isCompact_closedBall 0 (Real.sqrt (eval a V / ε))).of_isClosed_subset
        (isClosed_le hc continuous_const) ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hε).mpr ((hlow z).trans hz))
    exact (lyapunov_asymptotic_convergence_of_strict_descent
      (w := fun z => ε * ‖z‖ ^ 2) hd hV (fun z hz => (hw z hz).trans_le (hlow z))
      (continuous_const.mul (continuous_norm.pow 2)) (by simp) hw hcompact hflow hx).2

end RealPolynomials

section Barrier

/-- The basic closed set described by a finite family of polynomial inequalities. -/
def polyRegion (g : Fin k → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ i, 0 ≤ eval z (g i)}

/-- An SOS remainder and one SOS multiplier for every defining inequality. -/
def SOSOnRegion (g : Fin k → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ s₀, ∃ σ : Fin k → MvPolynomial (Fin n) ℝ,
    p = s₀ + ∑ i, σ i * g i ∧ IsSumSq s₀ ∧ ∀ i, IsSumSq (σ i)

theorem SOSOnRegion.nonneg {g : Fin k → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} (h : SOSOnRegion g p) {z : Fin n → ℝ}
    (hz : z ∈ polyRegion g) : 0 ≤ eval z p := by
  obtain ⟨s₀, σ, rfl, hs, hσ⟩ := h
  simp only [map_add, map_sum, map_mul]
  exact add_nonneg (eval_sos_nonneg hs z) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (eval_sos_nonneg (hσ i) z) (hz i))

/-- The continuous-flow barrier argument works for arbitrary sets. The sign of the
Lie derivative is required only on the region in which the trajectory stays. -/
theorem polynomial_barrier_safety (B : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) {X₀ Xu D : Set (Fin n → ℝ)}
    (h₀ : ∀ z ∈ X₀, eval z B ≤ 0) (hu : ∀ z ∈ Xu, 0 < eval z B)
    (hD : ∀ z ∈ D, eval z (realPolyLieDerivative B f) ≤ 0)
    {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsForwardSolutionIci (fun z i => eval z (f i)) a x)
    (hinit : x 0 ∈ X₀) (hstay : ∀ t ≥ 0, x t ∈ D) :
    ∀ t ≥ 0, x t ∉ Xu := by
  choose d hd he using realPolyLieDerivative_hasFDerivAt B f
  have hsafe := ControlPaperLib.Safety.cbf_forward_invariance
    (h := fun z => -eval z B) (Dh := fun z => -d z) (γ := 0)
    (vf := fun z (_ : ℝ) i => eval z (f i)) (u := fun _ => 0) (x := x) (x₀ := a)
    (fun z => (hd z).fun_neg) hx (neg_nonneg.mpr (h₀ _ hinit))
    (fun t ht => by
      simp only [ControlPaperLib.Safety.cbfResidual, neg_apply, he, zero_mul, add_zero]
      exact neg_nonneg.mpr (hD _ (hstay t ht)))
  intro t ht hmem
  exact (hu _ hmem).not_ge (neg_nonneg.mp (hsafe t ht))

/-- Prajna–Jadbabaie separation and descent from three SOS multiplier identities. -/
theorem sos_barrier_safety (B : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ)
    {g₀ : Fin k → MvPolynomial (Fin n) ℝ} {gu : Fin l → MvPolynomial (Fin n) ℝ}
    {gD : Fin m → MvPolynomial (Fin n) ℝ}
    (h₀ : SOSOnRegion g₀ (-B)) (hu : SOSOnRegion gu (B - C δ))
    (hD : SOSOnRegion gD (-realPolyLieDerivative B f))
    {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsForwardSolutionIci (fun z i => eval z (f i)) a x)
    (hinit : x 0 ∈ polyRegion g₀) (hstay : ∀ t ≥ 0, x t ∈ polyRegion gD) :
    ∀ t ≥ 0, x t ∉ polyRegion gu := by
  refine polynomial_barrier_safety B f ?_ ?_ ?_ hx hinit hstay
  · intro z hz
    simpa only [map_neg, neg_nonneg] using h₀.nonneg hz
  · intro z hz
    exact hδ.trans_le (by simpa only [map_sub, eval_C, sub_nonneg] using hu.nonneg hz)
  · intro z hz
    simpa only [map_neg, neg_nonneg] using hD.nonneg hz

end Barrier

/-- Sparse rational polynomial data. Each term is an exponent vector and a coefficient.
Repeated exponents, zero terms, and arbitrary order are permitted. -/
abbrev RatPolyTerms (n : ℕ) := List ((Fin n → ℕ) × ℚ)

namespace RatPolyTerms

private noncomputable def exponent (e : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

/-- Interpret a term list in the exact rational polynomial ring. -/
noncomputable def toPoly (p : RatPolyTerms n) : MvPolynomial (Fin n) ℚ :=
  (p.map fun t => monomial (exponent t.1) t.2).sum

/-- Extend the rational coefficients to the reals for the trajectory statements. -/
noncomputable def toReal (p : RatPolyTerms n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.map (Rat.castHom ℝ) (toPoly p)

private def coeffAt (p : RatPolyTerms n) (e : Fin n → ℕ) : ℚ :=
  (p.map fun t => if t.1 = e then t.2 else 0).sum

private theorem coeffAt_eq (p : RatPolyTerms n) (e : Fin n → ℕ) :
    coeffAt p e = (toPoly p).coeff (exponent e) := by
  rw [← coeffAddMonoidHom_apply]
  simp only [toPoly, coeffAt, map_list_sum, List.map_map, Function.comp_def,
    coeffAddMonoidHom_apply, coeff_monomial, exponent, Equiv.apply_eq_iff_eq]

private theorem coeffAt_zero_of_absent {p : RatPolyTerms n} {e : Fin n → ℕ}
    (h : ∀ t ∈ p, t.1 ≠ e) : coeffAt p e = 0 := by
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  exact ite_eq_right (h t ht)

/-- Compare all coefficients on the union of the two lists of exponents. -/
def sameCoeffs (p q : RatPolyTerms n) : Bool :=
  (p ++ q).all fun t => decide (coeffAt p t.1 = coeffAt q t.1)

theorem sameCoeffs_iff (p q : RatPolyTerms n) :
    sameCoeffs p q = true ↔ toPoly p = toPoly q := by
  simp only [sameCoeffs, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro a
    obtain ⟨e, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective a
    change (toPoly p).coeff (exponent e) = (toPoly q).coeff (exponent e)
    rw [← coeffAt_eq, ← coeffAt_eq]
    by_cases he : ∃ t ∈ p ++ q, t.1 = e
    · obtain ⟨t, ht, rfl⟩ := he
      exact h t ht
    · push Not at he
      rw [coeffAt_zero_of_absent (fun t ht => he t (List.mem_append_left _ ht)),
        coeffAt_zero_of_absent (fun t ht => he t (List.mem_append_right _ ht))]
  · intro h t _
    rw [coeffAt_eq, coeffAt_eq, h]

private theorem eval_origin {p : RatPolyTerms n} (h : coeffAt p 0 = 0) :
    eval 0 (toReal p) = 0 := by
  have hz : exponent (0 : Fin n → ℕ) = 0 := by ext; rfl
  rw [coeffAt_eq, hz] at h
  rw [eval_zero, constantCoeff_eq, toReal, coeff_map, h, map_zero]

private def negate (p : RatPolyTerms n) : RatPolyTerms n :=
  p.map fun t => (t.1, -t.2)

private def product (p q : RatPolyTerms n) : RatPolyTerms n :=
  p.flatMap fun s => q.map fun t => (s.1 + t.1, s.2 * t.2)

private def sumTerms (p : Fin k → RatPolyTerms n) : RatPolyTerms n :=
  (List.ofFn p).flatten

private def partialTerms (p : RatPolyTerms n) (i : Fin n) : RatPolyTerms n :=
  p.map fun t => (t.1 - Pi.single i 1, t.2 * t.1 i)

/-- Compute the formal Lie derivative by differentiating the sparse terms. -/
def lie (p : RatPolyTerms n) (f : Fin n → RatPolyTerms n) : RatPolyTerms n :=
  sumTerms fun i => product (partialTerms p i) (f i)

private def margin (n : ℕ) (ε : ℚ) : RatPolyTerms n :=
  List.ofFn fun i : Fin n => (Pi.single i 2, ε)

private theorem toPoly_append (p q : RatPolyTerms n) :
    toPoly (p ++ q) = toPoly p + toPoly q := by
  simp only [toPoly, List.map_append, List.sum_append]

private theorem toPoly_negate (p : RatPolyTerms n) : toPoly (negate p) = -toPoly p := by
  simp only [toPoly, negate, List.map_map, Function.comp_def, map_neg, List.sum_neg]

private theorem exponent_add (e d : Fin n → ℕ) :
    exponent (e + d) = exponent e + exponent d := by ext; rfl

private theorem toPoly_product (p q : RatPolyTerms n) :
    toPoly (product p q) = toPoly p * toPoly q := by
  simp only [toPoly, product, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def, exponent_add, ← monomial_mul_monomial,
    List.sum_map_mul_left, List.sum_map_mul_right]

private theorem toPoly_sum (p : Fin k → RatPolyTerms n) :
    toPoly (sumTerms p) = ∑ i, toPoly (p i) := by
  simp only [toPoly, sumTerms, List.map_flatten, List.sum_flatten, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

private theorem exponent_sub (e : Fin n → ℕ) (i : Fin n) :
    exponent (e - Pi.single i 1) = exponent e - Finsupp.single i 1 := by
  ext j
  simp only [exponent, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.tsub_apply,
    Pi.sub_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]

private theorem toPoly_partial (p : RatPolyTerms n) (i : Fin n) :
    toPoly (partialTerms p i) = pderiv i (toPoly p) := by
  simp only [toPoly, partialTerms, List.map_map, Function.comp_def, map_list_sum,
    pderiv_monomial, exponent_sub]
  rfl

theorem toPoly_lie (p : RatPolyTerms n) (f : Fin n → RatPolyTerms n) :
    toPoly (lie p f) = polyLieDerivative (toPoly p) (fun i => toPoly (f i)) := by
  simp only [lie, toPoly_sum, toPoly_product, toPoly_partial, polyLieDerivative]

/-- The executable Lie derivative evaluates to the time derivative at positive times. -/
theorem lie_hasDerivAt (p : RatPolyTerms n) (f : Fin n → RatPolyTerms n)
    {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsForwardSolutionIci (fun z i => eval z (toReal (f i))) a x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => eval (x s) (toReal p)) (eval (x t) (toReal (lie p f))) t := by
  simp only [toReal, toPoly_lie]
  apply polyLieDerivative_hasDerivAt
  intro i
  exact (hasFDerivAt_apply (𝕜 := ℝ) i (x t)).comp_hasDerivAt t
    ((isGlobalForwardSolution_iff_ici.mpr hx).2 t ht)

private theorem toPoly_margin (ε : ℚ) :
    toPoly (margin n ε) = C ε * ∑ i : Fin n, X i ^ 2 := by
  simp only [toPoly, margin, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    exponent, Finsupp.equivFunOnFinite_symm_single, Finset.mul_sum, X_pow_eq_monomial,
    C_mul_monomial, mul_one]

end RatPolyTerms

open RatPolyTerms

/-- A monomial basis and an exact rational PSD factorization of its Gram matrix.
The empty basis represents the zero polynomial. -/
structure RatSOSGram (n : ℕ) where
  size : ℕ
  basis : Fin size → Fin n → ℕ
  gram : RatLDLTPSD size

namespace RatSOSGram

variable (c : RatSOSGram n)

private def terms : RatPolyTerms n :=
  sumTerms fun i => List.ofFn fun j => (c.basis i + c.basis j, c.gram.A i j)

private theorem toPoly_terms :
    toPoly c.terms = gramPoly (fun i => monomial (exponent (c.basis i)) 1) c.gram.A := by
  rw [terms, toPoly_sum]
  simp only [toPoly, List.map_ofFn, List.sum_ofFn, Function.comp_def, exponent_add,
    gramPoly, C_mul_monomial, monomial_mul_monomial, mul_one]

/-- Verify the PSD factorization and the coefficient equations for the given polynomial. -/
def verify (p : RatPolyTerms n) : Bool :=
  c.gram.verify && sameCoeffs p c.terms

theorem sound {p : RatPolyTerms n} (h : c.verify p = true) : HasRatGramSOS (toPoly p) := by
  rw [verify, Bool.and_eq_true, sameCoeffs_iff, toPoly_terms] at h
  exact ⟨_, _, c.gram, h.2, h.1⟩

end RatSOSGram

private theorem toReal_sos {p : RatPolyTerms n} (h : HasRatGramSOS (toPoly p)) :
    IsSumSq (toReal p) := by
  obtain ⟨_, b, c, hp, hc⟩ := h
  exact ratGramSOS_isSumSq b c hp hc

private theorem map_lie (p : MvPolynomial (Fin n) ℚ) (f : Fin n → MvPolynomial (Fin n) ℚ) :
    MvPolynomial.map (Rat.castHom ℝ) (polyLieDerivative p f) =
      realPolyLieDerivative (MvPolynomial.map (Rat.castHom ℝ) p)
        (fun i => MvPolynomial.map (Rat.castHom ℝ) (f i)) := by
  simp only [polyLieDerivative, realPolyLieDerivative, map_sum, map_mul, pderiv_map]

/-- Rational data for global Lyapunov stability and attraction. Both Gram witnesses
may use different monomial families. The vector field and the energy are checked at zero. -/
structure RatSOSLyapunovCert (n : ℕ) where
  f : Fin n → RatPolyTerms n
  V : RatPolyTerms n
  ε : ℚ
  positive : RatSOSGram n
  decay : RatSOSGram n

namespace RatSOSLyapunovCert

variable (c : RatSOSLyapunovCert n)

def verify : Bool :=
  decide (0 < c.ε) && decide (coeffAt c.V 0 = 0) &&
    (List.finRange n).all (fun i => decide (coeffAt (c.f i) 0 = 0)) &&
    c.positive.verify (c.V ++ margin n (-c.ε)) &&
    c.decay.verify (negate (lie c.V c.f) ++ margin n (-c.ε))

/-- Acceptance proves the equilibrium, stability, and convergence statements for the
polynomial vector field obtained by extending the checked coefficients to the reals. -/
theorem sound (h : c.verify = true) :
    GloballyAsymptoticallyStableOrigin (fun z i => eval z (toReal (c.f i))) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  obtain ⟨⟨⟨⟨hε, hv⟩, hf⟩, hp⟩, hd⟩ := h
  refine sos_lyapunov_global_asymptotic_stability (toReal c.V) (fun i => toReal (c.f i))
    c.ε (Rat.cast_pos.mpr hε) (fun i => eval_origin (hf i)) (eval_origin hv) ?_ ?_
  · simpa only [toReal, toPoly_append, toPoly_margin, map_add, map_neg, map_mul,
      map_C, Rat.coe_castHom, map_sum, map_pow, map_X, neg_mul, sub_eq_add_neg] using
      toReal_sos (c.positive.sound hp)
  · simpa only [toReal, toPoly_append, toPoly_negate, toPoly_lie, toPoly_margin,
      map_add, map_neg, map_mul, map_C, Rat.coe_castHom, map_sum, map_pow, map_X, neg_mul,
      map_lie, sub_eq_add_neg] using toReal_sos (c.decay.sound hd)

end RatSOSLyapunovCert

/-- A Gram remainder and explicit rational multipliers, each with its own Gram witness. -/
structure RatRegionSOSCert (n k : ℕ) where
  remainder : RatSOSGram n
  multiplier : Fin k → RatPolyTerms n
  witness : Fin k → RatSOSGram n

namespace RatRegionSOSCert

variable (c : RatRegionSOSCert n k)

def verify (p : RatPolyTerms n) (g : Fin k → RatPolyTerms n) : Bool :=
  c.remainder.gram.verify &&
    (List.finRange k).all (fun i => (c.witness i).verify (c.multiplier i)) &&
    sameCoeffs p (c.remainder.terms ++ sumTerms fun i => product (c.multiplier i) (g i))

theorem sound {p : RatPolyTerms n} {g : Fin k → RatPolyTerms n} (h : c.verify p g = true)
    {z : Fin n → ℝ} (hz : z ∈ polyRegion (fun i => toReal (g i))) : 0 ≤ eval z (toReal p) := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    sameCoeffs_iff, toPoly_append, toPoly_sum, toPoly_product] at h
  obtain ⟨⟨hr, hm⟩, he⟩ := h
  exact sos_nonneg_on_semialgebraic_set (toPoly c.remainder.terms)
    (fun i => toPoly (c.multiplier i)) (fun i => toPoly (g i)) he
    ⟨_, _, c.remainder.gram, c.remainder.toPoly_terms, hr⟩
    (fun i => (c.witness i).sound (hm i)) z hz

end RatRegionSOSCert

/-- The three constraint families and their SOS identities have independent sizes. -/
structure RatSOSBarrierCert (n k l m : ℕ) where
  f : Fin n → RatPolyTerms n
  B : RatPolyTerms n
  δ : ℚ
  g₀ : Fin k → RatPolyTerms n
  gu : Fin l → RatPolyTerms n
  gD : Fin m → RatPolyTerms n
  initial : RatRegionSOSCert n k
  separation : RatRegionSOSCert n l
  descent : RatRegionSOSCert n m

namespace RatSOSBarrierCert

variable (c : RatSOSBarrierCert n k l m)

def verify : Bool :=
  decide (0 < c.δ) &&
    c.initial.verify (negate c.B) c.g₀ &&
    c.separation.verify (c.B ++ [(0, -c.δ)]) c.gu &&
    c.descent.verify (negate (lie c.B c.f)) c.gD

/-- A verified rational barrier excludes the target for every forward trajectory
that stays in the certified domain. -/
theorem sound (h : c.verify = true) {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsForwardSolutionIci (fun z i => eval z (toReal (c.f i))) a x)
    (hinit : x 0 ∈ polyRegion (fun i => toReal (c.g₀ i)))
    (hstay : ∀ t ≥ 0, x t ∈ polyRegion (fun i => toReal (c.gD i))) :
    ∀ t ≥ 0, x t ∉ polyRegion (fun i => toReal (c.gu i)) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hδ, h₀⟩, hu⟩, hD⟩ := h
  refine polynomial_barrier_safety (toReal c.B) (fun i => toReal (c.f i))
    ?_ ?_ ?_ hx hinit hstay
  · intro z hz
    simpa only [toReal, toPoly_negate, map_neg, neg_nonneg] using c.initial.sound h₀ hz
  · intro z hz
    have he : toPoly ([(0, -c.δ)] : RatPolyTerms n) = -C c.δ := by
      have hz' : exponent (0 : Fin n → ℕ) = 0 := by ext; rfl
      simp only [toPoly, List.map_singleton, List.sum_singleton, hz', monomial_zero', map_neg]
    apply (Rat.cast_pos.mpr hδ : 0 < (c.δ : ℝ)).trans_le
    simpa only [toReal, toPoly_append, he, ← sub_eq_add_neg, map_sub, map_C,
      Rat.coe_castHom, eval_C, sub_nonneg] using c.separation.sound hu hz
  · intro z hz
    simpa only [toReal, toPoly_negate, toPoly_lie, map_neg, map_lie, neg_nonneg] using
      c.descent.sound hD hz

end RatSOSBarrierCert

section NonlinearExample

-- Let the kernel unfold rational arithmetic in the two concrete checks.
attribute [local semireducible] Rat.add Rat.mul Rat.inv

private def planarGram (q : ℚ) : RatSOSGram 2 where
  size := 2
  basis := ![![1, 0], ![0, 1]]
  gram := ⟨⟨q • 1, 1, fun _ => q⟩⟩

/-- The nonlinear terms cancel in the derivative of V = x² + y². -/
def planarLyapunovCert : RatSOSLyapunovCert 2 where
  f := ![[(![1, 0], -1), (![0, 2], -1)], [(![0, 1], -1), (![1, 1], 1)]]
  V := [(![2, 0], 1), (![0, 2], 1)]
  ε := 1/2
  positive := planarGram (1/2)
  decay := planarGram (3/2)

theorem planarLyapunovCert_verified : planarLyapunovCert.verify = true := by decide

private theorem planar_field : (fun z i => eval z (toReal (planarLyapunovCert.f i))) =
    (fun z : Fin 2 → ℝ => ![-z 0 - z 1 ^ 2, -z 1 + z 0 * z 1]) := by
  funext z
  apply funext
  rw [Fin.forall_fin_two]
  simp [planarLyapunovCert, toReal, toPoly, eval_monomial, Finsupp.prod_pow,
    Fin.prod_univ_two, exponent, sub_eq_add_neg]

/-- A quadratic SOS certificate proves global asymptotic stability despite the
quadratic coupling in the two state equations. -/
theorem planar_nonlinear_global_asymptotic_stability :
    GloballyAsymptoticallyStableOrigin
      (fun z : Fin 2 → ℝ => ![-z 0 - z 1 ^ 2, -z 1 + z 0 * z 1]) := by
  rw [← planar_field]
  exact planarLyapunovCert.sound planarLyapunovCert_verified

private def unitMultiplier : RatRegionSOSCert 2 1 where
  remainder := ⟨0, Fin.elim0, ⟨⟨0, 0, 0⟩⟩⟩
  multiplier := fun _ => [(0, 1)]
  witness := fun _ => ⟨1, fun _ => 0, ⟨⟨1, 1, fun _ => 1⟩⟩⟩

/-- For B = V - 1 the two separating identities use multiplier one. The descent
identity is global, with Gram matrix 2I and no domain inequalities. -/
def planarBarrierCert : RatSOSBarrierCert 2 1 1 0 where
  f := planarLyapunovCert.f
  B := planarLyapunovCert.V ++ [(0, -1)]
  δ := 1
  g₀ := fun _ => [(0, 1), (![2, 0], -1), (![0, 2], -1)]
  gu := fun _ => planarLyapunovCert.V ++ [(0, -2)]
  gD := Fin.elim0
  initial := unitMultiplier
  separation := unitMultiplier
  descent := ⟨planarGram 2, Fin.elim0, Fin.elim0⟩

theorem planarBarrierCert_verified : planarBarrierCert.verify = true := by decide

/-- Every trajectory starting in the unit disk avoids the closed exterior of the
disk of squared radius two. -/
theorem planar_nonlinear_barrier_safety {a : Fin 2 → ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsForwardSolutionIci
      (fun z : Fin 2 → ℝ => ![-z 0 - z 1 ^ 2, -z 1 + z 0 * z 1]) a x)
    (ha : a 0 ^ 2 + a 1 ^ 2 ≤ 1) : ∀ t ≥ 0, x t 0 ^ 2 + x t 1 ^ 2 < 2 := by
  rw [← planar_field] at hx
  have hinit : x 0 ∈ polyRegion (fun i => toReal (planarBarrierCert.g₀ i)) := by
    intro i
    simp [planarBarrierCert, toReal, toPoly, eval_monomial, Finsupp.prod_pow,
      Fin.prod_univ_two, exponent, hx.1]
    linarith only [ha]
  have h := planarBarrierCert.sound planarBarrierCert_verified hx hinit
    (fun _ _ i => Fin.elim0 i)
  intro t ht
  by_contra! hle
  apply h t ht
  intro i
  simp [planarBarrierCert, planarLyapunovCert, toReal, toPoly, eval_monomial, Finsupp.prod_pow,
    Fin.prod_univ_two, exponent]
  linarith only [hle]

end NonlinearExample

end ControlPaperLib.CertificateCheckers
