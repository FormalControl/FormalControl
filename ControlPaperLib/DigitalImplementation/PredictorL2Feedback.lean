import ControlPaperLib.DigitalImplementation.PredictorFeedback
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Predictor feedback with square-integrable input history

The plant is specified by its integral equation. The control is prescribed on
the half-open history interval and takes its feedback value at zero.
The decay rate is chosen for the reduced generator before fixing a realization
by plant, gain and delay.
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open ControlPaperLib.Foundations Matrix Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology NNReal ENNReal

noncomputable section

variable {n m : ℕ}

section Hurwitz

variable (M : Matrix (Fin n) (Fin n) ℝ)

private theorem complex_power_norm (k : ℕ) :
    ‖(M.map (algebraMap ℝ ℂ)) ^ k‖ = ‖M ^ k‖ := by
  rw [← Matrix.map_pow]
  simp only [linfty_opNorm_def, Matrix.map_apply, Complex.coe_algebraMap, Complex.nnNorm_real]

-- A sufficiently large real shift puts the spectrum in a disk strictly
-- smaller than the shift itself, even for a defective matrix.
private theorem spectral_shift (hM : IsHurwitzPoly M.charpoly) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ spectrum ℂ ((M + c • (1 : Matrix (Fin n) (Fin n) ℝ)).map
      (algebraMap ℝ ℂ)), ‖w‖ < c := by
  let R := algebraMap ℝ ℂ
  let S := spectrum ℂ (M.map R)
  have hneg (z : ℂ) (hz : z ∈ S) : z.re < 0 := by
    apply hM.2
    rw [← Matrix.charpoly_map]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  have hc : ContinuousOn (fun z : ℂ => ‖z‖ ^ 2 / (-2 * z.re)) S :=
    (continuous_norm.pow 2).continuousOn.div
      (continuous_const.mul Complex.continuous_re).continuousOn
      (fun z hz => mul_ne_zero (by norm_num) (hneg z hz).ne)
  obtain ⟨b, hb⟩ := (spectrum.isCompact _).exists_bound_of_continuousOn hc
  let c := |b| + 1
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c, cp, fun w hw => ?_⟩
  have hmap : (M + c • (1 : Matrix (Fin n) (Fin n) ℝ)).map R =
      M.map R + algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c : ℂ) := by
    rw [Matrix.map_add R (map_add R), Algebra.algebraMap_eq_smul_one]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [R, hij]
  have hz : w - ↑c ∈ S := by
    rw [hmap, spectrum.mem_iff] at hw
    change _ ∈ spectrum ℂ (M.map R)
    rw [spectrum.mem_iff, map_sub, sub_sub, add_comm (algebraMap ℂ _ _)]
    exact hw
  have hd : 0 < -2 * (w - ↑c).re := mul_pos_of_neg_of_neg (by norm_num) (hneg _ hz)
  have hlt := (div_lt_iff₀ hd).mp (((le_abs_self _).trans (hb _ hz)).trans_lt
    (show b < c by unfold c; linarith [le_abs_self b]))
  apply lt_of_pow_lt_pow_left₀ 2 cp.le
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im] at hlt ⊢
  nlinarith only [hlt]

private theorem power_envelope {c : ℝ} (hc : 0 < c)
    (hs : ∀ w ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖w‖ < c) :
    ∃ q C : ℝ, 0 < q ∧ q < c ∧ 0 < C ∧ ∀ k : ℕ, ‖M ^ k‖ ≤ C * q ^ k := by
  by_cases hn : n = 0
  · subst n
    refine ⟨c / 2, 1, by positivity, by linarith, one_pos, fun k => ?_⟩
    rw [Subsingleton.elim (M ^ k) 0, norm_zero]
    positivity
  have : NeZero n := ⟨hn⟩
  let X := M.map (algebraMap ℝ ℂ)
  obtain ⟨w, hw, hr⟩ := spectrum.exists_nnNorm_eq_spectralRadius X
  obtain ⟨q, hq, hqc⟩ := exists_between (hs w hw)
  have qp := (norm_nonneg _).trans_lt hq
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius X
  rw [← hr] at ht
  have hlim : Tendsto (fun k : ℕ => ‖M ^ k‖ ^ (1 / (k : ℝ))) atTop (𝓝 ‖w‖) := by
    have h := (ENNReal.tendsto_toReal (ENNReal.coe_ne_top (r := ‖w‖₊))).comp ht
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.coe_toReal, coe_nnNorm, X, complex_power_norm] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hq)).and
    (eventually_gt_atTop 0))
  obtain ⟨i, _, hi⟩ := (Finset.range (N+1)).exists_max_image (fun k => ‖M ^ k‖ / q ^ k)
    (by simp)
  let C := max 1 (‖M ^ i‖ / q ^ i)
  refine ⟨q, C, qp, hqc, lt_of_lt_of_le one_pos (le_max_left _ _), fun k => ?_⟩
  rcases lt_or_ge k N with hk | hk
  · exact (div_le_iff₀ (pow_pos qp k)).mp
      ((hi k (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) (hN k hk).1.le k
  rw [← Real.rpow_mul_natCast (norm_nonneg _), one_div, inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr (hN k hk).2.ne'), Real.rpow_one] at h
  exact h.trans (le_mul_of_one_le_left (pow_nonneg qp.le _) (le_max_left _ _))

private theorem exp_envelope {q C : ℝ} (hpow : ∀ k : ℕ, ‖M ^ k‖ ≤ C * q ^ k)
    {t : ℝ} (ht : 0 ≤ t) : ‖zohMatrixA M t‖ ≤ C * Real.exp (q * t) := by
  rw [Real.exp_eq_exp_ℝ]
  apply (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)).norm_le_of_bounded
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (q*t)).mul_left C)
  intro k
  rw [smul_pow, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (pow_nonneg ht k), smul_eq_mul, mul_pow]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (t ^ k * (C * q ^ k)) := by
      gcongr
      exact hpow k
    _ = _ := by ring

/-- A real matrix with Hurwitz characteristic polynomial has an exponentially
decaying transition operator. No diagonalizability assumption is needed. -/
theorem hurwitz_transition_bound (hM : IsHurwitzPoly M.charpoly) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ t ≥ 0, ‖zohMatrixA M t‖ ≤ C * Real.exp (-α * t) := by
  obtain ⟨c, hc, hs⟩ := spectral_shift M hM
  obtain ⟨q, C, _, hq, hC, hpow⟩ := power_envelope (M + c • 1) hc hs
  refine ⟨c - q, C, sub_pos.mpr hq, hC, fun t ht => ?_⟩
  have he : zohMatrixA (M + c • 1) t = Real.exp (t * c) • zohMatrixA M t := by
    unfold zohMatrixA
    have he' : NormedSpace.exp ((t*c) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        Real.exp (t*c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa only [Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one] using!
        (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix (Fin n) (Fin n) ℝ) (t*c)).symm
    rw [smul_add, smul_smul]
    refine (NormedSpace.exp_add_of_commute
      ((Commute.one_right (t • M)).smul_right (t * c))).trans ?_
    exact (congrArg (fun N => NormedSpace.exp (t • M) * N) he').trans
      (by rw [mul_smul_comm, Matrix.mul_one])
  have hb := exp_envelope _ hpow ht
  rw [he, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (t * c))).mp
  convert hb using 1
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem flow_add (a b : ℝ) :
    zohMatrixA M a * zohMatrixA M b = zohMatrixA M (a+b) := by
  unfold zohMatrixA
  rw [add_smul]
  exact (NormedSpace.exp_add_of_commute (((Commute.refl M).smul_left a).smul_right b)).symm

private theorem flow_cont : Continuous (zohMatrixA M) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_zohMatrixA_left M t).continuousAt

private theorem flow_transpose (t : ℝ) : zohMatrixA Mᵀ t = (zohMatrixA M t)ᵀ := by
  unfold zohMatrixA
  rw [← transpose_smul, Matrix.exp_transpose]

-- Use the topology carried by the operator norm for Bochner integration.
local instance (priority := high) gramianTopology : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  let G : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAddCommGroup
  G.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance gramianMetrizable : TopologicalSpace.PseudoMetrizableSpace
    (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))

/-- The infinite-horizon observability Gramian with identity output. -/
def hurwitzGramian : Matrix (Fin n) (Fin n) ℝ :=
  ∫ t in Ioi (0 : ℝ), zohMatrixA Mᵀ t * zohMatrixA M t

private theorem gramian_convergence (hM : IsHurwitzPoly M.charpoly) :
    IntegrableOn (fun t => zohMatrixA Mᵀ t * zohMatrixA M t) (Ioi 0) ∧
    Tendsto (fun t => zohMatrixA Mᵀ t * zohMatrixA M t) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, _, h⟩ := hurwitz_transition_bound M hM
  obtain ⟨b, D, hb, _, h'⟩ := hurwitz_transition_bound Mᵀ (by rwa [charpoly_transpose])
  have hn : -b + -a < 0 := by linarith
  have he (t : ℝ) (ht : 0 ≤ t) : ‖zohMatrixA Mᵀ t * zohMatrixA M t‖ ≤
      D*C * Real.exp ((-b + -a) * t) := by
    rw [add_mul, Real.exp_add, mul_mul_mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul (h' t ht) (h t ht) (norm_nonneg _)
      ((norm_nonneg _).trans (h' t ht)))
  constructor
  · have hg : Continuous (fun t => zohMatrixA Mᵀ t * zohMatrixA M t) :=
      (flow_cont Mᵀ).matrix_mul (flow_cont M)
    apply ((integrableOn_exp_mul_Ioi hn 0).integrable.const_mul (D*C)).mono'
      hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using he t ht.out.le
  · refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono he) ?_
    simpa only [mul_zero, Function.comp_def, id_eq] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hn)).const_mul (D*C)

private theorem gramian_symmetric
    (hi : IntegrableOn (fun t => zohMatrixA Mᵀ t * zohMatrixA M t) (Ioi 0)) :
    (hurwitzGramian M)ᵀ = hurwitzGramian M := by
  let T := (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  refine (T.integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun t => show (zohMatrixA Mᵀ t * zohMatrixA M t)ᵀ =
    zohMatrixA Mᵀ t * zohMatrixA M t by rw [flow_transpose, transpose_mul, transpose_transpose]

private theorem gramian_pos
    (hi : IntegrableOn (fun t => zohMatrixA Mᵀ t * zohMatrixA M t) (Ioi 0)) :
    (hurwitzGramian M).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (gramian_symmetric M hi))
    (fun v hv => ?_)
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ((dotProductBilin ℝ ℝ v).comp ((mulVecBilin ℝ ℝ).flip v)).toContinuousLinearMap
  rw [star_trivial]
  change 0 < L (hurwitzGramian M)
  unfold hurwitzGramian
  rw [← L.integral_comp_comm hi]
  have hp (t : ℝ) : 0 < L (zohMatrixA Mᵀ t * zohMatrixA M t) := by
    change 0 < v ⬝ᵥ ((zohMatrixA Mᵀ t * zohMatrixA M t) *ᵥ v)
    rw [flow_transpose, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    have hne : zohMatrixA M t *ᵥ v ≠ 0 := by
      intro hz
      apply hv
      simpa only [mulVec_mulVec, flow_add, neg_add_cancel, zohMatrixA_zero, one_mulVec,
        mulVec_zero] using congrArg (fun x => zohMatrixA M (-t) *ᵥ x) hz
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hne))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => (hp t).le) (L.integrable_comp hi)]
  apply lt_of_lt_of_le (show 0 < volume (Ioi (0 : ℝ)) by simp) (measure_mono ?_)
  exact fun t ht => ⟨(hp t).ne', ht⟩

private theorem gramian_equation (hM : IsHurwitzPoly M.charpoly) :
    Mᵀ * hurwitzGramian M + hurwitzGramian M * M = -1 := by
  obtain ⟨hi, ht⟩ := gramian_convergence M hM
  let L := ((mulLeftLinearMap (Fin n) ℝ Mᵀ) +
    (mulRightLinearMap (Fin n) ℝ M)).toContinuousLinearMap
  let G := fun t => zohMatrixA Mᵀ t * zohMatrixA M t
  have hd (t : ℝ) (_ : t ∈ Ici 0) : HasDerivAt G (L (G t)) t := by
    change HasDerivAt G (Mᵀ * G t + G t * M) t
    simpa only [G, Matrix.mul_assoc] using!
      (hasDerivAt_zohMatrixA_left Mᵀ t).mul (hasDerivAt_zohMatrixA_right M t)
  change L (hurwitzGramian M) = _
  unfold hurwitzGramian
  rw [← L.integral_comp_comm hi, integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (L.integrable_comp hi) ht]
  simp [G]

/-- The Hurwitz condition gives an absolutely convergent integral, a positive
definite Lyapunov pair with identity dissipation, and a common rate for all
initial states of the reduced equation. -/
theorem hurwitz_lyapunov_bridge (hM : IsHurwitzPoly M.charpoly) :
    IntegrableOn (fun t => zohMatrixA Mᵀ t * zohMatrixA M t) (Ioi 0) ∧
    (hurwitzGramian M).PosDef ∧ (1 : Matrix (Fin n) (Fin n) ℝ).PosDef ∧
    SatisfiesContinuousLyapunov M (hurwitzGramian M) 1 ∧
    Mᵀ * hurwitzGramian M + hurwitzGramian M * M = -1 ∧
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ t ≥ 0, ∀ v : Fin n → ℝ,
      ‖zohMatrixA M t *ᵥ v‖ ≤ C * Real.exp (-α * t) * ‖v‖ := by
  have hi := (gramian_convergence M hM).1
  have he := gramian_equation M hM
  obtain ⟨α, C, ha, hc, hb⟩ := hurwitz_transition_bound M hM
  exact ⟨hi, gramian_pos M hi, PosDef.one, ⟨gramian_symmetric M hi, by rw [he, neg_neg]⟩,
    he, α, C, ha, hc, fun t ht v => (linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))⟩

end Hurwitz

section Variation

variable {a b : ℝ}

private theorem int_coord {f : ℝ → Fin n → ℝ} (hf : IntervalIntegrable f volume a b)
    (i : Fin n) : IntervalIntegrable (fun s => f s i) volume a b :=
  intervalIntegrable_iff.mpr (hf.def'.integrable.eval i)

private theorem integral_coord {f : ℝ → Fin n → ℝ} (hf : IntervalIntegrable f volume a b)
    (i : Fin n) : (∫ s in a..b, f s) i = ∫ s in a..b, f s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hf).symm

private theorem int_action {F : ℝ → Matrix (Fin n) (Fin m) ℝ} {f : ℝ → Fin m → ℝ}
    (hF : Continuous F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s => F s *ᵥ f s) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply Integrable.of_eval
  intro i
  exact integrable_finsetSum Finset.univ fun j _ =>
    ((int_coord hf j).continuousOn_mul (hF.matrix_elem i j).continuousOn).def'

private theorem primitive_cont {g : ℝ → Fin n → ℝ} (v : Fin n → ℝ)
    (hg : IntervalIntegrable g volume 0 b) :
    ContinuousOn (fun s => v + ∫ r in (0 : ℝ)..s, g r) (uIcc 0 b) :=
  continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff').mp hg))

private theorem primitive_coord {g : ℝ → Fin n → ℝ} (v : Fin n → ℝ)
    (hg : IntervalIntegrable g volume 0 b) (j : Fin n) :
    ∀ s ∈ uIcc 0 b, v j + (∫ r in (0 : ℝ)..s, g r j) =
      (v + ∫ r in (0 : ℝ)..s, g r) j := by
  intro s hs
  rw [Pi.add_apply, integral_coord (hg.mono_set (uIcc_subset_uIcc_left hs))]

private theorem primitive_ac {g : ℝ → Fin n → ℝ} (v : Fin n → ℝ)
    (hg : IntervalIntegrable g volume 0 b) (j : Fin n) :
    AbsolutelyContinuousOnInterval (fun s => v j + ∫ r in (0 : ℝ)..s, g r j) 0 b :=
  (contDiffOn_const (c := v j) (𝕜 := ℝ) (n := 1)).absolutelyContinuousOnInterval.fun_add
    ((int_coord hg j).absolutelyContinuousOnInterval_intervalIntegral (by simp))

-- Integration by parts with a scalar absolutely continuous primitive.
private theorem product_entry {g : ℝ → Fin n → ℝ} (v : Fin n → ℝ)
    (hg : IntervalIntegrable g volume 0 b) (j : Fin n) {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s) s) (hd : Continuous d) :
    (∫ s in (0 : ℝ)..b, d s * (v + ∫ r in (0 : ℝ)..s, g r) j + f s * g s j) =
      f b * (v + ∫ r in (0 : ℝ)..b, g r) j - f 0 * v j := by
  have hdiff : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hf s).differentiableAt, (funext fun s => (hf s).deriv).symm ▸ hd⟩
  have he := hdiff.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    (primitive_ac v hg j)
  rw [← primitive_coord v hg j b right_mem_uIcc]
  simp only [intervalIntegral.integral_same, add_zero] at he
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(int_coord hg j).ae_hasDerivAt_integral] with s hs hs'
  have hmem := uIoc_subset_uIcc hs'
  have hy := (hs hmem 0 (by simp)).const_add (v j)
  rw [(hf s).deriv, hy.deriv, primitive_coord v hg j s hmem]

private theorem product_integral {g : ℝ → Fin n → ℝ} (v : Fin n → ℝ)
    (hg : IntervalIntegrable g volume 0 b) {F D : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ s, HasDerivAt F (D s) s) (hD : Continuous D) :
    (∫ s in (0 : ℝ)..b, D s *ᵥ (v + ∫ r in (0 : ℝ)..s, g r) + F s *ᵥ g s) =
      F b *ᵥ (v + ∫ r in (0 : ℝ)..b, g r) - F 0 *ᵥ v := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  let y := fun s => v + ∫ r in (0 : ℝ)..s, g r
  have hy : ContinuousOn y (uIcc 0 b) := primitive_cont v hg
  have hi := (int_action hD hy.intervalIntegrable).add (int_action hc hg)
  funext i
  rw [integral_coord hi, Pi.sub_apply]
  let H := fun j s => D s i j * y s j + F s i j * g s j
  have hH (j : Fin n) (_ : j ∈ Finset.univ) : IntervalIntegrable (H j) volume 0 b :=
    ((int_coord hy.intervalIntegrable j).continuousOn_mul
      (hD.matrix_elem i j).continuousOn).add
        ((int_coord hg j).continuousOn_mul (hc.matrix_elem i j).continuousOn)
  simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_finsetSum hH]
  apply Finset.sum_congr rfl
  intro j _
  have hder (s : ℝ) : HasDerivAt (fun r => F r i j) (D s i j) s :=
    (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hF s)
  exact product_entry v hg j hder (hD.matrix_elem i j)

variable (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
  (f x : ℝ → Fin n → ℝ)

private theorem nonneg_of_window {s t : ℝ} (ht : 0 ≤ t) (hs : s ∈ uIcc 0 t) : 0 ≤ s :=
  ((uIcc_of_le ht) ▸ hs : s ∈ Icc 0 t).1

private theorem backward_deriv (s : ℝ) :
    HasDerivAt (fun r => zohMatrixA A (-r)) (-(zohMatrixA A (-s) * A)) s := by
  simpa only [Function.comp_def, id_eq, neg_one_smul] using!
    (hasDerivAt_zohMatrixA_right A (-s)).scomp s (hasDerivAt_id s).neg

private theorem transport_integral
    (hx : ∀ t ≥ 0, IntervalIntegrable (fun r => A *ᵥ x r + f r) volume 0 t ∧
      x t = v + ∫ r in (0 : ℝ)..t, A *ᵥ x r + f r) (t : ℝ) (ht : 0 ≤ t) :
    x t = zohMatrixA A t *ᵥ (v + ∫ s in (0 : ℝ)..t, zohMatrixA A (-s) *ᵥ f s) := by
  have hd : Continuous (fun s => -(zohMatrixA A (-s) * A)) :=
    (((flow_cont A).comp continuous_id.neg).matrix_mul continuous_const).neg
  have hi := product_integral v (hx t ht).1 (backward_deriv A) hd
  have he : (∫ s in (0 : ℝ)..t, zohMatrixA A (-s) *ᵥ f s) =
      zohMatrixA A (-t) *ᵥ x t - v := by
    rw [← (hx t ht).2, neg_zero, zohMatrixA_zero, one_mulVec] at hi
    refine Eq.trans ?_ hi
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [← (hx s (nonneg_of_window ht hs)).2, neg_mulVec, mulVec_add, mulVec_mulVec,
      neg_add_cancel_left]
  rw [he, add_sub_cancel, mulVec_mulVec, flow_add, add_neg_cancel, zohMatrixA_zero, one_mulVec]

private theorem variation_integral {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (hx : ∀ r ≥ 0, x r = zohMatrixA A r *ᵥ
      (v + ∫ s in (0 : ℝ)..r, zohMatrixA A (-s) *ᵥ f s)) :
    IntervalIntegrable (fun r => A *ᵥ x r + f r) volume 0 t ∧
      x t = v + ∫ r in (0 : ℝ)..t, A *ᵥ x r + f r := by
  let g := fun s => zohMatrixA A (-s) *ᵥ f s
  have hg : IntervalIntegrable g volume 0 t :=
    int_action ((flow_cont A).comp continuous_id.neg) hf
  have hd : Continuous (fun s => A * zohMatrixA A s) :=
    continuous_const.matrix_mul (flow_cont A)
  have hi := product_integral v hg (hasDerivAt_zohMatrixA_left A) hd
  let y := fun s => v + ∫ r in (0 : ℝ)..s, g r
  have he : EqOn (fun s => (A * zohMatrixA A s) *ᵥ y s + zohMatrixA A s *ᵥ g s)
      (fun s => A *ᵥ x s + f s) (uIcc 0 t) := by
    intro s hs
    dsimp only [y, g]
    rw [hx s (nonneg_of_window ht hs), mulVec_mulVec, flow_add, add_neg_cancel,
      zohMatrixA_zero, one_mulVec, mulVec_mulVec]
  have hi' := (int_action hd (primitive_cont v hg).intervalIntegrable).add
    (int_action (flow_cont A) hg)
  refine ⟨IntervalIntegrable.congr (he.mono uIoc_subset_uIcc) hi', ?_⟩
  rw [← intervalIntegral.integral_congr he, hx t ht]
  rw [zohMatrixA_zero, one_mulVec] at hi
  rw [← sub_eq_iff_eq_add', hi]

/-- Variation of constants for locally integrable forcing on the forward half-line.
The integrability assertion rules out using the default value of a divergent integral. -/
theorem integral_trajectory_iff_variation (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t) :
    (∀ t ≥ 0, IntervalIntegrable (fun r => A *ᵥ x r + f r) volume 0 t ∧
      x t = v + ∫ r in (0 : ℝ)..t, A *ᵥ x r + f r) ↔
    ∀ t ≥ 0, x t = zohMatrixA A t *ᵥ
      (v + ∫ s in (0 : ℝ)..t, zohMatrixA A (-s) *ᵥ f s) :=
  ⟨transport_integral A v f x, fun hx t ht => variation_integral A v f x ht (hf t ht) hx⟩

private theorem flow_solution (t : ℝ) :
    HasDerivAt (fun s => zohMatrixA A s *ᵥ v) (A *ᵥ (zohMatrixA A t *ᵥ v)) t := by
  rw [mulVec_mulVec]
  exact ((mulVecBilin (m := Fin n) ℝ ℝ).flip v).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_zohMatrixA_left A t)

private theorem free_integral_iff :
    (∀ t ≥ 0, IntervalIntegrable (fun r => A *ᵥ x r) volume 0 t ∧
      x t = v + ∫ r in (0 : ℝ)..t, A *ᵥ x r) ↔
    ∀ t ≥ 0, x t = zohMatrixA A t *ᵥ v := by
  simpa only [add_zero, mulVec_zero, intervalIntegral.integral_zero] using
    integral_trajectory_iff_variation A v (fun _ => 0) x (fun _ _ => intervalIntegrable_const)

end Variation

section Feedback

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (K : Matrix (Fin m) (Fin n) ℝ) (h : ℝ) (x₀ : Fin n → ℝ) (u₀ : ℝ → Fin m → ℝ)

/-- The reduced generator for feedback from the Artstein state. -/
def artsteinGenerator := A + zohMatrixA A (-h) * B * K

/-- The reduced initial state, including the entire history window. -/
def artsteinInitial : Fin n → ℝ :=
  x₀ + ∫ s in (-h)..0, zohMatrixA A (-s - h) *ᵥ (B *ᵥ u₀ s)

/-- Control obtained by continuing the given history with the reduced flow. -/
def predictorL2Control (t : ℝ) : Fin m → ℝ :=
  if t < 0 then u₀ t else
    K *ᵥ (zohMatrixA (artsteinGenerator A B K h) t *ᵥ artsteinInitial A B h x₀ u₀)

/-- Variation of constants in input time. The upper limit is the last
control time which has reached the plant. -/
def delayedPlantState (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  zohMatrixA A t *ᵥ (x₀ + ∫ s in (-h)..(t-h), zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s))

/-- An integral solution with locally integrable control. Values before the
specified time domains are unrestricted. No compatibility at zero is required. -/
def IsPredictorL2Solution (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  EqOn u u₀ (Ico (-h) 0) ∧
  (∀ t ≥ 0, IntervalIntegrable u volume (-h) t) ∧
  (∀ t ≥ 0, IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u (s-h)) volume 0 t ∧
    x t = x₀ + ∫ s in (0 : ℝ)..t, A *ᵥ x s + B *ᵥ u (s-h)) ∧
  ∀ t ≥ 0, u t = K *ᵥ artsteinState A B h x u t

variable {h x₀ u₀} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}

private theorem history_int (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0))) :
    IntervalIntegrable u₀ volume (-h) 0 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hh)).mpr
    (hu₀.integrable (by norm_num))

private theorem kernel_int {a b : ℝ} (h : ℝ) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun s => zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s)) volume a b :=
  int_action ((flow_cont A).comp (continuous_id.neg.sub continuous_const))
    (int_action continuous_const hu)

private theorem past_kernel {r : ℝ} (hl : -h ≤ r) (hr : r ≤ 0)
    (hp : EqOn u u₀ (Ico (-h) 0)) :
    (∫ s in (-h)..r, zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s)) =
      ∫ s in (-h)..r, zohMatrixA A (-s-h) *ᵥ (B *ᵥ u₀ s) := by
  apply intervalIntegral.integral_congr_Ioo_of_le hl
  intro s hs
  dsimp only
  rw [hp (show s ∈ Ico (-h) 0 from ⟨hs.1.le, hs.2.trans_le hr⟩)]

private theorem delayed_iff (hh : 0 ≤ h) (hu : ∀ t ≥ 0, IntervalIntegrable u volume (-h) t) :
    (∀ t ≥ 0, IntervalIntegrable (fun s => A *ᵥ x s + B *ᵥ u (s-h)) volume 0 t ∧
      x t = x₀ + ∫ s in (0 : ℝ)..t, A *ᵥ x s + B *ᵥ u (s-h)) ↔
    EqOn x (delayedPlantState A B h x₀ u) (Ici 0) := by
  have hf (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (fun s => B *ᵥ u (s-h)) volume 0 t := by
    refine int_action continuous_const ?_
    have hi : IntervalIntegrable u volume (-h) (t-h) := by
      apply (hu t ht).mono_set
      rw [uIcc_of_le (by linarith : -h ≤ t-h), uIcc_of_le (by linarith : -h ≤ t)]
      exact Icc_subset_Icc_right (sub_le_self t hh)
    simpa only [neg_add_cancel, sub_add_cancel] using hi.comp_sub_right h
  rw [integral_trajectory_iff_variation A x₀ _ x hf]
  have he (t : ℝ) : (∫ s in (0 : ℝ)..t, zohMatrixA A (-s) *ᵥ (B *ᵥ u (s-h))) =
      ∫ s in (-h)..(t-h), zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s) := by
    simpa only [zero_sub, neg_sub, sub_right_comm, sub_self] using
      intervalIntegral.integral_comp_sub_right (a := 0) (b := t)
        (fun s => zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s)) h
  simp_rw [he]
  exact ⟨fun hy _ ht => hy _ ht, fun hy _ ht => hy ht⟩

private theorem artstein_transport (hh : 0 ≤ h) (hp : EqOn u u₀ (Ico (-h) 0))
    (hu : ∀ t ≥ 0, IntervalIntegrable u volume (-h) t)
    (hx : EqOn x (delayedPlantState A B h x₀ u) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    artsteinState A B h x u t = zohMatrixA A t *ᵥ
      (artsteinInitial A B h x₀ u₀ +
        ∫ s in (0 : ℝ)..t, zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s)) := by
  let g := fun s => zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s)
  have hi : IntervalIntegrable g volume (-h) t := kernel_int A B h (hu t ht)
  have hs (r : ℝ) (hr : r ∈ Icc (-h) t) :
      IntervalIntegrable g volume (-h) r ∧ IntervalIntegrable g volume r t := by
    have hr' : r ∈ uIcc (-h) t := by rwa [uIcc_of_le (by linarith : -h ≤ t)]
    exact ⟨hi.mono_set (uIcc_subset_uIcc_left hr'), hi.mono_set (uIcc_subset_uIcc_right hr')⟩
  obtain ⟨hl, hr⟩ := hs (t-h) ⟨by linarith, sub_le_self _ hh⟩
  obtain ⟨hl', hr'⟩ := hs 0 ⟨neg_nonpos.mpr hh, ht⟩
  have hw : (∫ s in (t-h)..t, zohMatrixA A (t-h-s) *ᵥ (B *ᵥ u s)) =
      zohMatrixA A t *ᵥ (∫ s in (t-h)..t, g s) := by
    refine Eq.trans ?_ ((zohMatrixA A t).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hr)
    apply intervalIntegral.integral_congr
    intro s _
    change _ = zohMatrixA A t *ᵥ (zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s))
    rw [mulVec_mulVec, flow_add, show t + (-s-h) = t-h-s by ring]
  rw [artsteinState, hx ht, hw, delayedPlantState, artsteinInitial,
    ← past_kernel A B (neg_nonpos.mpr hh) le_rfl hp, ← mulVec_add, add_assoc, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hl hr,
    intervalIntegral.integral_add_adjacent_intervals hl' hr']

private theorem reduced_iff {z : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    (hu : ∀ t ≥ 0, IntervalIntegrable u volume 0 t)
    (hk : ∀ t ≥ 0, u t = K *ᵥ z t) :
    (∀ t ≥ 0, z t = zohMatrixA A t *ᵥ
      (v + ∫ s in (0 : ℝ)..t, zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s))) ↔
    ∀ t ≥ 0, z t = zohMatrixA (artsteinGenerator A B K h) t *ᵥ v := by
  let f := fun s => zohMatrixA A (-h) *ᵥ (B *ᵥ u s)
  have hf (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
    int_action continuous_const (int_action continuous_const (hu t ht))
  have he (s : ℝ) : zohMatrixA A (-s) *ᵥ f s = zohMatrixA A (-s-h) *ᵥ (B *ᵥ u s) := by
    dsimp only [f]
    rw [mulVec_mulVec, flow_add, sub_eq_add_neg]
  have hv := integral_trajectory_iff_variation A v f z hf
  simp_rw [he] at hv
  rw [← hv, ← free_integral_iff]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have heq : EqOn (fun s => A *ᵥ z s + f s)
      (fun s => artsteinGenerator A B K h *ᵥ z s) (uIcc 0 t) := by
    intro s hs
    dsimp only [artsteinGenerator, f]
    rw [hk s (nonneg_of_window ht hs), add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [intervalIntegral.integral_congr heq, intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)]

private theorem forward_int (hu : ∀ t ≥ 0, IntervalIntegrable u volume (-h) t)
    (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable u volume 0 t :=
  (hu 0 le_rfl).symm.trans (hu t ht)

/-- Explicit solution for any integrable history, including zero delay. -/
theorem predictor_solution_of_integrable (hh : 0 ≤ h)
    (hu₀ : IntegrableOn u₀ (Icc (-h) 0)) :
    let u := predictorL2Control A B K h x₀ u₀
    IsPredictorL2Solution A B K h x₀ u₀ (delayedPlantState A B h x₀ u) u := by
  intro u
  let v := artsteinInitial A B h x₀ u₀
  let z := fun t => zohMatrixA (artsteinGenerator A B K h) t *ᵥ v
  have hk (t : ℝ) (ht : 0 ≤ t) : u t = K *ᵥ z t := ite_eq_right ht.not_gt
  have hp : EqOn u u₀ (Ico (-h) 0) := fun _ hs => ite_eq_left hs.2
  have hi : IntervalIntegrable u volume (-h) 0 := by
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hh)).mpr
      hu₀).congr_uIoo
    rw [uIoo_of_le (neg_nonpos.mpr hh)]
    exact fun _ hs => (hp (Ioo_subset_Ico_self hs)).symm
  have hc : Continuous (fun t => K *ᵥ z t) :=
    continuous_const.matrix_mulVec ((flow_cont _).matrix_mulVec continuous_const)
  have hu (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable u volume (-h) t := by
    refine hi.trans (IntervalIntegrable.congr ?_ (hc.intervalIntegrable 0 t))
    intro s hs
    exact (hk s (nonneg_of_window ht (uIoc_subset_uIcc hs))).symm
  have hx : EqOn (delayedPlantState A B h x₀ u) (delayedPlantState A B h x₀ u) (Ici 0) :=
    fun _ _ => rfl
  have hz := (reduced_iff A B K (h := h) (v := v) (forward_int hu) hk).mpr
    (fun _ _ => rfl)
  refine ⟨hp, hu, (delayed_iff A B hh hu).mpr hx, fun t ht => ?_⟩
  rw [hk t ht, artstein_transport A B hh hp hu hx ht, hz t ht]

/-- Every integral solution has the same reduced trajectory. -/
theorem artstein_l2_closed_form (hh : 0 ≤ h)
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u) {t : ℝ} (ht : 0 ≤ t) :
    artsteinState A B h x u t =
      zohMatrixA (artsteinGenerator A B K h) t *ᵥ artsteinInitial A B h x₀ u₀ :=
  (reduced_iff A B K (forward_int hs.2.1) hs.2.2.2).mp
    (fun _ hr => artstein_transport A B hh hs.1 hs.2.1
      ((delayed_iff A B hh hs.2.1).mp hs.2.2.1) hr) t ht

/-- Uniqueness on the physical domains, with no restriction on extensions of
the signals to unused times. -/
theorem predictor_solution_unique (hh : 0 ≤ h)
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u)
    {y : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ}
    (hs' : IsPredictorL2Solution A B K h x₀ u₀ y w) :
    EqOn x y (Ici 0) ∧ EqOn u w (Ici (-h)) := by
  have he : EqOn u w (Ici (-h)) := by
    intro t ht
    rcases lt_or_ge t 0 with ht' | ht'
    · exact (hs.1 ⟨ht, ht'⟩).trans (hs'.1 ⟨ht, ht'⟩).symm
    rw [hs.2.2.2 t ht', hs'.2.2.2 t ht', artstein_l2_closed_form A B K hh hs ht',
      artstein_l2_closed_form A B K hh hs' ht']
  refine ⟨fun t ht => ?_, he⟩
  rw [(delayed_iff A B hh hs.2.1).mp hs.2.2.1 ht,
    (delayed_iff A B hh hs'.2.1).mp hs'.2.2.1 ht]
  unfold delayedPlantState
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show -h ≤ t-h by linarith [mem_Ici.mp ht])]
  intro s hs
  dsimp only
  rw [he hs.1]

/-- For square-integrable history the plant is given by variation of constants
and the control by the reduced flow. The solution is unique on the forward
half-line and the prescribed history interval. -/
theorem predictor_l2_exists_unique (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0))) :
    ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPredictorL2Solution A B K h x₀ u₀ x u ∧
      x = delayedPlantState A B h x₀ u ∧ u = predictorL2Control A B K h x₀ u₀ ∧
      ∀ (y : ℝ → Fin n → ℝ) (w : ℝ → Fin m → ℝ),
        IsPredictorL2Solution A B K h x₀ u₀ y w →
        EqOn x y (Ici 0) ∧ EqOn u w (Ici (-h)) := by
  have hs := predictor_solution_of_integrable A B K (x₀ := x₀) hh
    (show IntegrableOn u₀ (Icc (-h) 0) volume from hu₀.integrable (by norm_num))
  exact ⟨_, _, hs, rfl, rfl, fun _ _ => predictor_solution_unique A B K hh hs⟩

/-- Absolute continuity on each compact time interval, component by component,
and the integral equation even across the switch at one delay. -/
theorem predictor_l2_caratheodory (hs : IsPredictorL2Solution A B K h x₀ u₀ x u)
    {t : ℝ} (ht : 0 ≤ t) :
    x 0 = x₀ ∧ (∀ i, AbsolutelyContinuousOnInterval (fun s => x s i) 0 t) ∧
    x t = x₀ + ∫ s in (0 : ℝ)..t, A *ᵥ x s + B *ᵥ u (s-h) := by
  have hi := (hs.2.2.1 t ht).1
  refine ⟨by simpa using (hs.2.2.1 0 le_rfl).2, fun i => ?_, (hs.2.2.1 t ht).2⟩
  apply (primitive_ac x₀ hi i).congr
  intro s hmem
  exact (primitive_coord x₀ hi i s hmem).trans
    (congrFun (hs.2.2.1 s (nonneg_of_window ht hmem)).2.symm i)

/-- The measured state after one delay is exactly the transported reduced
state, without assuming continuity of the initial history. -/
theorem predictor_l2_future_state (hh : 0 ≤ h)
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u) {t : ℝ} (ht : h ≤ t) :
    x t = zohMatrixA A h *ᵥ artsteinState A B h x u (t-h) := by
  have hx := (delayed_iff A B hh hs.2.1).mp hs.2.2.1
  have hr := sub_nonneg.mpr ht
  have hi := kernel_int A B h (hs.2.1 0 le_rfl)
  have hj := kernel_int A B h (forward_int hs.2.1 _ hr)
  rw [artstein_transport A B hh hs.1 hs.2.1 hx hr, hx (hh.trans ht),
    delayedPlantState, artsteinInitial, ← past_kernel A B (neg_nonpos.mpr hh) le_rfl hs.1,
    add_assoc, intervalIntegral.integral_add_adjacent_intervals hi hj, mulVec_mulVec,
    flow_add, add_sub_cancel]

/-- Before the feedback reaches the plant only the prescribed history drives
the input integral. The value at the right endpoint has measure zero. -/
theorem predictor_l2_initial_interval (hs : IsPredictorL2Solution A B K h x₀ u₀ x u)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    x t = x₀ + ∫ s in (0 : ℝ)..t, A *ᵥ x s + B *ᵥ u₀ (s-h) := by
  rw [(hs.2.2.1 t ht.1).2]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro s hmem
  dsimp only
  rw [hs.1 (show s-h ∈ Ico (-h) 0 from
    ⟨by linarith [hmem.1], sub_neg.mpr (hmem.2.trans_le ht.2)⟩)]

private theorem transported_generator (v : Fin n → ℝ) (h : ℝ) :
    zohMatrixA A h *ᵥ (artsteinGenerator A B K h *ᵥ v) =
      A *ᵥ (zohMatrixA A h *ᵥ v) + B *ᵥ (K *ᵥ v) := by
  have hc : Commute (zohMatrixA A h) A := ((Commute.refl A).smul_left h).exp_left
  rw [artsteinGenerator, add_mulVec, mulVec_add, mulVec_mulVec, hc.eq,
    mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, flow_add, add_neg_cancel,
    zohMatrixA_zero, Matrix.one_mul, mulVec_mulVec, mulVec_mulVec]

/-- The trajectory is classically differentiable after one delay. At the
switch the derivative is taken from the right, as required for rough histories. -/
theorem predictor_l2_classical (hh : 0 ≤ h)
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u) :
    ContDiffOn ℝ 1 x (Ici h) ∧
    (∀ t ≥ h, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u (t-h)) (Ici h) t) ∧
    ∀ t > h, HasDerivAt x (A *ᵥ x t + B *ᵥ u (t-h)) t := by
  let M := artsteinGenerator A B K h
  let v := artsteinInitial A B h x₀ u₀
  let z := fun t => zohMatrixA M (t-h) *ᵥ v
  let y := fun t => zohMatrixA A h *ᵥ z t
  have he (t : ℝ) (ht : h ≤ t) : x t = y t := by
    rw [predictor_l2_future_state A B K hh hs ht,
      artstein_l2_closed_form A B K hh hs (sub_nonneg.mpr ht)]
  have hd (t : ℝ) : HasDerivAt y (zohMatrixA A h *ᵥ (M *ᵥ z t)) t := by
    have dz : HasDerivAt z (M *ᵥ z t) t := by
      simpa only [Function.comp_def, id_eq, one_smul] using!
        (flow_solution M v (t-h)).scomp t ((hasDerivAt_id t).sub_const h)
    exact (zohMatrixA A h).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dz
  have hode (t : ℝ) (ht : h ≤ t) :
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u (t-h)) (Ici h) t := by
    rw [he t ht, hs.2.2.2 _ (sub_nonneg.mpr ht),
      artstein_l2_closed_form A B K hh hs (sub_nonneg.mpr ht)]
    change HasDerivWithinAt x (A *ᵥ (zohMatrixA A h *ᵥ z t) + B *ᵥ (K *ᵥ z t)) (Ici h) t
    rw [← transported_generator]
    exact (hd t).hasDerivWithinAt.congr (fun s hs' => he s hs') (he t ht)
  refine ⟨?_, hode, fun t ht => (hode t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩
  have hc : Continuous z :=
    ((flow_cont M).comp (continuous_id.sub continuous_const)).matrix_mulVec continuous_const
  have hy : ContDiff ℝ 1 y := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]
    exact continuous_const.matrix_mulVec (continuous_const.matrix_mulVec hc)
  exact hy.contDiffOn.congr (fun t ht => he t ht)

end Feedback

section Estimates

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (K : Matrix (Fin m) (Fin n) ℝ) {h : ℝ} {x₀ : Fin n → ℝ} {u₀ : ℝ → Fin m → ℝ}
  {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}

/-- The real-valued L² norm on the input history interval. -/
def historyL2Norm (h : ℝ) (u₀ : ℝ → Fin m → ℝ) : ℝ :=
  (eLpNorm u₀ 2 (volume.restrict (Icc (-h) 0))).toReal

/-- Uniform transition bound on both the forward and backward delay window. -/
def delayTransitionBound (h : ℝ) : ℝ :=
  max 1 (sSup ((fun s => ‖zohMatrixA A s‖) '' Icc (-h) h))

private theorem window_pos (h : ℝ) : 0 < delayTransitionBound A h :=
  one_pos.trans_le (le_max_left _ _)

private theorem window_le {s : ℝ} (hs : s ∈ Icc (-h) h) :
    ‖zohMatrixA A s‖ ≤ delayTransitionBound A h := by
  apply le_trans _ (le_max_right _ _)
  exact le_csSup (isCompact_Icc.bddAbove_image (flow_cont A).norm.continuousOn) ⟨s, hs, rfl⟩

private theorem history_l1 (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0))) :
    (∫ s in (-h)..0, ‖u₀ s‖) ≤ Real.sqrt h * historyL2Norm h u₀ := by
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hu₀.aestronglyMeasurable
  have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [he] at hle
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top hu₀.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) hle
  rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hh), ← integral_Icc_eq_integral_Ioc,
    integral_norm_eq_lintegral_eNorm hu₀.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hu₀.aestronglyMeasurable, historyL2Norm, mul_comm,
    Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
    Real.volume_Icc, zero_sub, neg_neg, ENNReal.toReal_ofReal hh] at hn
  exact hn

private theorem kernel_bound (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0))) {r : ℝ} (hr : r ∈ Icc (-h) 0) :
    ‖∫ s in (-h)..r, zohMatrixA A (-s-h) *ᵥ (B *ᵥ u₀ s)‖ ≤
      delayTransitionBound A h * ‖B‖ * Real.sqrt h * historyL2Norm h u₀ := by
  have hi := history_int hh hu₀
  have hr' : r ∈ uIcc (-h) 0 := by rwa [uIcc_of_le (neg_nonpos.mpr hh)]
  have hj := hi.mono_set (uIcc_subset_uIcc_left hr')
  have hR := window_pos A h
  let D := delayTransitionBound A h * ‖B‖
  have hd : 0 ≤ D := mul_nonneg hR.le (norm_nonneg _)
  calc
    _ ≤ ∫ s in (-h)..r, ‖zohMatrixA A (-s-h) *ᵥ (B *ᵥ u₀ s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr.1
    _ ≤ ∫ s in (-h)..r, D * ‖u₀ s‖ := by
      apply intervalIntegral.integral_mono_on hr.1 (kernel_int A B h hj).norm (hj.norm.const_mul D)
      intro s hs
      have he := window_le A (show -s-h ∈ Icc (-h) h from
        ⟨by linarith [hs.2, hr.2], by linarith [hs.1]⟩)
      unfold D
      rw [mul_assoc]
      exact (linfty_opNorm_mulVec _ _).trans
        (mul_le_mul he (linfty_opNorm_mulVec B _) (norm_nonneg _) hR.le)
    _ = D * ∫ s in (-h)..r, ‖u₀ s‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ D * (Real.sqrt h * historyL2Norm h u₀) := by
      apply mul_le_mul_of_nonneg_left _ hd
      exact (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun s => norm_nonneg _) hi.norm).trans (history_l1 hh hu₀)
    _ = _ := (mul_assoc _ _ _).symm

/-- Amplification from the initial state and L² history to a partial or
complete reduced initial condition. -/
def historyFactor (h : ℝ) : ℝ :=
  1 + delayTransitionBound A h * ‖B‖ * Real.sqrt h

private theorem factor_pos (h : ℝ) : 0 < historyFactor A B h := by
  have := window_pos A h
  unfold historyFactor
  positivity

private theorem partial_bound (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0))) {r : ℝ} (hr : r ∈ Icc (-h) 0) :
    ‖x₀ + ∫ s in (-h)..r, zohMatrixA A (-s-h) *ᵥ (B *ᵥ u₀ s)‖ ≤
      historyFactor A B h * (‖x₀‖ + historyL2Norm h u₀) := by
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (kernel_bound A B hh hu₀ hr)).trans ?_)
  have hp : 0 ≤ historyL2Norm h u₀ := ENNReal.toReal_nonneg
  have hd : 0 ≤ delayTransitionBound A h * ‖B‖ * Real.sqrt h :=
    mul_nonneg (mul_nonneg (window_pos A h).le (norm_nonneg _)) (Real.sqrt_nonneg _)
  unfold historyFactor
  linarith only [hp, mul_nonneg hd (norm_nonneg x₀)]

private theorem first_window_bound (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0)))
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u) {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖x t‖ ≤ delayTransitionBound A h *
      (historyFactor A B h * (‖x₀‖ + historyL2Norm h u₀)) := by
  have hr : t-h ∈ Icc (-h) 0 := ⟨by linarith [ht.1], sub_nonpos.mpr ht.2⟩
  rw [(delayed_iff A B hh hs.2.1).mp hs.2.2.1 ht.1, delayedPlantState,
    past_kernel A B hr.1 hr.2 hs.1]
  exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul
    (window_le A ⟨(neg_nonpos.mpr hh).trans ht.1, ht.2⟩)
    (partial_bound A B hh hu₀ hr) (norm_nonneg _) (window_pos A h).le)

private theorem state_envelope {α C : ℝ} (ha : 0 < α) (hC : 1 ≤ C) (hh : 0 ≤ h)
    (hu₀ : MemLp u₀ 2 (volume.restrict (Icc (-h) 0)))
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u)
    (hz : ∀ s ≥ 0, ‖artsteinState A B h x u s‖ ≤ C * Real.exp (-α * s) *
      (historyFactor A B h * (‖x₀‖ + historyL2Norm h u₀))) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (delayTransitionBound A h * C * Real.exp (α*h) * historyFactor A B h) *
      Real.exp (-α*t) * (‖x₀‖ + historyL2Norm h u₀) := by
  have hD := window_pos A h
  have hF := factor_pos A B h
  let N := ‖x₀‖ + historyL2Norm h u₀
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have haux : ‖x t‖ ≤ delayTransitionBound A h *
      (C * Real.exp (-α * (t-h)) * (historyFactor A B h * N)) := by
    rcases le_total t h with ht' | ht'
    · apply (first_window_bound A B K hh hu₀ hs ⟨ht, ht'⟩).trans
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (mul_nonneg hF.le hN) ?_) hD.le
      exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le) (sub_nonpos.mpr ht')))
    · rw [predictor_l2_future_state A B K hh hs ht']
      exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul
        (window_le A ⟨(neg_nonpos.mpr hh).trans hh, le_rfl⟩)
        (hz _ (sub_nonneg.mpr ht')) (norm_nonneg _) hD.le)
  refine haux.trans_eq ?_
  rw [show -α * (t-h) = α*h + -α*t by ring, Real.exp_add]
  dsimp only [N]
  ring

private theorem control_envelope {α C : ℝ}
    (hs : IsPredictorL2Solution A B K h x₀ u₀ x u) {t : ℝ} (ht : 0 ≤ t)
    (hz : ‖artsteinState A B h x u t‖ ≤ C * Real.exp (-α * t) *
      (historyFactor A B h * (‖x₀‖ + historyL2Norm h u₀))) :
    ‖u t‖ ≤ ((1 + ‖K‖) * C * historyFactor A B h) *
      Real.exp (-α*t) * (‖x₀‖ + historyL2Norm h u₀) := by
  rw [hs.2.2.2 t ht]
  apply (linfty_opNorm_mulVec _ _).trans
  refine (mul_le_mul (le_add_of_nonneg_left zero_le_one) hz (norm_nonneg _)
    (add_nonneg zero_le_one (norm_nonneg K))).trans_eq ?_
  ring

/-- Uniform exponential estimates for all realizations of a fixed Hurwitz
generator. The rate and the reduced-flow constant are chosen before the delay,
plant, gain, or initial data. Only the two displayed prefactors depend on the
realization. The state estimate includes the first delay interval. -/
theorem predictor_l2_exponential_bound (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsHurwitzPoly M.charpoly) :
    ∃ α C : ℝ, 0 < α ∧ 1 ≤ C ∧
    ∀ {m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (K : Matrix (Fin m) (Fin n) ℝ) (h : ℝ), 0 ≤ h → artsteinGenerator A B K h = M →
      let Cx := delayTransitionBound A h * C * Real.exp (α*h) * historyFactor A B h
      let Cu := (1 + ‖K‖) * C * historyFactor A B h
      0 < Cx ∧ 0 < Cu ∧
      ∀ (x₀ : Fin n → ℝ) (u₀ : ℝ → Fin m → ℝ),
        MemLp u₀ 2 (volume.restrict (Icc (-h) 0)) →
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
          IsPredictorL2Solution A B K h x₀ u₀ x u →
          ∀ t ≥ 0,
            ‖artsteinState A B h x u t‖ ≤ C * Real.exp (-α*t) * ‖artsteinInitial A B h x₀ u₀‖ ∧
            ‖x t‖ ≤ Cx * Real.exp (-α*t) * (‖x₀‖ + historyL2Norm h u₀) ∧
            ‖u t‖ ≤ Cu * Real.exp (-α*t) * (‖x₀‖ + historyL2Norm h u₀) := by
  obtain ⟨_, _, _, _, _, α, c, ha, _, hb⟩ := hurwitz_lyapunov_bridge M hM
  let C := max 1 c
  have hC : 1 ≤ C := le_max_left _ _
  have hCp := one_pos.trans_le hC
  refine ⟨α, C, ha, hC, ?_⟩
  intro m A B K h hh he Cx Cu
  have hd := window_pos A h
  have hf := factor_pos A B h
  refine ⟨by unfold Cx; positivity, by unfold Cu; positivity, ?_⟩
  intro x₀ u₀ hu₀ x u hs
  have hi : ‖artsteinInitial A B h x₀ u₀‖ ≤ historyFactor A B h *
      (‖x₀‖ + historyL2Norm h u₀) := partial_bound A B hh hu₀ ⟨neg_nonpos.mpr hh, le_rfl⟩
  have hz (s : ℝ) (hr : 0 ≤ s) : ‖artsteinState A B h x u s‖ ≤
      C * Real.exp (-α*s) * ‖artsteinInitial A B h x₀ u₀‖ := by
    rw [artstein_l2_closed_form A B K hh hs hr, he]
    exact (hb s hr _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _))
  have hz' (s : ℝ) (hr : 0 ≤ s) := (hz s hr).trans
    (mul_le_mul_of_nonneg_left hi (mul_nonneg hCp.le (Real.exp_pos _).le))
  intro t ht
  exact ⟨hz t ht, state_envelope A B K ha hC hh hu₀ hs hz' ht,
    control_envelope A B K hs ht (hz' t ht)⟩

/-- End-to-end stabilization for the given plant. The constants are uniform
in both the initial state and the square-integrable control history. -/
theorem predictor_l2_stabilization (hh : 0 ≤ h)
    (hM : IsHurwitzPoly (artsteinGenerator A B K h).charpoly) :
    ∃ α Cx Cu : ℝ, 0 < α ∧ 0 < Cx ∧ 0 < Cu ∧
      ∀ (x₀ : Fin n → ℝ) (u₀ : ℝ → Fin m → ℝ),
        MemLp u₀ 2 (volume.restrict (Icc (-h) 0)) →
        ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
          IsPredictorL2Solution A B K h x₀ u₀ x u ∧
          (∀ (y : ℝ → Fin n → ℝ) (w : ℝ → Fin m → ℝ),
            IsPredictorL2Solution A B K h x₀ u₀ y w → EqOn x y (Ici 0) ∧ EqOn u w (Ici (-h))) ∧
          (∀ t ∈ Icc 0 h, x t = x₀ + ∫ s in (0 : ℝ)..t, A *ᵥ x s + B *ᵥ u₀ (s-h)) ∧
          ContDiffOn ℝ 1 x (Ici h) ∧
          (∀ t ≥ h, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u (t-h)) (Ici h) t) ∧
          ∀ t ≥ 0, ‖x t‖ ≤ Cx * Real.exp (-α * t) * (‖x₀‖ + historyL2Norm h u₀) ∧
            ‖u t‖ ≤ Cu * Real.exp (-α * t) * (‖x₀‖ + historyL2Norm h u₀) := by
  obtain ⟨α, C, ha, _, hb⟩ := predictor_l2_exponential_bound _ hM
  obtain ⟨hCx, hCu, bounds⟩ := hb A B K h hh rfl
  refine ⟨α, _, _, ha, hCx, hCu, fun x₀ u₀ hu₀ => ?_⟩
  obtain ⟨x, u, hs, _, _, hu⟩ := predictor_l2_exists_unique A B K (x₀ := x₀) hh hu₀
  obtain ⟨hc, hd, _⟩ := predictor_l2_classical A B K hh hs
  exact ⟨x, u, hs, hu, fun _ ht => predictor_l2_initial_interval A B K hs ht,
    hc, hd, fun t ht => (bounds x₀ u₀ hu₀ x u hs t ht).2⟩

end Estimates

end

end ControlPaperLib.DigitalImplementation

