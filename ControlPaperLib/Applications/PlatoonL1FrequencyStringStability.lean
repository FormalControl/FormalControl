import Mathlib
import ControlPaperLib.Applications.PlatoonStringStability

/-! # Causal convolution links in predecessor-following platoons

The kernel is specified on positive time. All transforms use its zero extension.
The induced gains are least uniform bounds over real inputs. The lower energy
bound uses both quadratures of an exponentially windowed sinusoid.

Reference: D. Swaroop and J. K. Hedrick, String stability of interconnected
systems, IEEE Transactions on Automatic Control 41 (1996), 349–357.
-/

set_option autoImplicit false

namespace ControlPaperLib.Applications

open ControlPaperLib.Composition MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff Convolution SchwartzMap

noncomputable section

/-- Zero-state propagation through one link. -/
def causalLink (h u : ℝ → ℝ) : ℝ → ℝ :=
  posConvolution h u (ContinuousLinearMap.mul ℝ ℝ)

/-- The leader is at index zero. -/
def linkCascade (h u : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := (causalLink h)^[n] u

/-- Transfer function at angular frequency w. -/
def linkResponse (h : ℝ → ℝ) (w : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (↑(-w * t) * Complex.I) * (h t : ℂ)

variable {h u : ℝ → ℝ} {T γ : ℝ}

theorem linkCascade_succ (h u : ℝ → ℝ) (n : ℕ) :
    linkCascade h u (n + 1) = causalLink h (linkCascade h u n) :=
  Function.iterate_succ_apply' _ _ _

private theorem link_eq (h u : ℝ → ℝ) (hT : 0 ≤ T) :
    causalLink h u T = ∫ s in (0 : ℝ)..T, h s * u (T - s) := by
  rcases hT.eq_or_lt with ht | ht
  · simp [← ht, causalLink, posConvolution]
  · simp [causalLink, posConvolution, ht]

theorem causalLink_eq_integral (h u : ℝ → ℝ) (hT : 0 ≤ T) :
    causalLink h u T = ∫ s in (0 : ℝ)..T, h (T - s) * u s := by
  rw [link_eq h u hT]
  simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
    (fun s => h s * u (T - s)) T).symm

/-- The frequency bound needs no sign condition on the impulse response. -/
theorem linkResponse_le_l1 (h : ℝ → ℝ) (w : ℝ) :
    ‖linkResponse h w‖ ≤ ∫ t in Ioi (0 : ℝ), |h t| := by
  unfold linkResponse
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, le_refl]

private theorem response_bdd (h : ℝ → ℝ) :
    BddAbove (range fun w => ‖linkResponse h w‖) :=
  ⟨_, forall_mem_range.mpr (linkResponse_le_l1 h)⟩

theorem linkResponse_sup_le_l1 (h : ℝ → ℝ) :
    (⨆ w, ‖linkResponse h w‖) ≤ ∫ t in Ioi (0 : ℝ), |h t| :=
  ciSup_le (linkResponse_le_l1 h)

section Plancherel

private theorem weak_fourier {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, 𝓕 g x • f x) = ∫ x, g x • 𝓕 f x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hf

private theorem identify_l2 {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (v : Lp ℂ 2 (volume : Measure ℝ))
    (hv : ∀ g : 𝓢(ℝ, ℂ), (∫ x, g x • f x) = Lp.toTemperedDistribution v g) :
    f =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hf ((Lp.memLp v).locallyIntegrable (by norm_num))
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using hv (hc'.toSchwartzMap hg')

private theorem l2_pairing {f : ℝ → ℂ} (hf : MemLp f 2) (g : 𝓢(ℝ, ℂ)) :
    Lp.toTemperedDistribution (hf.toLp f) g = ∫ x, g x • f x := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx using by rw [hx]

private theorem l2_energy {f : ℝ → ℂ} {v : Lp ℂ 2 (volume : Measure ℝ)}
    (hv : f =ᵐ[volume] v) :
    (∫ x, ‖f x‖ ^ 2) = ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he : (‖v‖ : ℂ) ^ 2 = ∫ x, (‖v x‖ : ℂ) ^ 2 := by
    simpa only [inner_self_eq_norm_sq_to_K] using!
      (L2.inner_def (𝕜 := ℂ) v v)
  rw [Complex.ofReal_pow, he]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  simp [hx]

private theorem continuous_ft {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact BoundedContinuousFunction.continuous _

-- Pairing against Schwartz functions identifies the integral transform with
-- the L² isometry in both directions, including when only the output spectrum
-- is known to be square integrable.
private theorem ft_energy {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ w, ‖𝓕 f w‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have he : 𝓕 f =ᵐ[volume] (𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) := by
    apply identify_l2 (continuous_ft hf).locallyIntegrable
    intro g
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      l2_pairing, weak_fourier hf]
  exact ⟨(Lp.memLp _).ae_eq he.symm, by
    rw [l2_energy he, Lp.norm_fourier_eq, l2_energy hf₂.coeFn_toLp.symm]⟩

private theorem inv_ft_mem {f : ℝ → ℂ} (hf : Integrable f) (hF : MemLp (𝓕 f) 2) :
    MemLp f 2 := by
  have he : f =ᵐ[volume] (𝓕⁻ (hF.toLp _) : Lp ℂ 2 volume) := by
    apply identify_l2 hf.locallyIntegrable
    intro g
    rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
      l2_pairing, ← weak_fourier hf, fourier_fourierInv_eq]
  exact (Lp.memLp _).ae_eq he.symm

private theorem multiplier_energy {f y : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hy : Integrable y)
    (hm : ∀ w, ‖𝓕 y w‖ ≤ γ * ‖𝓕 f w‖) :
    MemLp y 2 ∧ (∫ t, ‖y t‖ ^ 2) ≤ γ ^ 2 * ∫ t, ‖f t‖ ^ 2 := by
  obtain ⟨hF, eF⟩ := ft_energy hf hf₂
  have hY := hF.of_le_mul (continuous_ft hy).aestronglyMeasurable (ae_of_all _ hm)
  have hy₂ := inv_ft_mem hy hY
  refine ⟨hy₂, ?_⟩
  rw [← (ft_energy hy hy₂).2, ← eF, ← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF).const_mul _)
  filter_upwards with w
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hm w) 2

end Plancherel

section Energy

private def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

private theorem ft_kernel (h : ℝ → ℝ) (w : ℝ) :
    𝓕 (complexify ((Ioi 0).indicator h)) w = linkResponse h (2 * Real.pi * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, linkResponse,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, smul_eq_mul, complexify, indicator_of_mem hx]
    rw [show -2 * Real.pi * x * w = -(2 * Real.pi * w) * x by ring]
  · simp [complexify, hx]

private theorem whole_energy {f : ℝ → ℝ}
    (hh : IntegrableOn h (Ioi 0)) (hf : Integrable f) (hf₂ : MemLp f 2)
    (hb : ∀ w, ‖linkResponse h w‖ ≤ γ) :
    let y := (Ioi 0).indicator h ⋆[ContinuousLinearMap.mul ℝ ℝ] f
    MemLp y 2 ∧ (∫ t, y t ^ 2) ≤ γ ^ 2 * ∫ t, f t ^ 2 := by
  intro y
  let k := (Ioi 0).indicator h
  have hk : Integrable k := hh.integrable_indicator measurableSet_Ioi
  have hy : Integrable y := hk.integrable_convolution _ hf
  have he : complexify y = complexify k ⋆[ContinuousLinearMap.mul ℂ ℂ] complexify f := by
    funext t
    simp only [complexify, y, k, convolution_mul, ← integral_complex_ofReal, Complex.ofReal_mul]
  have hm (w : ℝ) : ‖𝓕 (complexify y) w‖ ≤ γ * ‖𝓕 (complexify f) w‖ := by
    rw [he, Real.fourier_mul_convolution_eq (show Integrable (complexify k) from hk.ofReal)
      (show Integrable (complexify f) from hf.ofReal), norm_mul, ft_kernel]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  obtain ⟨hY, eY⟩ := multiplier_energy (f := complexify f) hf.ofReal hf₂.ofReal hy.ofReal hm
  refine ⟨hY.mono hy.aestronglyMeasurable (ae_of_all _ fun t => by simp), ?_⟩
  simpa [complexify] using eY

private theorem truncate_link (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ w, ‖linkResponse h w‖ ≤ γ)
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    MemLp (causalLink h u) 2 (volume.restrict (Ioc 0 T)) ∧
    (∫ t in Ioc 0 T, causalLink h u t ^ 2) ≤ γ ^ 2 * ∫ t in Ioc 0 T, u t ^ 2 := by
  let f := (Ioc 0 T).indicator u
  let y := (Ioi 0).indicator h ⋆[ContinuousLinearMap.mul ℝ ℝ] f
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioc).mpr
    (hu.integrable (by norm_num))
  have hf₂ : MemLp f 2 := (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hu
  obtain ⟨hy, he⟩ := whole_energy hh hf hf₂ hb
  have hy' : y = causalLink h ((Iic T).indicator u) := by
    rw [causalLink, posConvolution_eq_convolution_indicator _ _ _ volume, indicator_indicator]
    rfl
  have heq : y =ᵐ[volume.restrict (Ioc 0 T)] causalLink h u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hy', link_eq _ _ ht.1.le, link_eq _ _ ht.1.le]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1.le]
    intro s hs
    simp only [indicator_of_mem (mem_Iic.mpr ((sub_le_self t hs.1).trans ht.2))]
  have ei : (∫ t, f t ^ 2) = ∫ t in Ioc 0 T, u t ^ 2 := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext t
    by_cases ht : t ∈ Ioc 0 T <;> simp [f, ht]
  refine ⟨(hy.restrict _).ae_eq heq, ?_⟩
  rw [← ei]
  refine le_trans (le_of_eq (integral_congr_ae (heq.symm.fun_comp (fun x : ℝ => x ^ 2)))) ?_
  exact (setIntegral_le_integral hy.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans he

/-- Causality allows the global multiplier estimate to be applied to each
truncation separately. Only local square integrability is needed. -/
theorem causalLink_hasFiniteL2Gain (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ w, ‖linkResponse h w‖ ≤ γ)
    (hu : ∀ T : ℝ, MemLp u 2 (volume.restrict (Ioc 0 T))) :
    HasFiniteL2Gain γ 0 (spacingErrorPort u) (spacingErrorPort (causalLink h u)) := by
  intro T hT
  simpa only [intervalIntegral.integral_of_le hT, dotProduct, Fin.sum_univ_one, spacingErrorPort,
    sq, add_zero] using (truncate_link hh hb (hu T)).2

theorem linkCascade_l2_string_stable (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ w, ‖linkResponse h w‖ ≤ 1)
    (hu : ∀ T : ℝ, MemLp u 2 (volume.restrict (Ioc 0 T))) :
    IsL2StringStable (linkCascade h u) := by
  apply l2_string_stability_of_unit_gain zero_le_one le_rfl
  intro n
  rw [linkCascade_succ]
  apply causalLink_hasFiniteL2Gain hh hb
  intro T
  induction n with
  | zero => exact hu T
  | succ n ih =>
    rw [linkCascade_succ]
    exact (truncate_link hh hb ih).1

/-- Energy on the positive half-line. -/
def linkEnergy (u : ℝ → ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), u t ^ 2

/-- Plancherel estimate on the entire half-line, including output regularity. -/
theorem causalLink_l2 (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ w, ‖linkResponse h w‖ ≤ γ)
    (hu : MemLp u 2 (volume.restrict (Ioi 0))) :
    MemLp (causalLink h u) 2 (volume.restrict (Ioi 0)) ∧
    linkEnergy (causalLink h u) ≤ γ ^ 2 * linkEnergy u := by
  have hloc (T : ℝ) := truncate_link hh hb
    (hu.mono_measure (Measure.restrict_mono
      (show Ioc 0 T ⊆ Ioi (0 : ℝ) from Ioc_subset_Ioi_self) le_rfl))
  have hle (T : ℝ) (hT : 0 ≤ T) :
      (∫ t in (0 : ℝ)..T, causalLink h u t ^ 2) ≤ γ ^ 2 * linkEnergy u := by
    rw [intervalIntegral.integral_of_le hT]
    exact (hloc T).2.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hu.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ ht => ht.1)) (sq_nonneg _))
  have hi : IntegrableOn (fun t => causalLink h u t ^ 2) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (γ ^ 2 * linkEnergy u) 0
      (fun t => (hloc t).1.integrable_sq) tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs] using hle t ht
  refine ⟨(memLp_two_iff_integrable_sq ?_).mpr hi, ?_⟩
  · have hu' := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hu
    rw [causalLink, posConvolution_eq_convolution_indicator _ _ _ volume]
    exact ((hh.integrable_indicator measurableSet_Ioi).aestronglyMeasurable.convolution _
      hu'.aestronglyMeasurable).restrict
  · exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
      ((eventually_ge_atTop (0 : ℝ)).mono hle)

theorem linkCascade_l2 (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ w, ‖linkResponse h w‖ ≤ γ)
    (hu : MemLp u 2 (volume.restrict (Ioi 0))) (n : ℕ) :
    MemLp (linkCascade h u n) 2 (volume.restrict (Ioi 0)) ∧
    linkEnergy (linkCascade h u n) ≤ (γ ^ n) ^ 2 * linkEnergy u := by
  induction n with
  | zero => simpa [linkCascade] using hu
  | succ n ih =>
    rw [linkCascade_succ, pow_succ' γ n, mul_pow, mul_assoc]
    obtain ⟨hy, he⟩ := causalLink_l2 hh hb ih.1
    exact ⟨hy, he.trans (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _))⟩

/-- Consecutive vehicles have nonincreasing L² norm, both over the whole
half-line and up to every finite time. -/
theorem linkCascade_l2_step (hh : IntegrableOn h (Ioi 0))
    (hb : ∀ w, ‖linkResponse h w‖ ≤ 1)
    (hu : MemLp u 2 (volume.restrict (Ioi 0))) (n : ℕ) :
    Real.sqrt (linkEnergy (linkCascade h u (n + 1))) ≤
      Real.sqrt (linkEnergy (linkCascade h u n)) ∧
    ∀ T ≥ 0, Real.sqrt (∫ t in (0 : ℝ)..T, linkCascade h u (n + 1) t ^ 2) ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, linkCascade h u n t ^ 2) := by
  have hi := (linkCascade_l2 hh hb hu n).1
  rw [linkCascade_succ]
  constructor
  · apply Real.sqrt_le_sqrt
    simpa using (causalLink_l2 hh hb hi).2
  · intro T ht
    apply Real.sqrt_le_sqrt
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    simpa using (truncate_link hh hb
      (hi.mono_measure (Measure.restrict_mono (show Ioc 0 T ⊆ Ioi (0 : ℝ)
        from Ioc_subset_Ioi_self) le_rfl))).2

/-- Admissible gain bounds quantify over causal real inputs of finite energy. -/
def IsLinkL2Bound (h : ℝ → ℝ) (n : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : ℝ → ℝ, (∀ t < 0, u t = 0) → MemLp u 2 (volume.restrict (Ioi 0)) →
    MemLp (linkCascade h u n) 2 (volume.restrict (Ioi 0)) ∧
      linkEnergy (linkCascade h u n) ≤ b ^ 2 * linkEnergy u

/-- Induced L² norm of the real n-link cascade. -/
def linkL2Gain (h : ℝ → ℝ) (n : ℕ) : ℝ := sInf {b | IsLinkL2Bound h n b}

end Energy

section Sharpness

-- Laplace evaluation against a damped sinusoid converts convolution to
-- multiplication. Its two real quadratures will serve as causal L² inputs.
private def wave (a w t : ℝ) : ℂ :=
  Real.exp (-a * t) * Complex.exp (↑(-w * t) * Complex.I)

private def sample (a w : ℝ) (f : ℝ → ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), wave a w t * f t

private theorem wave_norm (a w t : ℝ) : ‖wave a w t‖ = Real.exp (-a * t) := by
  simp only [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem wave_mul (a w s t : ℝ) : wave a w s * wave a w t = wave a w (s + t) := by
  unfold wave
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add, mul_add, mul_add]

variable {a : ℝ}

private theorem sample_bound (ha : 0 ≤ a) (w : ℝ) (f : ℝ → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖wave a w t * f t‖ ≤ ‖f t‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, wave_norm, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht.out.le))

private theorem sample_int (ha : 0 ≤ a) (w : ℝ) (hu : IntegrableOn u (Ioi 0)) :
    IntegrableOn (fun t => wave a w t * u t) (Ioi 0) := by
  have hc : Continuous (wave a w) := by unfold wave; fun_prop
  exact Integrable.mono hu (hc.aestronglyMeasurable.mul (Integrable.ofReal hu).aestronglyMeasurable)
    (sample_bound ha w u)

private theorem sample_limit (hh : IntegrableOn h (Ioi 0)) (w : ℝ) :
    Tendsto (fun a => sample a w h) (𝓝[>] 0) (𝓝 (linkResponse h w)) := by
  unfold sample linkResponse
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖h t‖)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (sample_int ha.out.le w hh).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha using sample_bound ha.out.le w h
  · exact Integrable.norm hh
  · filter_upwards with t
    have hc : Continuous (fun a => wave a w t * (h t : ℂ)) := by unfold wave; fun_prop
    simpa [wave] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

private theorem sample_link (ha : 0 ≤ a) (w : ℝ) (hh : IntegrableOn h (Ioi 0))
    (hu : IntegrableOn u (Ioi 0)) :
    sample a w (causalLink h u) = sample a w h * sample a w u := by
  unfold sample
  refine Eq.trans ?_ (integral_posConvolution (sample_int ha w hh) (sample_int ha w hu)
    (ContinuousLinearMap.mul ℝ ℂ))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change wave a w t * (causalLink h u t : ℂ) =
    ∫ s in (0 : ℝ)..t, wave a w s * h s * (wave a w (t - s) * u (t - s))
  rw [link_eq h u ht.out.le, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [Complex.ofReal_mul, mul_mul_mul_comm (wave a w s), wave_mul, add_sub_cancel]

private theorem sample_cascade (ha : 0 ≤ a) (w : ℝ) (hh : IntegrableOn h (Ioi 0))
    (hu : IntegrableOn u (Ioi 0)) (n : ℕ) :
    IntegrableOn (linkCascade h u n) (Ioi 0) ∧
    sample a w (linkCascade h u n) = sample a w h ^ n * sample a w u := by
  induction n with
  | zero => simpa [linkCascade] using hu
  | succ n ih =>
    rw [linkCascade_succ, sample_link ha w hh ih.1, ih.2, pow_succ', mul_assoc]
    exact ⟨(integrable_posConvolution hh ih.1 (ContinuousLinearMap.mul ℝ ℝ)).integrableOn, rfl⟩

private theorem sample_pair (ha : 0 ≤ a) (w : ℝ) {x y : ℝ → ℝ}
    (hx : IntegrableOn x (Ioi 0)) (hy : IntegrableOn y (Ioi 0)) :
    sample a w x + sample a w y * Complex.I =
      ∫ t in Ioi (0 : ℝ), wave a w t * (x t + y t * Complex.I) := by
  rw [sample, sample, ← integral_mul_const, ← integral_add (sample_int ha w hx)
    ((sample_int ha w hy).mul_const _)]
  simp only [mul_add, mul_assoc]

private theorem pair_sq (x y : ℝ) :
    ‖(x : ℂ) + y * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, sq]

private theorem sample_pair_le (ha : 0 < a) (w d : ℝ) (hd : 0 ≤ d) {x y : ℝ → ℝ}
    (hx : IntegrableOn x (Ioi 0)) (hy : IntegrableOn y (Ioi 0))
    (hx₂ : MemLp x 2 (volume.restrict (Ioi 0))) (hy₂ : MemLp y 2 (volume.restrict (Ioi 0))) :
    2 * d * ‖sample a w x + sample a w y * Complex.I‖ ≤
      d ^ 2 * (∫ t in Ioi (0 : ℝ), Real.exp (-2 * a * t)) + (linkEnergy x + linkEnergy y) := by
  have hw := integrableOn_exp_mul_Ioi (a := -2 * a) (by linarith) 0
  have hxy : Integrable (fun t => x t ^ 2 + y t ^ 2) (volume.restrict (Ioi 0)) :=
    hx₂.integrable_sq.add hy₂.integrable_sq
  have hb : 0 ≤ 2 * d := by positivity
  rw [sample_pair ha.le w hx hy, linkEnergy, linkEnergy,
    ← integral_add hx₂.integrable_sq hy₂.integrable_sq, ← integral_const_mul,
    ← integral_add (Integrable.const_mul hw _) hxy,
    ← Real.norm_of_nonneg hb, ← norm_smul, ← integral_smul]
  apply norm_integral_le_of_norm_le
    ((Integrable.const_mul hw _).add hxy)
  filter_upwards with t
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_mul, wave_norm, Pi.add_apply, ← pair_sq,
    show -2 * a * t = -a * t + -a * t by ring, Real.exp_add]
  nlinarith only [two_mul_le_add_sq (d * Real.exp (-a * t)) ‖(x t : ℂ) + y t * Complex.I‖]

private def tone (p : ℂ → ℝ) (a w : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun t => p (wave a (-w) t))

private theorem tone_mem (ha : 0 < a) (w : ℝ) {p : ℂ → ℝ} (hc : Continuous p)
    (hp : ∀ z, |p z| ≤ ‖z‖) :
    (∀ t < 0, tone p a w t = 0) ∧ IntegrableOn (tone p a w) (Ioi 0) ∧
    MemLp (tone p a w) 2 (volume.restrict (Ioi 0)) := by
  have hc' : Continuous (fun t => p (wave a (-w) t)) := by unfold wave; fun_prop
  have hm : AEStronglyMeasurable (tone p a w) (volume.restrict (Ioi 0)) :=
    hc'.aestronglyMeasurable.indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖tone p a w t‖ ≤ Real.exp (-a * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [tone, indicator_of_mem ht, Real.norm_eq_abs, ← wave_norm a (-w)]
    exact hp _
  refine ⟨fun t ht => indicator_of_notMem (notMem_Ioi.mpr ht.le) _,
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) hm hb,
    (memLp_two_iff_integrable_sq_norm hm).mpr ?_⟩
  apply Integrable.mono' (integrableOn_exp_mul_Ioi (a := -2 * a) (by linarith) 0)
    (hm.norm.pow 2)
  filter_upwards [hb] with t ht
  change ‖‖tone p a w t‖ ^ 2‖ ≤ Real.exp (-2 * a * t)
  rw [Real.norm_of_nonneg (sq_nonneg _), show -2 * a * t = -a * t + -a * t by ring,
    Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

private theorem tones_combine (a w t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
    (tone Complex.re a w t : ℂ) + tone Complex.im a w t * Complex.I = wave a (-w) t := by
  simp only [tone, indicator_of_mem ht, Complex.re_add_im]

private theorem tones_sample (ha : 0 < a) (w : ℝ) :
    sample a w (tone Complex.re a w) + sample a w (tone Complex.im a w) * Complex.I =
      ↑(∫ t in Ioi (0 : ℝ), Real.exp (-2 * a * t)) := by
  rw [sample_pair ha.le w (tone_mem ha w Complex.continuous_re Complex.abs_re_le_norm).2.1
    (tone_mem ha w Complex.continuous_im Complex.abs_im_le_norm).2.1, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [tones_combine a w t ht, wave, neg_neg]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, ← Complex.exp_add,
    neg_mul w t, Complex.ofReal_neg, neg_mul _ Complex.I, neg_add_cancel, Complex.exp_zero, mul_one,
    show -a * t + -a * t = -2 * a * t by ring]

private theorem tones_energy (ha : 0 < a) (w : ℝ) :
    linkEnergy (tone Complex.re a w) + linkEnergy (tone Complex.im a w) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-2 * a * t) := by
  rw [linkEnergy, linkEnergy, ← integral_add
    (tone_mem ha w Complex.continuous_re Complex.abs_re_le_norm).2.2.integrable_sq
    (tone_mem ha w Complex.continuous_im Complex.abs_im_le_norm).2.2.integrable_sq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change tone Complex.re a w t ^ 2 + tone Complex.im a w t ^ 2 = _
  rw [← pair_sq, tones_combine a w t ht, wave_norm, sq, ← Real.exp_add,
    show -a * t + -a * t = -2 * a * t by ring]

private theorem sample_lower {n : ℕ} (hh : IntegrableOn h (Ioi 0))
    (hb : IsLinkL2Bound h n γ) (ha : 0 < a) (w : ℝ) :
    ‖sample a w h ^ n‖ ≤ γ := by
  let x := tone Complex.re a w
  let y := tone Complex.im a w
  let d := ‖sample a w h ^ n‖
  let m := ∫ t in Ioi (0 : ℝ), Real.exp (-2 * a * t)
  have hm : 0 < m := by
    unfold m
    rw [integral_exp_mul_Ioi (by linarith)]
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos _)) (by linarith)
  obtain ⟨hx₀, hx, hx₂⟩ := tone_mem ha w Complex.continuous_re Complex.abs_re_le_norm
  obtain ⟨hy₀, hy, hy₂⟩ := tone_mem ha w Complex.continuous_im Complex.abs_im_le_norm
  obtain ⟨hX, eX⟩ := sample_cascade ha.le w hh hx n
  obtain ⟨hY, eY⟩ := sample_cascade ha.le w hh hy n
  have est := sample_pair_le ha w d (norm_nonneg _) hX hY
    (linkCascade_l2 hh (linkResponse_le_l1 h) hx₂ n).1
    (linkCascade_l2 hh (linkResponse_le_l1 h) hy₂ n).1
  rw [eX, eY, mul_assoc (sample a w h ^ n), ← mul_add, tones_sample ha w, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hm.le] at est
  have hsum := add_le_add (hb.2 x hx₀ hx₂).2 (hb.2 y hy₀ hy₂).2
  rw [← mul_add, show linkEnergy x + linkEnergy y = m from tones_energy ha w] at hsum
  change 2 * d * (d * m) ≤ d ^ 2 * m +
    (linkEnergy (linkCascade h x n) + linkEnergy (linkCascade h y n)) at est
  have hs : d ^ 2 ≤ γ ^ 2 := le_of_mul_le_mul_right (by linarith only [est, hsum]) hm
  exact le_of_sq_le_sq hs hb.1

/-- Any uniform real-input energy gain dominates the response at each
frequency. The window width tends to infinity as the damping tends to zero. -/
theorem linkResponse_pow_le_l2_bound {n : ℕ} (hh : IntegrableOn h (Ioi 0))
    (hb : IsLinkL2Bound h n γ) (w : ℝ) : ‖linkResponse h w ^ n‖ ≤ γ :=
  le_of_tendsto ((sample_limit hh w).pow n).norm
    (eventually_mem_nhdsWithin.mono fun _ ha => sample_lower hh hb ha w)

/-- Exact induced norm, with the upper bound attained as a least bound. -/
theorem linkL2Gain_isLeast (hh : IntegrableOn h (Ioi 0)) (n : ℕ) :
    IsLeast {b | IsLinkL2Bound h n b} ((⨆ w, ‖linkResponse h w‖) ^ n) := by
  constructor
  · have hsup (w : ℝ) := le_ciSup (response_bdd h) w
    exact ⟨pow_nonneg ((norm_nonneg _).trans (hsup 0)) n,
      fun _ _ hu => linkCascade_l2 hh hsup hu n⟩
  · intro b hb
    rw [← cascade_frequency_gain]
    exact ciSup_le (linkResponse_pow_le_l2_bound hh hb)

theorem linkL2Gain_eq (hh : IntegrableOn h (Ioi 0)) (n : ℕ) :
    linkL2Gain h n = (⨆ w, ‖linkResponse h w‖) ^ n :=
  (linkL2Gain_isLeast hh n).csInf_eq

theorem linkL2Gain_tendsto_atTop (hh : IntegrableOn h (Ioi 0))
    {w : ℝ} (hw : 1 < ‖linkResponse h w‖) :
    Tendsto (linkL2Gain h) atTop atTop := by
  refine (cascade_frequency_gain_tendsto_atTop (response_bdd h) hw).congr fun n => ?_
  rw [cascade_frequency_gain, linkL2Gain_eq hh]

end Sharpness

section Peak

private theorem peak_step (hh : IntegrableOn h (Ioi 0)) (hT : 0 ≤ T) {M : ℝ}
    (hu : ∀ t ∈ Icc 0 T, |u t| ≤ M) :
    |causalLink h u T| ≤ (∫ t in Ioi (0 : ℝ), |h t|) * M := by
  have hm := (abs_nonneg _).trans (hu 0 (left_mem_Icc.mpr hT))
  rw [link_eq _ _ hT, intervalIntegral.integral_of_le hT, ← Real.norm_eq_abs, ← integral_mul_const]
  have hi : IntegrableOn (fun t => |h t| * M) (Ioi 0) := (Integrable.abs hh).mul_const _
  apply le_trans _ (setIntegral_mono_set hi (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) hm)
    (s := Ioc 0 T) (Eventually.of_forall fun _ ht => ht.1))
  apply norm_integral_le_of_norm_le (hi.mono_set Ioc_subset_Ioi_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hu _ ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1.le⟩)
    (abs_nonneg _)

theorem linkCascade_linf_string_stable (hh : IntegrableOn h (Ioi 0))
    (hb : (∫ t in Ioi (0 : ℝ), |h t|) ≤ 1)
    (hu : ∀ T ≥ 0, BddAbove ((fun t => |u t|) '' Icc 0 T)) :
    IsLInfStringStable (linkCascade h u) := by
  intro n T hT
  have h0 (t : ℝ) (ht : t ∈ Icc 0 T) : |u t| ≤ spacingErrorPeak u T :=
    le_csSup (hu T hT) ⟨t, ht, rfl⟩
  have hp := (abs_nonneg _).trans (h0 0 (left_mem_Icc.mpr hT))
  have hn : ∀ t ∈ Icc 0 T, |linkCascade h u n t| ≤ spacingErrorPeak u T := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro t ht
      rw [linkCascade_succ]
      exact (peak_step hh ht.1 fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩).trans
        (mul_le_of_le_one_left hp hb)
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact hn t ht

-- A continuous regularization of the sign of an L¹ approximation.
private def softSign (δ x : ℝ) : ℝ := x / (|x| + δ)

private theorem softSign_le {δ : ℝ} (hd : 0 < δ) (x : ℝ) : |softSign δ x| ≤ 1 := by
  rw [softSign, abs_div, abs_of_pos (show 0 < |x| + δ by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hd.le)

private theorem softSign_error {δ : ℝ} (hd : 0 < δ) (x y : ℝ) :
    |x| - x * softSign δ y ≤ 2 * ‖x - y‖ + δ := by
  have hy : |y| - y * softSign δ y ≤ δ := by
    unfold softSign
    rw [← mul_div_assoc, sub_le_comm, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs y, sq_nonneg δ]
  have ht : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x - y) y
  have hb : -((x - y) * softSign δ y) ≤ |x - y| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (softSign_le hd _)
  rw [Real.norm_eq_abs]
  linarith

private theorem sign_integral_le (hT : 0 < T) {δ : ℝ} (hd : 0 < δ)
    {g : ℝ → ℝ} (hg : Continuous g) (hh : IntegrableOn h (Ioc 0 T)) :
    (∫ t in Ioc 0 T, |h t|) - (∫ t in Ioc 0 T, h t * softSign δ (g t)) ≤
      2 * (∫ t in Ioc 0 T, ‖h t - g t‖) + T * δ := by
  have hc : Continuous (fun t => softSign δ (g t)) :=
    hg.div (hg.abs.add continuous_const) (fun t => (show 0 < |g t| + δ by positivity).ne')
  have hi : IntegrableOn (fun t => h t * softSign δ (g t)) (Ioc 0 T) := by
    apply Integrable.mono hh ((Integrable.aestronglyMeasurable hh).mul hc.aestronglyMeasurable)
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (softSign _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (softSign_le hd _)
  have he : IntegrableOn (fun t => ‖h t - g t‖) (Ioc 0 T) :=
    (Integrable.sub hh (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).norm
  have hδ : (∫ _ in Ioc 0 T, δ) = T * δ := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
  rw [← integral_sub (Integrable.abs hh) hi, ← hδ, ← integral_const_mul,
    ← integral_add (Integrable.const_mul he 2) (integrable_const δ)]
  exact integral_mono ((Integrable.abs hh).sub hi)
    ((Integrable.const_mul he 2).add (integrable_const δ)) (fun t => softSign_error hd _ _)

/-- The positive-time unit ball contains continuous causal inputs with peak
output arbitrarily close to the full absolute mass of the impulse response. -/
theorem causalLink_peak_approx (hh : IntegrableOn h (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℝ → ℝ) (T : ℝ), Continuous u ∧ HasCompactSupport u ∧ (∀ t ≤ 0, u t = 0) ∧
      (∀ t, |u t| ≤ 1) ∧ 0 < T ∧
      (∫ t in Ioi (0 : ℝ), |h t|) - ε < causalLink h u T := by
  obtain ⟨g, hs, he, hg, hi⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hh
    (show 0 < ε / 8 by positivity)
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport g) from hs).bddAbove
  have ht := intervalIntegral_tendsto_integral_Ioi 0 (Integrable.abs hh) tendsto_id
  obtain ⟨T, ht₀, htB, ht'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop B).and (ht.eventually
      (lt_mem_nhds (sub_lt_self _ (show 0 < ε / 2 by positivity)))))).exists
  let δ := ε / 4 / T
  have hd : 0 < δ := by unfold δ; positivity
  let u := fun s => softSign δ (g (T - s))
  have hc : Continuous (fun t => softSign δ (g t)) :=
    hg.div (hg.abs.add continuous_const) (fun t => (show 0 < |g t| + δ by positivity).ne')
  have hs' : HasCompactSupport (softSign δ ∘ g) := hs.comp_left (by simp [softSign])
  refine ⟨u, T, hc.comp (continuous_const.sub continuous_id),
    hs'.comp_homeomorph (Homeomorph.subLeft T), ?_,
    fun t => softSign_le hd _, ht₀, ?_⟩
  · intro s hst
    have hz : g (T - s) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      (htB.trans_le (show T ≤ T - s by linarith)).not_ge (hB hm)
    simp [u, hz, softSign]
  · have hem : (∫ t in Ioc 0 T, ‖h t - g t‖) ≤ ε / 8 :=
      (setIntegral_mono_set (μ := volume) (s := Ioc 0 T)
        (show IntegrableOn (fun t => ‖h t - g t‖) (Ioi 0) volume from
          (Integrable.sub hh hi).norm) (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ hmem => hmem.1)).trans he
    have hδ : T * δ = ε / 4 := mul_div_cancel₀ _ ht₀.ne'
    have hsign := sign_integral_le ht₀ hd hg (hh.mono_set Ioc_subset_Ioi_self)
    rw [link_eq h u ht₀.le, intervalIntegral.integral_of_le ht₀.le]
    simp only [u, sub_sub_cancel]
    simp only [id_eq, intervalIntegral.integral_of_le ht₀.le] at ht'
    linarith

/-- Essential bounds on the positive-time unit ball. The zero-state output
already vanishes on the negative half-line. -/
def IsLinkLInfBound (h : ℝ → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : ℝ → ℝ, AEStronglyMeasurable u volume →
    (∀ t < 0, u t = 0) → (∀ᵐ t, |u t| ≤ 1) →
    AEStronglyMeasurable (causalLink h u) volume ∧ ∀ᵐ t, |causalLink h u t| ≤ b

/-- Induced L∞ norm of one link. -/
def linkLInfGain (h : ℝ → ℝ) := sInf {b | IsLinkLInfBound h b}

private theorem essential_peak_le (hh : IntegrableOn h (Ioi 0))
    (hu : ∀ᵐ t, |u t| ≤ 1) (t : ℝ) :
    |causalLink h u t| ≤ ∫ s in Ioi (0 : ℝ), |h s| := by
  rw [causalLink, posConvolution_eq_convolution_indicator _ _ _ volume,
    convolution_mul, ← Real.norm_eq_abs, ← integral_indicator measurableSet_Ioi]
  apply norm_integral_le_of_norm_le
    (IntegrableOn.integrable_indicator (Integrable.abs hh) measurableSet_Ioi)
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae hu] with s hs
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hs₀ : s ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hs₀, indicator_of_mem hs₀]
    apply mul_le_of_le_one_right (abs_nonneg _)
    by_cases hts : t - s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hts]
      exact hs
    · simp [hts]
  · simp [hs₀]

theorem linkLInfGain_isLeast (hh : IntegrableOn h (Ioi 0)) :
    IsLeast {b | IsLinkLInfBound h b} (∫ t in Ioi (0 : ℝ), |h t|) := by
  constructor
  · refine ⟨integral_nonneg (fun _ => abs_nonneg _),
      fun _ hm _ hu => ⟨?_, ae_of_all _ (essential_peak_le hh hu)⟩⟩
    rw [causalLink, posConvolution_eq_convolution_indicator _ _ _ volume]
    exact (hh.integrable_indicator measurableSet_Ioi).aestronglyMeasurable.convolution _
      (hm.indicator measurableSet_Ioi)
  · intro b hb
    by_contra! hlt
    obtain ⟨u, T, hc, _, hz, hu, _, hgt⟩ := causalLink_peak_approx hh (sub_pos.mpr hlt)
    rw [sub_sub_cancel] at hgt
    have hb' := hb.2 u hc.aestronglyMeasurable (fun t ht => hz t ht.le) (ae_of_all _ hu)
    have hu' : (Ioi 0).indicator u = u := by
      funext t
      by_cases ht : 0 < t
      · simp [ht]
      · simp [ht, hz t (le_of_not_gt ht)]
    have hbu : BddAbove (range fun t => ‖u t‖) :=
      ⟨1, forall_mem_range.mpr fun t => by simpa using hu t⟩
    have hcont : Continuous (causalLink h u) := by
      rw [causalLink, posConvolution_eq_convolution_indicator _ _ _ volume, hu']
      exact hbu.continuous_convolution_right_of_integrable _
        (hh.integrable_indicator measurableSet_Ioi) hc
    have hd : Dense {t | |causalLink h u t| ≤ b} := volume.dense_of_ae hb'.2
    have hle : |causalLink h u T| ≤ b :=
      closure_minimal (Subset.refl _) (isClosed_le hcont.abs continuous_const) (hd T)
    exact hgt.not_ge ((le_abs_self _).trans hle)

theorem linkLInfGain_eq (hh : IntegrableOn h (Ioi 0)) :
    linkLInfGain h = ∫ t in Ioi (0 : ℝ), |h t| :=
  (linkLInfGain_isLeast hh).csInf_eq

private theorem peak_witness (hh : IntegrableOn h (Ioi 0))
    (hlt : 1 < ∫ t in Ioi (0 : ℝ), |h t|) :
    ∃ u : ℝ → ℝ, Continuous u ∧ HasCompactSupport u ∧ (∀ t ≤ 0, u t = 0) ∧
      ¬ IsLInfStringStable (linkCascade h u) := by
  obtain ⟨u, T, hc, hcs, hz, hu, ht, hgt⟩ := causalLink_peak_approx hh (sub_pos.mpr hlt)
  refine ⟨u, hc, hcs, hz, ?_⟩
  intro hs
  rw [sub_sub_cancel] at hgt
  have hp : spacingErrorPeak u T ≤ 1 := by
    apply csSup_le ((nonempty_Icc.mpr ht.le).image _)
    rintro _ ⟨t, _, rfl⟩
    exact hu t
  have hle : spacingErrorPeak (causalLink h u) T ≤ 1 :=
    (hs 1 T ht.le).trans hp
  have hb : BddAbove ((fun t => |causalLink h u t|) '' Icc 0 T) := by
    refine ⟨∫ t in Ioi (0 : ℝ), |h t|, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact essential_peak_le hh (ae_of_all _ hu) t
  exact hgt.not_ge ((le_abs_self _).trans
    ((le_csSup hb ⟨T, right_mem_Icc.mpr ht.le, rfl⟩).trans hle))

/-- Universal peak string stability can already be characterized by testing
continuous leaders. The necessity proof only needs the first follower. -/
theorem linkCascade_linf_iff (hh : IntegrableOn h (Ioi 0)) :
    (∀ u : ℝ → ℝ, ContinuousOn u (Ici 0) → IsLInfStringStable (linkCascade h u)) ↔
      (∫ t in Ioi (0 : ℝ), |h t|) ≤ 1 := by
  constructor
  · intro hs
    by_contra! hlt
    obtain ⟨u, hc, _, _, hn⟩ := peak_witness hh hlt
    exact hn (hs u hc.continuousOn)
  · exact fun hb _ hu => linkCascade_linf_string_stable hh hb fun _ _ =>
      isCompact_Icc.bddAbove_image (hu.abs.mono Icc_subset_Ici_self)

theorem linkResponse_unit_of_l1 (hb : (∫ t in Ioi (0 : ℝ), |h t|) ≤ 1) (w : ℝ) :
    ‖linkResponse h w‖ ≤ 1 := (linkResponse_le_l1 h w).trans hb

end Peak

section Butterworth

open scoped Real
open Complex (I)

/-- Unit natural frequency and damping ratio 1/√2. -/
def butterworthImpulse : ℝ → ℝ :=
  (Ioi 0).indicator (fun t =>
    Real.sqrt 2 * Real.exp (-t / Real.sqrt 2) * Real.sin (t / Real.sqrt 2))

private theorem butterworth_at {t : ℝ} (ht : 0 < t) :
    butterworthImpulse t =
      Real.sqrt 2 * Real.exp (-t / Real.sqrt 2) * Real.sin (t / Real.sqrt 2) :=
  indicator_of_mem (mem_Ioi.mpr ht) _

theorem butterworth_integrable : IntegrableOn butterworthImpulse (Ioi 0) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hi := integrableOn_exp_mul_Ioi (a := -(1 / Real.sqrt 2)) (neg_lt_zero.mpr (by positivity)) 0
  have hc : Continuous (fun t : ℝ =>
      Real.sqrt 2 * Real.exp (-t / Real.sqrt 2) * Real.sin (t / Real.sqrt 2)) := by fun_prop
  refine Integrable.mono' (Integrable.const_mul hi (Real.sqrt 2))
    (hc.aestronglyMeasurable.indicator measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖butterworthImpulse t‖ ≤ Real.sqrt 2 * Real.exp (-(1 / Real.sqrt 2) * t)
  rw [butterworth_at ht, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos hs (Real.exp_pos _)),
    show -(1 / Real.sqrt 2) * t = -t / Real.sqrt 2 by ring]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private def pole (a w : ℝ) : ℂ := -↑a + ↑w * I

private theorem pole_re {a : ℝ} (ha : 0 < a) (w : ℝ) : (pole a w).re < 0 := by
  simpa [pole] using ha

private theorem pole_ne {a : ℝ} (ha : 0 < a) (w : ℝ) : pole a w ≠ 0 := by
  intro he
  have hl := pole_re ha w
  rw [he, Complex.zero_re] at hl
  exact lt_irrefl _ hl

private theorem butterworth_modes (a w t : ℝ) :
    Complex.exp (↑(-w * t) * I) * ↑(2 * a * Real.exp (-a * t) * Real.sin (a * t)) =
      ↑a * I * (Complex.exp (pole a (-w - a) * t) - Complex.exp (pole a (-w + a) * t)) := by
  have e₁ : pole a (-w - a) * t =
      ↑(-w * t) * I + ↑(-a * t) + -↑(a * t) * I := by
    unfold pole
    push_cast
    ring
  have e₂ : pole a (-w + a) * t =
      ↑(-w * t) * I + ↑(-a * t) + ↑(a * t) * I := by
    unfold pole
    push_cast
    ring
  rw [e₁, e₂, Complex.exp_add, Complex.exp_add (_ + _), Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_sin]
  linear_combination
    (Complex.exp (↑(-w) * ↑t * I) * ↑a * Complex.exp (↑(-a) * ↑t)) *
      Complex.two_sin (↑a * ↑t)

private theorem butterworth_fraction {a : ℝ} (ha : 0 < a) (ha₂ : 2 * a ^ 2 = 1) (w : ℝ) :
    ↑a * I * (-1 / pole a (-w - a) - -1 / pole a (-w + a)) =
      1 / ((1 - (w : ℂ) ^ 2) + (2 * ↑a * ↑w) * I) := by
  have hsq : 2 * (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha₂
  have hprod : pole a (-w - a) * pole a (-w + a) =
      (1 - (w : ℂ) ^ 2) + (2 * ↑a * ↑w) * I := by
    unfold pole
    push_cast
    linear_combination hsq + ((w : ℂ) ^ 2 - (a : ℂ) ^ 2) * Complex.I_sq
  rw [← hprod]
  have h₁ := pole_ne ha (-w - a)
  have h₂ := pole_ne ha (-w + a)
  field_simp
  unfold pole
  push_cast
  linear_combination hsq - 2 * (a : ℂ) ^ 2 * Complex.I_sq

private theorem butterworth_parameters :
    2 * (1 / Real.sqrt 2) = Real.sqrt 2 ∧ 2 * (1 / Real.sqrt 2) ^ 2 = 1 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor <;> field_simp <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem butterworth_response (w : ℝ) :
    linkResponse butterworthImpulse w =
      1 / ((1 - (w : ℂ) ^ 2) + ↑(Real.sqrt 2) * ↑w * I) := by
  let a := 1 / Real.sqrt 2
  have ha : 0 < a := by unfold a; positivity
  have hp : 2 * a = Real.sqrt 2 := butterworth_parameters.1
  have hq : 2 * (a : ℂ) = ↑(Real.sqrt 2) := by exact_mod_cast hp
  rw [← hq, ← butterworth_fraction ha butterworth_parameters.2]
  have h₁ := pole_re ha (-w - a)
  have h₂ := pole_re ha (-w + a)
  calc
    _ = ∫ t in Ioi (0 : ℝ), ↑a * I *
        (Complex.exp (pole a (-w - a) * t) - Complex.exp (pole a (-w + a) * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [butterworth_at (mem_Ioi.mp ht), ← butterworth_modes, hp,
        show -a * t = -t / Real.sqrt 2 by unfold a; ring,
        show a * t = t / Real.sqrt 2 by unfold a; ring]
    _ = _ := by
      rw [integral_const_mul, integral_sub (integrableOn_exp_mul_complex_Ioi h₁ 0)
        (integrableOn_exp_mul_complex_Ioi h₂ 0), integral_exp_mul_complex_Ioi h₁,
        integral_exp_mul_complex_Ioi h₂]
      simp

theorem butterworth_response_sq (w : ℝ) :
    ‖linkResponse butterworthImpulse w‖ ^ 2 = 1 / (1 + w ^ 4) := by
  rw [butterworth_response, Complex.sq_norm, Complex.normSq_div, Complex.normSq_one]
  have he : (1 - (w : ℂ) ^ 2) + ↑(Real.sqrt 2) * ↑w * I =
      (⟨1 - w ^ 2, Real.sqrt 2 * w⟩ : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul]
    exact Complex.re_add_im ⟨1 - w ^ 2, Real.sqrt 2 * w⟩
  rw [he, Complex.normSq_mk, ← sq, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem butterworth_response_le_one (w : ℝ) : ‖linkResponse butterworthImpulse w‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [butterworth_response_sq, one_pow]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

theorem butterworth_response_sup : (⨆ w, ‖linkResponse butterworthImpulse w‖) = 1 := by
  apply le_antisymm (ciSup_le butterworth_response_le_one)
  have he : ‖linkResponse butterworthImpulse 0‖ = 1 := by simp [butterworth_response]
  exact he.ge.trans (le_ciSup (response_bdd _) 0)

theorem butterworth_negative {t : ℝ} (ht : t ∈ Ioo (π * Real.sqrt 2) (2 * π * Real.sqrt 2)) :
    butterworthImpulse t < 0 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hl := (lt_div_iff₀ hs).mpr ht.1
  have hr := (div_lt_iff₀ hs).mpr ht.2
  have hn := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (show t / Real.sqrt 2 - π < π by
    linarith)
  rw [Real.sin_sub_pi] at hn
  rw [butterworth_at ((by positivity : 0 < π * Real.sqrt 2).trans ht.1)]
  exact mul_neg_of_pos_of_neg (by positivity) (neg_pos.mp hn)

private theorem butterworth_mass : (∫ t in Ioi (0 : ℝ), butterworthImpulse t) = 1 := by
  apply Complex.ofReal_injective
  simpa [linkResponse, integral_complex_ofReal] using butterworth_response 0

private theorem butterworth_shift {t : ℝ} (ht : 0 < t) :
    butterworthImpulse (t + π * Real.sqrt 2) = -Real.exp (-π) * butterworthImpulse t := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [butterworth_at (by positivity), butterworth_at ht, neg_add, add_div, add_div,
    ← neg_mul π, mul_div_cancel_right₀ _ hs.ne', mul_div_cancel_right₀ _ hs.ne',
    Real.exp_add, Real.sin_add_pi]
  ring

private theorem shift_tail (f : ℝ → ℝ) (b : ℝ) :
    (∫ t in Ioi b, f t) = ∫ t in Ioi (0 : ℝ), f (t + b) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi b).indicator f) b]
  congr 1
  funext t
  simp [indicator]

/-- Successive half-periods have alternating signs and mass ratio exp(-π). -/
theorem butterworth_l1 :
    (∫ t in Ioi (0 : ℝ), |butterworthImpulse t|) =
      (1 + Real.exp (-π)) / (1 - Real.exp (-π)) := by
  let b := π * Real.sqrt 2
  have hb : 0 < b := by unfold b; positivity
  have hh := butterworth_integrable
  have ha : IntegrableOn (fun t => |butterworthImpulse t|) (Ioi 0) := Integrable.abs hh
  have hf : (∫ t in (0 : ℝ)..b, |butterworthImpulse t|) =
      ∫ t in (0 : ℝ)..b, butterworthImpulse t := by
    rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact abs_of_nonneg (by
      rw [butterworth_at ht.1]
      exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg ht.1.le (by positivity)) ((div_le_iff₀ (by positivity)).mpr ht.2)))
  have ht : (∫ t in Ioi b, butterworthImpulse t) = -Real.exp (-π) := by
    rw [shift_tail]
    calc
      _ = ∫ t in Ioi (0 : ℝ), -Real.exp (-π) * butterworthImpulse t :=
        setIntegral_congr_fun measurableSet_Ioi (fun _ h => butterworth_shift h)
      _ = _ := by rw [integral_const_mul, butterworth_mass, mul_one]
  have ht' : (∫ t in Ioi b, |butterworthImpulse t|) =
      Real.exp (-π) * ∫ t in Ioi (0 : ℝ), |butterworthImpulse t| := by
    rw [shift_tail, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [b, butterworth_shift (mem_Ioi.mp ht), abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
  rw [← intervalIntegral.integral_Ioi_sub_Ioi ha hb.le,
    ← intervalIntegral.integral_Ioi_sub_Ioi hh hb.le, ht', ht, butterworth_mass] at hf
  have he : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  apply (eq_div_iff (sub_pos.mpr he).ne').mpr
  linarith

theorem butterworth_l1_gt_one : 1 < ∫ t in Ioi (0 : ℝ), |butterworthImpulse t| := by
  rw [butterworth_l1]
  have he : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  exact (one_lt_div (sub_pos.mpr he)).mpr (by linarith [Real.exp_pos (-π)])

/-- The normalized Butterworth link is energy string stable. A continuous
compactly supported causal leader nevertheless violates peak string stability. -/
theorem butterworth_string_counterexample :
    (∀ u : ℝ → ℝ, (∀ T : ℝ, MemLp u 2 (volume.restrict (Ioc 0 T))) →
      IsL2StringStable (linkCascade butterworthImpulse u)) ∧
    ∃ u : ℝ → ℝ, Continuous u ∧ HasCompactSupport u ∧ (∀ t ≤ 0, u t = 0) ∧
      MemLp u 2 (volume.restrict (Ioi 0)) ∧
      IsL2StringStable (linkCascade butterworthImpulse u) ∧
      ¬ IsLInfStringStable (linkCascade butterworthImpulse u) := by
  have hstable := fun (u : ℝ → ℝ) =>
    linkCascade_l2_string_stable (u := u) butterworth_integrable butterworth_response_le_one
  obtain ⟨u, hc, hs, hz, hn⟩ := peak_witness butterworth_integrable butterworth_l1_gt_one
  have hu : MemLp u 2 := hc.memLp_of_hasCompactSupport hs
  exact ⟨hstable, u, hc, hs, hz, hu.restrict _, hstable u (fun _ => hu.restrict _), hn⟩

end Butterworth

end
end ControlPaperLib.Applications
