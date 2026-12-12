import ControlPaperLib.Composition.L2GainHJI
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # String stability of predecessor-following platoons

The time-domain bounds compare every follower with the leader on every finite
horizon. The frequency-domain results concern steady-state phasors for the
specified transfer functions. The DC gain is one even with time headway.

References: Swaroop and Hedrick (1996), Ploeg et al. (2014).
-/

set_option autoImplicit false

namespace ControlPaperLib.Applications

open ControlPaperLib.Composition Filter Set

noncomputable section

section Energy

/-- Scalar spacing error as a one-dimensional port for the energy-gain API. -/
def spacingErrorPort (u : ℝ → ℝ) (t : ℝ) (_ : Fin 1) : ℝ := u t

/-- Unit-bound string stability on finite horizons. As in `HasFiniteL2Gain`,
local square integrability is a separate signal regularity condition. -/
def IsL2StringStable (e : ℕ → ℝ → ℝ) : Prop :=
  ∀ (i : ℕ) (T : ℝ), 0 ≤ T →
    (∫ t in (0 : ℝ)..T, e i t ^ 2) ≤ ∫ t in (0 : ℝ)..T, e 0 t ^ 2

variable {e : ℕ → ℝ → ℝ} {γ : ℝ}

/-- Each stage contributes a factor of γ² to the energy, giving geometric
attenuation for 0 ≤ γ < 1. The estimate also applies to amplifying stages. -/
theorem l2_geometric_attenuation
    (hg : ∀ i, HasFiniteL2Gain γ 0 (spacingErrorPort (e i)) (spacingErrorPort (e (i + 1))))
    (i : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, e i t ^ 2) ≤ γ ^ (2 * i) * ∫ t in (0 : ℝ)..T, e 0 t ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step : (∫ t in (0 : ℝ)..T, e (i + 1) t ^ 2) ≤
        γ ^ 2 * ∫ t in (0 : ℝ)..T, e i t ^ 2 := by
      simpa only [dotProduct, Fin.sum_univ_one, spacingErrorPort, sq, add_zero] using hg i T hT
    rw [Nat.mul_succ, pow_add, mul_comm _ (γ ^ 2), mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg γ))

theorem l2_string_stability_of_unit_gain (hγ : 0 ≤ γ) (hunit : γ ≤ 1)
    (hg : ∀ i, HasFiniteL2Gain γ 0 (spacingErrorPort (e i)) (spacingErrorPort (e (i + 1)))) :
    IsL2StringStable e := by
  intro i T hT
  exact (l2_geometric_attenuation hg i T hT).trans (mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg (e 0 t)) (pow_le_one₀ hγ hunit))

end Energy

section Peak

/-- Supremum of the absolute spacing error on the closed time interval. -/
def spacingErrorPeak (u : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t => |u t|) '' Icc 0 T)

/-- No follower exceeds the leader's peak on any forward time interval. -/
def IsLInfStringStable (e : ℕ → ℝ → ℝ) : Prop :=
  ∀ (i : ℕ) (T : ℝ), 0 ≤ T → spacingErrorPeak (e i) T ≤ spacingErrorPeak (e 0) T

/-- Zero-state lag τ y' + y = u with a right derivative at zero. -/
def IsFirstOrderLag (τ : ℝ) (u y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ ∀ t ≥ 0, HasDerivWithinAt y ((u t - y t) / τ) (Ici 0) t

variable {τ T M : ℝ} {u y : ℝ → ℝ}

/-- With input bounded above by M, the integrating factor makes
exp(t/τ) (y(t) - M) nonincreasing. -/
private theorem lag_upper_bound (hτ : 0 < τ) (hlag : IsFirstOrderLag τ u y)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hu : ∀ s ∈ Icc 0 T, u s ≤ M) : y T ≤ M := by
  let F (s : ℝ) := Real.exp (s / τ) * (y s - M)
  let d (s : ℝ) := Real.exp (s / τ) * ((u s - M) / τ)
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt F (d s) (Ici 0) s := by
    have he := (((hasDerivAt_id' s).hasDerivWithinAt (s := Ici 0)).div_const τ).exp
    have hp := he.fun_mul ((hlag.2 s hs.1).sub_const M)
    convert hp using 1
    unfold d
    ring
  have ha : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (f' := d)
    · exact fun s hs => ((hd s hs).mono Icc_subset_Ici_self).continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).mono
        (interior_subset.trans Icc_subset_Ici_self)
    · exact fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu s (interior_subset hs))) hτ.le)
  have h0 : F 0 ≤ 0 := by simpa [F, hlag.1] using hM
  have h := (ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT).trans h0
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos _))

private theorem lag_abs_bound (hτ : 0 < τ) (hlag : IsFirstOrderLag τ u y)
    (hT : 0 ≤ T) (hu : ∀ s ∈ Icc 0 T, |u s| ≤ M) : |y T| ≤ M := by
  have hM := (abs_nonneg _).trans (hu 0 (left_mem_Icc.mpr hT))
  have hneg : IsFirstOrderLag τ (fun s => -u s) (fun s => -y s) := by
    refine ⟨by simp [hlag.1], fun s hs => ?_⟩
    convert (hlag.2 s hs).fun_neg using 1
    ring
  have hl : -y T ≤ M := lag_upper_bound (y := fun s => -y s) hτ hneg hT hM
    (fun s hs => (neg_le_abs _).trans (hu s hs))
  exact abs_le.mpr ⟨neg_le.mp hl,
    lag_upper_bound hτ hlag hT hM (fun s hs => (le_abs_self _).trans (hu s hs))⟩

/-- Single-stage peak bound for the lag with unit-mass exponential impulse response. -/
theorem first_order_lag_le_peak (hτ : 0 < τ) (hlag : IsFirstOrderLag τ u y)
    (hu : ContinuousOn u (Ici 0)) (T : ℝ) (hT : 0 ≤ T) :
    |y T| ≤ spacingErrorPeak u T :=
  lag_abs_bound hτ hlag hT fun s hs =>
    le_csSup (isCompact_Icc.bddAbove_image (hu.abs.mono Icc_subset_Ici_self)) ⟨s, hs, rfl⟩

/-- Cascading zero-state first-order lags preserves the peak bound for all lengths. -/
theorem linf_string_stability_of_first_order_lag {e : ℕ → ℝ → ℝ} (hτ : 0 < τ)
    (h0 : ContinuousOn (e 0) (Ici 0)) (hlag : ∀ i, IsFirstOrderLag τ (e i) (e (i + 1))) :
    IsLInfStringStable e := by
  intro i T hT
  have hb : ∀ s ∈ Icc 0 T, |e i s| ≤ spacingErrorPeak (e 0) T := by
    induction i with
    | zero =>
      exact fun s hs =>
        le_csSup (isCompact_Icc.bddAbove_image (h0.abs.mono Icc_subset_Ici_self)) ⟨s, hs, rfl⟩
    | succ i ih =>
      exact fun s hs => lag_abs_bound hτ (hlag i) hs.1
        (fun r hr => ih r ⟨hr.1, hr.2.trans hs.2⟩)
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨s, hs, rfl⟩
  exact hb s hs

end Peak

section Frequency

/-- The frequency response of i identical links has peak magnitude
equal to the i-th power of the one-link peak. -/
theorem cascade_frequency_gain (G : ℝ → ℂ) (i : ℕ) :
    (⨆ ω, ‖G ω ^ i‖) = (⨆ ω, ‖G ω‖) ^ i := by
  simp only [norm_pow, Real.iSup_pow (fun ω => norm_nonneg (G ω)) i]

/-- Any amplifying frequency forces unbounded growth of the cascade peak. -/
theorem cascade_frequency_gain_tendsto_atTop {G : ℝ → ℂ}
    (hb : BddAbove (range fun ω => ‖G ω‖)) {ω : ℝ} (hg : 1 < ‖G ω‖) :
    Tendsto (fun i : ℕ => ⨆ w, ‖G w ^ i‖) atTop atTop := by
  simp only [cascade_frequency_gain]
  exact tendsto_pow_atTop_atTop_of_one_lt (hg.trans_le (le_ciSup hb ω))

/-- PD predecessor-following transfer function at jω for the control law
`u_i = kp (Δx_i - h v_i) + kd Δv_i`, where the derivative acts on the relative
velocity `Δv_i`. The parameter `h` is the time headway (`h = 0` is constant spacing). -/
def platoonTransfer (kp kd h ω : ℝ) : ℂ :=
  (⟨kp, kd * ω⟩ : ℂ) / ⟨kp - ω ^ 2, ω * (kd + h * kp)⟩

theorem platoonTransfer_norm_sq (kp kd h ω : ℝ) :
    ‖platoonTransfer kp kd h ω‖ ^ 2 =
      (kp ^ 2 + kd ^ 2 * ω ^ 2) / ((kp - ω ^ 2) ^ 2 + ω ^ 2 * (kd + h * kp) ^ 2) := by
  rw [platoonTransfer, Complex.sq_norm, Complex.normSq_div, Complex.normSq_mk,
    Complex.normSq_mk]
  ring

theorem constant_spacing_norm_sq (kp kd ω : ℝ) :
    ‖platoonTransfer kp kd 0 ω‖ ^ 2 =
      (kp ^ 2 + kd ^ 2 * ω ^ 2) / ((kp - ω ^ 2) ^ 2 + kd ^ 2 * ω ^ 2) := by
  rw [platoonTransfer_norm_sq, zero_mul, add_zero, mul_comm (ω ^ 2)]

variable {kp kd h : ℝ}

theorem constant_spacing_resonant_gain (hp : 0 < kp) (hd : 0 < kd) :
    ‖platoonTransfer kp kd 0 (Real.sqrt kp)‖ ^ 2 = 1 + kp / kd ^ 2 := by
  rw [constant_spacing_norm_sq, Real.sq_sqrt hp.le, sub_self, zero_pow (by decide), zero_add]
  field_simp
  ring

theorem constant_spacing_string_instability (hp : 0 < kp) (hd : 0 < kd) :
    ∃ ω : ℝ, 0 < ω ∧ 1 < ‖platoonTransfer kp kd 0 ω‖ ^ 2 := by
  refine ⟨Real.sqrt kp, Real.sqrt_pos.mpr hp, ?_⟩
  rw [constant_spacing_resonant_gain hp hd]
  exact lt_add_of_pos_right _ (by positivity)

/-- Steady-state amplitude at the natural frequency for a unit input sinusoid. -/
theorem constant_spacing_amplification (hp : 0 < kp) (hd : 0 < kd) :
    Tendsto (fun i : ℕ => ‖platoonTransfer kp kd 0 (Real.sqrt kp)‖ ^ i) atTop atTop := by
  apply tendsto_pow_atTop_atTop_of_one_lt
  by_contra! hle
  have hsq := pow_le_one₀ (n := 2) (norm_nonneg _) hle
  rw [constant_spacing_resonant_gain hp hd] at hsq
  exact (lt_add_of_pos_right 1 (show 0 < kp / kd ^ 2 by positivity)).not_ge hsq

private theorem headway_gap (kp kd h ω : ℝ) :
    (kp - ω ^ 2) ^ 2 + ω ^ 2 * (kd + h * kp) ^ 2 =
      kp ^ 2 + kd ^ 2 * ω ^ 2 + ω ^ 2 * (ω ^ 2 + kp * (h ^ 2 * kp + 2 * h * kd - 2)) := by
  ring

/-- Under positive headway and the headway inequality, all nonzero frequencies
are strictly attenuated (and `kd + h * kp > 0` ensures closed-loop Hurwitz stability). -/
theorem time_headway_strict_at_nonzero (hp : 0 < kp) (hh : 0 < h)
    (hc : 2 ≤ h ^ 2 * kp + 2 * h * kd) {ω : ℝ} (hω : ω ≠ 0) :
    ‖platoonTransfer kp kd h ω‖ ^ 2 < 1 := by
  have _ : 0 < h := hh
  rw [platoonTransfer_norm_sq, headway_gap]
  have hdiff := sub_nonneg.mpr hc
  have hgap : 0 < ω ^ 2 * (ω ^ 2 + kp * (h ^ 2 * kp + 2 * h * kd - 2)) := by positivity
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hgap)

/-- Under positive headway `h > 0`, the headway inequality guarantees Hurwitz
stability and unit gain or better at every frequency. -/
theorem time_headway_string_stability (hp : 0 < kp) (hh : 0 < h)
    (hc : 2 ≤ h ^ 2 * kp + 2 * h * kd) (ω : ℝ) :
    ‖platoonTransfer kp kd h ω‖ ^ 2 ≤ 1 := by
  by_cases hω : ω = 0
  · simp [platoonTransfer_norm_sq, hω, hp.ne']
  · exact (time_headway_strict_at_nonzero hp hh hc hω).le

end Frequency

end
end ControlPaperLib.Applications
