import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.DigitalImplementation.Assumptions

set_option autoImplicit false

namespace Papers.SampledDataCBF

open Set ControlPaperLib.DigitalImplementation

/-- Each closed sampling interval uses its own held input at both endpoints. -/
def IsZOHSolution {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : SamplingSpec) (f : E → U → E) (x : ℝ → E) (k : E → U) (x₀ : E) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
    ∀ n : ℕ,
      let tₙ := (n : ℝ) * s.period
      let I := Icc tₙ (((n : ℝ) + 1) * s.period)
      ∀ t ∈ I, HasDerivWithinAt x (f (x t) (k (x tₙ))) I t

/-- Before the delayed switch the actuator uses the preceding sample, including
the history at minus one period in the first interval. A zero-length subinterval
imposes only a derivative within a singleton. -/
def IsDelayedSaturatedZOHSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : DigitalImplementationAssumptions) (f : E → ℝ → E) (x y : ℝ → E)
    (k : E → ℝ) (x₀ : E) : Prop :=
  SingleStepDelay a ∧ x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
    ∀ n : ℕ,
      let T := a.sampling.period
      let tₙ := (n : ℝ) * T
      let ts := tₙ + a.actuationDelay.delay
      let before := Icc tₙ ts
      let after := Icc ts (((n : ℝ) + 1) * T)
      let held := fun q => clampSat a.saturation (k (y q))
      (∀ t ∈ before, HasDerivWithinAt x (f (x t) (held (tₙ - T))) before t) ∧
      (∀ t ∈ after, HasDerivWithinAt x (f (x t) (held tₙ)) after t)

/-- The sampled Lie derivative pays for its maximal decrease over one hold. -/
def sampledDataCBF_zoh_interSample_invariance : Prop :=
  ∀ (E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : SamplingSpec) (f : E → U → E) (h : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (k : E → U) (x : ℝ → E) (x₀ : E) (γ L M : ℝ),
    let dh := fun z u => D z (f z u)
    (∀ z, HasFDerivAt h (D z) z) →
    IsZOHSolution s f x k x₀ → 0 ≤ h x₀ →
    0 < γ → γ * s.period ≤ 1 → 0 ≤ L → 0 ≤ M →
    (∀ z w u, |dh z u - dh w u| ≤ L * ‖z - w‖) →
    (∀ t ≥ 0, ‖f (x t) (zohSampledFeedback s x k t)‖ ≤ M) →
    (∀ n : ℕ, let z := x ((n : ℝ) * s.period)
              L * M * s.period ≤ dh z (k z) + γ * h z) →
    ∀ t ≥ 0, 0 ≤ h (x t)

/-- The sampled residual pays for the age of the applied sample and its
measurement error. Evaluating the nominal residual after saturation accounts
for clipping even when the ideal feedback exceeds the actuator bounds. -/
def sampledDataCBF_digital_assumptions_invariance : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : DigitalImplementationAssumptions) (f : E → ℝ → E)
    (h : E → ℝ) (D : E → E →L[ℝ] ℝ) (k : E → ℝ) (x y : ℝ → E)
    (x₀ : E) (γ Lx Lu K M : ℝ),
    let T := a.sampling.period
    let d := a.actuationDelay.delay
    let ε := a.measurement.maxError
    let residual := fun z u => D z (f z u) + γ * h z
    (∀ z, HasFDerivAt h (D z) z) →
    IsDelayedSaturatedZOHSolution a f x y k x₀ → 0 ≤ h x₀ →
    IsBoundedMeasurement a.measurement x y →
    (0 < d → ‖y (-T) - x₀‖ ≤ ε) →
    0 < γ → 0 ≤ Lx → 0 ≤ Lu → 0 ≤ K → 0 ≤ M →
    (∀ z w, |k z - k w| ≤ K * ‖z - w‖) →
    (∀ z w u, IsWithinSaturation a.saturation u →
      |residual z u - residual w u| ≤ Lx * ‖z - w‖) →
    (∀ z u v, IsWithinSaturation a.saturation u → IsWithinSaturation a.saturation v →
      |residual z u - residual z v| ≤ Lu * |u - v|) →
    (∀ t ≥ 0, ‖f (x t) (zohDelayedSaturatedControl a y k t)‖ ≤ M) →
    (∀ n : ℕ, let z := x ((n : ℝ) * T)
              Lx * M * (T + d) + Lu * K * ε ≤ residual z (clampSat a.saturation (k z))) →
    ∀ t ≥ 0, 0 ≤ h (x t)

/-- The first hold reaches the boundary exactly at log 2 and crosses it
before the actuator updates for every longer period. -/
def sampledDataCBF_critical_period_violation : Prop :=
  let f : ℝ → ℝ → ℝ := fun z u => z + u
  let h : ℝ → ℝ := fun z => 1 - z
  let k : ℝ → ℝ := fun z => 1 - 2 * z
  let dh : ℝ → ℝ → ℝ := fun z u => -f z u
  (∀ z, dh z (k z) + h z = 0) ∧ 0 < h 0 ∧ 0 < Real.log 2 ∧
    ∀ s : SamplingSpec, Real.log 2 < s.period →
      ∃ x : ℝ → ℝ, IsZOHSolution s f x k 0 ∧
        (∀ t ∈ Icc 0 s.period, x t = Real.exp t - 1) ∧
        h (x (Real.log 2)) = 0 ∧
        ∃ t ∈ Ioo 0 s.period, h (x t) < 0

end Papers.SampledDataCBF
