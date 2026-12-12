import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.DigitalImplementation.EventAndQuantization

set_option autoImplicit false

namespace Papers.EventTriggeredControl

open Set ControlPaperLib.DigitalImplementation
open scoped Topology

/-- A positive relative error at each event gives a common lower bound on all gaps. -/
def etc_uniform_miet_and_zeno_exclusion : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : EventTriggerSchedule) (f : E → E → E) (x : ℝ → E) (L σ : ℝ),
    0 < L → 0 < σ →
    (∀ z e, ‖f z e‖ ≤ L * (‖z‖ + ‖e‖)) →
    ContinuousOn x (Ici 0) →
    (∀ k : ℕ, x (s.time k) ≠ 0) →
    (∀ k : ℕ, let I := Icc (s.time k) (s.time (k + 1))
              ∀ t ∈ I, HasDerivWithinAt x (f (x t) (x (s.time k) - x t)) I t) →
    (∀ k : ℕ, σ * ‖x (s.time (k + 1))‖ ≤ ‖x (s.time k) - x (s.time (k + 1))‖) →
    let τ := Real.log (1 + 2 * σ / (1 + σ)) / (2 * L)
    s.HasUniformMIET τ ∧ s.IsZenoFree

/-- A quadratic dissipation inequality controls the state between events as well as at updates. -/
def etc_inter_event_exponential_and_iss_stability : Prop :=
  ∀ (E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
    (s : EventTriggerSchedule) (f : E → E → U → E) (x : ℝ → E) (w : ℝ → U)
    (V : E → ℝ) (DV : E → E →L[ℝ] ℝ) (α₁ α₂ c γe γw θ δ W : ℝ),
    s.IsZenoFree → ContinuousOn x (Ici 0) →
    0 < α₁ → 0 < α₂ → 0 < c → 0 ≤ γe → 0 ≤ γw → 0 ≤ θ → θ < 1 → 0 ≤ δ → 0 ≤ W →
    Continuous DV → (∀ z, HasFDerivAt V (DV z) z) →
    (∀ z, α₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ α₂ * ‖z‖ ^ 2) →
    (∀ z e u, DV z (f z e u) ≤ -c * ‖z‖ ^ 2 + γe * ‖e‖ ^ 2 + γw * ‖u‖ ^ 2) →
    (∀ t ≥ 0, ‖w t‖ ≤ W) →
    (∀ k : ℕ, let I := Icc (s.time k) (s.time (k + 1))
              ∀ t ∈ I, let e := x (s.time k) - x t
                       HasDerivWithinAt x (f (x t) e (w t)) I t ∧
                         γe * ‖e‖ ^ 2 ≤ θ * c * ‖x t‖ ^ 2 + δ) →
    let rate := (1 - θ) * c / α₂
    0 < rate ∧
      (∀ t ≥ 0, α₁ * ‖x t‖ ^ 2 ≤
        Real.exp (-rate * t) * V (x 0) + (δ + γw * W ^ 2) / rate) ∧
      (δ = 0 → W = 0 → ∀ t ≥ 0,
        ‖x t‖ ^ 2 ≤ (α₂ / α₁) * Real.exp (-rate * t) * ‖x 0‖ ^ 2)

/-- On a hold of age h the scalar state is xₖ (1 + exp(-2h))/2.
The relative error first reaches its prescribed threshold at the dyadic endpoint. -/
def etc_zero_threshold_zeno_accumulation_counterexample : Prop :=
  let gap := fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)
  let σ := fun k : ℕ =>
    (1 - Real.exp (-2 * gap k)) / (1 + Real.exp (-2 * gap k))
  ∃ (s : EventTriggerSchedule) (x : ℝ → ℝ),
    (∀ k : ℕ, s.time k = 1 - (1 / 2 : ℝ) ^ k) ∧
    (∀ k : ℕ, s.time k < 1) ∧ Filter.Tendsto s.time Filter.atTop (𝓝 1) ∧
    ¬ s.IsZenoFree ∧ (∀ k, 0 < σ k) ∧ Filter.Tendsto σ Filter.atTop (𝓝 0) ∧
    x 0 = 1 ∧ ContinuousOn x (Ico 0 1) ∧
    ∀ k : ℕ, let a := s.time k
             let b := s.time (k + 1)
             let e := fun t => x a - x t
             0 < x a ∧
               (∀ t ∈ Icc a b,
                 x t = x a * (1 + Real.exp (-2 * (t - a))) / 2 ∧
                 HasDerivWithinAt x (-x t + e t) (Icc a b) t) ∧
               (∀ t ∈ Ico a b, ‖e t‖ < σ k * ‖x t‖) ∧
               ‖e b‖ = σ k * ‖x b‖

end Papers.EventTriggeredControl
