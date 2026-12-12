import ControlPaperLib.DigitalImplementation.EventAndQuantization
import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace ComparatorChallenges.EventTriggeredControl

open ControlPaperLib.DigitalImplementation Set Filter
open scoped Topology

/-- The velocity may depend on the held sample and on time. Both endpoints belong
to the interval on which the corresponding one-sided derivative is prescribed. -/
private def followsHolds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (clock : EventTriggerSchedule) (path : ℝ → E) (velocity : ℕ → ℝ → E) : Prop :=
  ContinuousOn path (Ici 0) ∧ ∀ j t, clock.time j ≤ t → t ≤ clock.time (j + 1) →
    HasDerivWithinAt path (velocity j t) (Icc (clock.time j) (clock.time (j + 1))) t

def etc_uniform_miet_and_zeno_exclusion : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (field : E → E → E) (growth threshold : ℝ),
    0 < growth → 0 < threshold →
    (∀ z err, ‖field z err‖ ≤ growth * (‖z‖ + ‖err‖)) →
    ∀ (path : ℝ → E) (clock : EventTriggerSchedule),
      followsHolds clock path (fun j t => field (path t) (path (clock.time j) - path t)) →
      (∀ j, let start := path (clock.time j)
            let stop := path (clock.time (j + 1))
            start ≠ 0 ∧ threshold * ‖stop‖ ≤ ‖start - stop‖) →
      let dwell := Real.log (1 + 2 * threshold / (1 + threshold)) / (2 * growth)
      Tendsto clock.time atTop atTop ∧ 0 < dwell ∧ ∀ j, clock.time j + dwell ≤ clock.time (j + 1)

private def dissipationCertificate {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (storage : E → ℝ) (field : E → E → U → E)
    (lower upper decay errorGain inputGain : ℝ) : Prop :=
  Differentiable ℝ storage ∧ Continuous (fderiv ℝ storage) ∧
    ∀ z, storage z ∈ Icc (lower * ‖z‖ ^ 2) (upper * ‖z‖ ^ 2) ∧
      ∀ err u, fderiv ℝ storage z (field z err u) ≤
        -decay * ‖z‖ ^ 2 + errorGain * ‖err‖ ^ 2 + inputGain * ‖u‖ ^ 2

def etc_inter_event_exponential_and_iss_stability : Prop :=
  ∀ (E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
    (storage : E → ℝ) (field : E → E → U → E) (lower upper decay errorGain inputGain : ℝ),
    0 < lower → 0 < upper → 0 < decay → 0 ≤ errorGain → 0 ≤ inputGain →
    dissipationCertificate storage field lower upper decay errorGain inputGain →
    ∀ (clock : EventTriggerSchedule) (input : ℝ → U) (path : ℝ → E) (fraction slack peak : ℝ),
      fraction ∈ Ico 0 1 → 0 ≤ slack → 0 ≤ peak → Tendsto clock.time atTop atTop →
      (∀ t ∈ Ici 0, ‖input t‖ ≤ peak) →
      let error := fun j t => path (clock.time j) - path t
      followsHolds clock path (fun j t => field (path t) (error j t) (input t)) →
      (∀ j, ∀ t ∈ Icc (clock.time j) (clock.time (j + 1)),
        errorGain * ‖error j t‖ ^ 2 ≤ fraction * decay * ‖path t‖ ^ 2 + slack) →
      let rate := (1 - fraction) * decay / upper
      0 < rate ∧ ∀ t ∈ Ici 0,
        lower * ‖path t‖ ^ 2 ≤ Real.exp (-rate * t) * storage (path 0) +
          (slack + inputGain * peak ^ 2) / rate ∧
        (slack = 0 ∧ peak = 0 →
          ‖path t‖ ^ 2 ≤ (upper / lower) * Real.exp (-rate * t) * ‖path 0‖ ^ 2)

private noncomputable def dyadicThreshold (j : ℕ) : ℝ :=
  let attenuation := Real.exp (-2 * (1 / 2 : ℝ) ^ (j + 1))
  (1 - attenuation) / (1 + attenuation)

/-- The trigger inequality is strict until the first hit at the right endpoint. -/
private def firstHit (path : ℝ → ℝ) (left right threshold : ℝ) : Prop :=
  ‖path left - path right‖ = threshold * ‖path right‖ ∧
    ∀ t, left ≤ t → t < right → ‖path left - path t‖ < threshold * ‖path t‖

def etc_zero_threshold_zeno_accumulation_counterexample : Prop :=
  Tendsto dyadicThreshold atTop (𝓝 0) ∧ ∃ (path : ℝ → ℝ) (clock : EventTriggerSchedule),
    path 0 = 1 ∧ ContinuousOn path (Ico 0 1) ∧
    Tendsto clock.time atTop (𝓝 1) ∧ ¬ Tendsto clock.time atTop atTop ∧
    ∀ j, let left := clock.time j
         let right := clock.time (j + 1)
         left = 1 - (1 / 2 : ℝ) ^ j ∧ left < 1 ∧ 0 < dyadicThreshold j ∧ 0 < path left ∧
           firstHit path left right (dyadicThreshold j) ∧
           ∀ t ∈ Icc left right,
             HasDerivWithinAt path (-path t + (path left - path t)) (Icc left right) t ∧
             path t = path left * (1 + Real.exp (-2 * (t - left))) / 2

end ComparatorChallenges.EventTriggeredControl
