import Mathlib.Analysis.Normed.Group.Defs

/-! # Sampling, actuator limits and measurement error in digital feedback -/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

noncomputable section

structure SamplingSpec where
  period : ℝ
  period_pos : 0 < period

/-- Integer indices allow a signal history before time zero. -/
def sampleIndex (s : SamplingSpec) (t : ℝ) : ℤ := Int.floor (t / s.period)

def sampleTime (s : SamplingSpec) (t : ℝ) : ℝ := (sampleIndex s t : ℝ) * s.period

def zohHold {U : Type*} (s : SamplingSpec) (uSeq : ℤ → U) (t : ℝ) : U :=
  uSeq (sampleIndex s t)

def zohSampledFeedback {X U : Type*} (s : SamplingSpec) (x : ℝ → X) (k : X → U)
    (t : ℝ) : U :=
  k (x (sampleTime s t))

theorem sampleTime_le (s : SamplingSpec) (t : ℝ) : sampleTime s t ≤ t :=
  (le_div_iff₀ s.period_pos).mp (Int.floor_le (t / s.period))

theorem lt_sampleTime_add_period (s : SamplingSpec) (t : ℝ) :
    t < sampleTime s t + s.period := by
  simpa only [sampleTime, sampleIndex, add_mul, one_mul] using
    (div_lt_iff₀ s.period_pos).mp (Int.lt_floor_add_one (t / s.period))

theorem sub_sampleTime_nonneg (s : SamplingSpec) (t : ℝ) : 0 ≤ t - sampleTime s t :=
  sub_nonneg.mpr (sampleTime_le s t)

theorem sub_sampleTime_lt_period (s : SamplingSpec) (t : ℝ) :
    t - sampleTime s t < s.period :=
  sub_lt_iff_lt_add'.mpr (lt_sampleTime_add_period s t)

theorem sampleTime_nonneg (s : SamplingSpec) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sampleTime s t :=
  mul_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (div_nonneg ht s.period_pos.le)))
    s.period_pos.le

theorem sampleTime_of_nat_mul (s : SamplingSpec) (n : ℕ) :
    sampleTime s ((n : ℝ) * s.period) = (n : ℝ) * s.period := by
  simp [sampleTime, sampleIndex, s.period_pos.ne']

theorem sampleIndex_const_on_Ico (s : SamplingSpec) (k : ℤ) {t : ℝ}
    (ht₁ : (k : ℝ) * s.period ≤ t) (ht₂ : t < ((k + 1 : ℤ) : ℝ) * s.period) :
    sampleIndex s t = k := by
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ s.period_pos).mpr ht₁,
    (div_lt_iff₀ s.period_pos).mpr (by simpa only [Int.cast_add, Int.cast_one] using ht₂)⟩

theorem zohHold_const_on_Ico {U : Type*} (s : SamplingSpec) (uSeq : ℤ → U)
    (k : ℤ) {t : ℝ} (ht₁ : (k : ℝ) * s.period ≤ t)
    (ht₂ : t < ((k + 1 : ℤ) : ℝ) * s.period) : zohHold s uSeq t = uSeq k :=
  congrArg uSeq (sampleIndex_const_on_Ico s k ht₁ ht₂)

theorem sampleTime_const_on_Ico (s : SamplingSpec) (k : ℤ) {t : ℝ}
    (ht₁ : (k : ℝ) * s.period ≤ t) (ht₂ : t < ((k + 1 : ℤ) : ℝ) * s.period) :
    sampleTime s t = (k : ℝ) * s.period := by
  rw [sampleTime, sampleIndex_const_on_Ico s k ht₁ ht₂]

structure InputSaturationSpec where
  uMin : ℝ
  uMax : ℝ
  bounds_le : uMin ≤ uMax

def clampSat (sat : InputSaturationSpec) (u : ℝ) : ℝ := max sat.uMin (min sat.uMax u)

def IsWithinSaturation (sat : InputSaturationSpec) (u : ℝ) : Prop :=
  sat.uMin ≤ u ∧ u ≤ sat.uMax

theorem clampSat_mem (sat : InputSaturationSpec) (u : ℝ) :
    IsWithinSaturation sat (clampSat sat u) :=
  ⟨le_max_left _ _, max_le sat.bounds_le (min_le_left _ _)⟩

theorem clampSat_eq_self (sat : InputSaturationSpec) {u : ℝ} (hu : IsWithinSaturation sat u) :
    clampSat sat u = u := by
  rw [clampSat, min_eq_right hu.2, max_eq_right hu.1]

theorem clampSat_idem (sat : InputSaturationSpec) (u : ℝ) :
    clampSat sat (clampSat sat u) = clampSat sat u :=
  clampSat_eq_self sat (clampSat_mem sat u)

theorem clampSat_lipschitz_one (sat : InputSaturationSpec) (u v : ℝ) :
    |clampSat sat u - clampSat sat v| ≤ |u - v| := by
  unfold clampSat
  rw [max_comm sat.uMin (min sat.uMax u), max_comm sat.uMin (min sat.uMax v)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (u - v))] using
    abs_min_sub_min_le_max sat.uMax u sat.uMax v

def InputSaturationSpec.symmetric (uBar : ℝ) (hu : 0 ≤ uBar) : InputSaturationSpec where
  uMin := -uBar
  uMax := uBar
  bounds_le := (neg_nonpos.mpr hu).trans hu

def clampSatVec {m : Type*} (sat : m → InputSaturationSpec) (u : m → ℝ) : m → ℝ :=
  fun i => clampSat (sat i) (u i)

structure ActuationDelaySpec where
  delay : ℝ
  delay_nonneg : 0 ≤ delay

def delayedSignal {U : Type*} (d : ActuationDelaySpec) (u : ℝ → U) (t : ℝ) : U :=
  u (t - d.delay)

structure MeasurementErrorSpec where
  maxError : ℝ
  maxError_nonneg : 0 ≤ maxError

def IsBoundedMeasurement {E : Type*} [NormedAddCommGroup E] (m : MeasurementErrorSpec)
    (x y : ℝ → E) : Prop :=
  ∀ t ≥ 0, ‖y t - x t‖ ≤ m.maxError

structure DigitalImplementationAssumptions where
  sampling : SamplingSpec
  actuationDelay : ActuationDelaySpec
  saturation : InputSaturationSpec
  measurement : MeasurementErrorSpec

def SingleStepDelay (a : DigitalImplementationAssumptions) : Prop :=
  a.actuationDelay.delay ≤ a.sampling.period

/-- The actuator applies the saturated feedback from the sample at or before
    `t - delay`. The measured signal supplies the history for negative sample times. -/
def zohDelayedSaturatedControl {X : Type*} (a : DigitalImplementationAssumptions)
    (y : ℝ → X) (k : X → ℝ) (t : ℝ) : ℝ :=
  delayedSignal a.actuationDelay (fun τ => clampSat a.saturation
    (zohSampledFeedback a.sampling y k τ)) t

theorem zohDelayedSaturatedControl_mem {X : Type*} (a : DigitalImplementationAssumptions)
    (y : ℝ → X) (k : X → ℝ) (t : ℝ) :
    IsWithinSaturation a.saturation (zohDelayedSaturatedControl a y k t) :=
  clampSat_mem a.saturation _

theorem zohDelayedSaturatedControl_of_delay_eq_zero {X : Type*}
    (a : DigitalImplementationAssumptions) (hd : a.actuationDelay.delay = 0)
    (y : ℝ → X) (k : X → ℝ) (t : ℝ) :
    zohDelayedSaturatedControl a y k t =
      clampSat a.saturation (zohSampledFeedback a.sampling y k t) := by
  simp only [zohDelayedSaturatedControl, delayedSignal, hd, sub_zero]

end

end ControlPaperLib.DigitalImplementation
