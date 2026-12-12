import ControlPaperLib.DigitalImplementation.Assumptions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith

/-! # Event times, uniform quantization and bounded packet dropouts -/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

structure EventTriggerSchedule where
  time : ℕ → ℝ
  time_zero : time 0 = 0
  strictMono : StrictMono time

def EventTriggerSchedule.HasUniformMIET (s : EventTriggerSchedule) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ k : ℕ, τ ≤ s.time (k + 1) - s.time k

def EventTriggerSchedule.IsZenoFree (s : EventTriggerSchedule) : Prop :=
  Filter.Tendsto s.time Filter.atTop Filter.atTop

theorem EventTriggerSchedule.le_time_of_hasUniformMIET (s : EventTriggerSchedule) {τ : ℝ}
    (h : s.HasUniformMIET τ) (k : ℕ) : (k : ℝ) * τ ≤ s.time k := by
  induction k with
  | zero => simp [s.time_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [h.2 k]

theorem EventTriggerSchedule.isZenoFree_of_hasUniformMIET (s : EventTriggerSchedule) {τ : ℝ}
    (h : s.HasUniformMIET τ) : s.IsZenoFree :=
  Filter.tendsto_atTop_mono (s.le_time_of_hasUniformMIET h)
    (Filter.Tendsto.atTop_mul_const h.1 tendsto_natCast_atTop_atTop)

theorem EventTriggerSchedule.exists_interval_of_isZenoFree (s : EventTriggerSchedule)
    (h : s.IsZenoFree) (t : ℝ) (ht : 0 ≤ t) :
    ∃ k : ℕ, s.time k ≤ t ∧ t < s.time (k + 1) := by
  obtain ⟨k, _, hk⟩ := Filter.Tendsto.exists_le_lt_succ h (s.time_zero.trans_le ht)
  exact ⟨k, hk⟩

theorem EventTriggerSchedule.time_nonneg (s : EventTriggerSchedule) (k : ℕ) : 0 ≤ s.time k :=
  s.time_zero.ge.trans (s.strictMono.monotone (Nat.zero_le k))

structure UniformQuantizerSpec where
  step : ℝ
  step_pos : 0 < step

noncomputable def quantizeScalar (q : UniformQuantizerSpec) (z : ℝ) : ℝ :=
  q.step * (Int.floor (z / q.step + 1 / 2) : ℝ)

theorem abs_quantizeScalar_sub_le (q : UniformQuantizerSpec) (z : ℝ) :
    |quantizeScalar q z - z| ≤ q.step / 2 := by
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le (z / q.step + 1 / 2)) q.step_pos.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z / q.step + 1 / 2)) q.step_pos
  simp only [add_mul, div_mul_cancel₀ _ q.step_pos.ne', one_mul] at hlo hhi
  unfold quantizeScalar
  rw [mul_comm q.step, abs_le]
  constructor <;> linarith

noncomputable def quantizeVec {n : ℕ} (q : UniformQuantizerSpec) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => quantizeScalar q (x i)

theorem norm_quantizeVec_sub_le {n : ℕ} (q : UniformQuantizerSpec) (x : Fin n → ℝ) :
    ‖quantizeVec q x - x‖ ≤ q.step / 2 :=
  (pi_norm_le_iff_of_nonneg (half_pos q.step_pos).le).mpr fun i => abs_quantizeScalar_sub_le q (x i)

structure PacketDropoutSpec where
  maxConsecutive : ℕ

def HasBoundedDropouts (received : ℕ → Bool) (d : PacketDropoutSpec) : Prop :=
  received 0 = true ∧ ∀ k : ℕ, ∃ j : ℕ, j ≤ d.maxConsecutive ∧ received (k + j) = true

/-- Most recent received sample through index `k`, defaulting to zero. -/
def lastReceivedIndex (received : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if received (k + 1) then k + 1 else lastReceivedIndex received k

theorem lastReceivedIndex_le (received : ℕ → Bool) (k : ℕ) : lastReceivedIndex received k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [lastReceivedIndex]
    split
    · exact le_rfl
    · exact ih.trans (Nat.le_succ k)

theorem received_lastReceivedIndex (received : ℕ → Bool) (h₀ : received 0 = true) (k : ℕ) :
    received (lastReceivedIndex received k) = true := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [lastReceivedIndex]
    split
    · assumption
    · exact ih

private theorem le_lastReceivedIndex_of_received (received : ℕ → Bool) {m k : ℕ}
    (hm : received m = true) (hmk : m ≤ k) : m ≤ lastReceivedIndex received k := by
  induction k with
  | zero => exact hmk
  | succ k ih =>
    rw [lastReceivedIndex]
    split
    · exact hmk
    · rename_i h
      have hne : m ≠ k + 1 := fun he => h (he ▸ hm)
      exact ih (by omega)

theorem sub_lastReceivedIndex_le (received : ℕ → Bool) (d : PacketDropoutSpec)
    (h : HasBoundedDropouts received d) (k : ℕ) :
    k - lastReceivedIndex received k ≤ d.maxConsecutive := by
  by_cases hk : k ≤ d.maxConsecutive
  · omega
  · obtain ⟨j, hj, hr⟩ := h.2 (k - d.maxConsecutive)
    have hlast := le_lastReceivedIndex_of_received received hr (show k - d.maxConsecutive + j ≤ k by
      omega)
    omega

theorem sampleTime_dropout_age_le (s : SamplingSpec) (received : ℕ → Bool) (d : PacketDropoutSpec)
    (h : HasBoundedDropouts received d) (t : ℝ) (ht : 0 ≤ t) :
    let n := (sampleIndex s t).toNat
    t - (lastReceivedIndex received n : ℝ) * s.period ≤
      ((d.maxConsecutive + 1 : ℕ) : ℝ) * s.period := by
  let n := (sampleIndex s t).toNat
  have hi : 0 ≤ sampleIndex s t := Int.floor_nonneg.mpr (div_nonneg ht s.period_pos.le)
  have hn : (n : ℝ) = (sampleIndex s t : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hi
  have hgap : n ≤ lastReceivedIndex received n + d.maxConsecutive := by
    have := sub_lastReceivedIndex_le received d h n
    omega
  have hreal : (n : ℝ) ≤ (lastReceivedIndex received n : ℝ) + (d.maxConsecutive : ℝ) := by
    exact_mod_cast hgap
  have htime := lt_sampleTime_add_period s t
  rw [sampleTime, ← hn] at htime
  have hperiod := mul_le_mul_of_nonneg_right hreal s.period_pos.le
  dsimp only
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [add_mul] at hperiod
  linarith

end ControlPaperLib.DigitalImplementation
