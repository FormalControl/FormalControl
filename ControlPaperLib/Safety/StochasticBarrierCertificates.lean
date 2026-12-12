import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.Safety.ControlBarrierFunctions
import Mathlib.Probability.Martingale.OptionalStopping

/-! # Discrete-time stochastic barrier certificates

The one-step bounds condition on the available history. For a Markov process with its
natural filtration, this is the conditional bound given the current state. The crossing
event includes time zero and equality at the threshold.

References: Kushner, *Stochastic Stability and Control* (1967), and Prajna, Jadbabaie
and Pappas, *A Framework for Worst-Case and Stochastic Safety Verification Using
Barrier Certificates* (2007).
-/

set_option autoImplicit false

namespace ControlPaperLib.Safety

open MeasureTheory Filter Set ControlPaperLib.Foundations
open scoped ProbabilityTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {γ : ℝ}

/-- Ville's inequality up to time `N`. Only the values up to `N` need to be nonnegative. -/
theorem ville_inequality_finite {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ)
    (N : ℕ) (hnonneg : ∀ k ≤ N, ∀ ω, 0 ≤ M k ω) (hγ : 0 < γ) :
    μ.real {ω | ∃ k ≤ N, γ ≤ M k ω} ≤ (∫ ω, M 0 ω ∂μ) / γ := by
  let τ : Ω → WithTop ℕ := fun ω => (hittingBtwn M (Ici γ) 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbound : ∀ ω, τ ω ≤ N := fun ω => WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hstop : (∫ ω, stoppedValue M τ ω ∂μ) ≤ ∫ ω, M 0 ω ∂μ := by
    have h := hM.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
      (fun ω => WithTop.coe_le_coe.mpr (Nat.zero_le _)) hbound
    simpa only [stoppedValue_const, stoppedValue_neg, Pi.neg_apply, integral_neg,
      neg_le_neg_iff] using h
  have hpos : 0 ≤ᵐ[μ] stoppedValue M τ :=
    ae_of_all _ fun ω => hnonneg _ (hittingBtwn_le ω) ω
  have hint := integrable_stoppedValue ℕ hτ hM.integrable hbound
  have hhit : {ω | ∃ k ≤ N, γ ≤ M k ω} ⊆ {ω | γ ≤ stoppedValue M τ ω} := by
    rintro ω ⟨k, hk, hcross⟩
    exact stoppedValue_hittingBtwn_mem (u := M) (s := Ici γ) (n := 0) (m := N)
      ⟨k, ⟨Nat.zero_le _, hk⟩, hcross⟩
  exact (measureReal_mono hhit).trans <| (le_div_iff₀' hγ).mpr <|
    (mul_meas_ge_le_integral_of_nonneg hpos hint γ).trans hstop

section Stochastic

variable {X : ℕ → Ω → E} {B : E → ℝ} {x₀ : E}

private theorem initial_barrier_integral (h₀ : X 0 =ᵐ[μ] fun _ => x₀) :
    (∫ ω, B (X 0 ω) ∂μ) = B x₀ := by
  calc
    _ = ∫ _ : Ω, B x₀ ∂μ := integral_congr_ae (h₀.mono fun _ he => congrArg B he)
    _ = _ := by simp

variable [MeasurableSpace E] (hX : Adapted ℱ X) (hB : Measurable B) (hnonneg : ∀ x, 0 ≤ B x)
    (hint : ∀ k, Integrable (fun ω => B (X k ω)) μ)

include hX hB hnonneg hint

section Supermartingale

variable (hstep : ∀ k, μ[fun ω => B (X (k + 1) ω) | ℱ k] ≤ᵐ[μ] fun ω => B (X k ω))

include hstep

/-- The probability of crossing the barrier by time `N` is bounded by the initial
expected barrier value divided by the threshold. -/
theorem stochastic_barrier_finite (N : ℕ) (hγ : 0 < γ) :
    μ.real {ω | ∃ k ≤ N, γ ≤ B (X k ω)} ≤ (∫ ω, B (X 0 ω) ∂μ) / γ := by
  have hM : Supermartingale (fun k ω => B (X k ω)) ℱ μ :=
    supermartingale_nat (fun k => (hB.comp (hX k)).stronglyMeasurable) hint hstep
  exact ville_inequality_finite hM N (fun _ _ _ => hnonneg _) hγ

/-- The infinite-horizon stochastic barrier bound follows by continuity from below. -/
theorem stochastic_barrier_infinite (hγ : 0 < γ) :
    μ.real {ω | ∃ k, γ ≤ B (X k ω)} ≤ (∫ ω, B (X 0 ω) ∂μ) / γ := by
  let A := fun N : ℕ => {ω | ∃ k ≤ N, γ ≤ B (X k ω)}
  have hmono : Monotone A := by
    rintro i j hij ω ⟨k, hk, hcross⟩
    exact ⟨k, hk.trans hij, hcross⟩
  have hall : {ω | ∃ k, γ ≤ B (X k ω)} = ⋃ N, A N := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩⟩
  rw [hall]
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)
  exact le_of_tendsto hlim (Eventually.of_forall fun N =>
    stochastic_barrier_finite hX hB hnonneg hint hstep N hγ)

/-- Finite-horizon safety for an almost surely fixed initial state. -/
theorem stochastic_barrier_finite_of_initial (h₀ : X 0 =ᵐ[μ] fun _ => x₀)
    (N : ℕ) (hγ : 0 < γ) :
    μ.real {ω | ∃ k ≤ N, γ ≤ B (X k ω)} ≤ B x₀ / γ := by
  simpa only [initial_barrier_integral h₀] using
    stochastic_barrier_finite hX hB hnonneg hint hstep N hγ

/-- Infinite-horizon safety for an almost surely fixed initial state. -/
theorem stochastic_barrier_infinite_of_initial (h₀ : X 0 =ᵐ[μ] fun _ => x₀)
    (hγ : 0 < γ) :
    μ.real {ω | ∃ k, γ ≤ B (X k ω)} ≤ B x₀ / γ := by
  simpa only [initial_barrier_integral h₀] using
    stochastic_barrier_infinite hX hB hnonneg hint hstep hγ

end Supermartingale

section BoundedDrift

variable {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ k, μ[fun ω => B (X (k + 1) ω) | ℱ k] ≤ᵐ[μ] fun ω => B (X k ω) + c)

include hc hstep

/-- The Kushner finite-horizon bound for a barrier with conditional drift at most `c`.
Adding the remaining drift allowance produces a supermartingale. -/
theorem stochastic_barrier_finite_of_drift (N : ℕ) (hγ : 0 < γ) :
    μ.real {ω | ∃ k ≤ N, γ ≤ B (X k ω)} ≤ ((∫ ω, B (X 0 ω) ∂μ) + (N : ℝ) * c) / γ := by
  let d := fun k : ℕ => ((N : ℝ) - k) * c
  let M := fun k ω => B (X k ω) + d k
  have hd (k : ℕ) (hk : k ≤ N) : 0 ≤ d k :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk)) hc
  have hM : Supermartingale M ℱ μ := by
    refine supermartingale_nat
      (fun k => (hB.comp (hX k)).stronglyMeasurable.add stronglyMeasurable_const)
      (fun k => (hint k).add (integrable_const _)) ?_
    intro k
    have hadd := condExp_add (hint (k + 1)) (integrable_const (d (k + 1))) (ℱ k)
    rw [condExp_const (ℱ.le k)] at hadd
    refine hadd.le.trans ?_
    filter_upwards [hstep k] with ω hω
    have hdstep : c + d (k + 1) = d k := by
      simp only [d, Nat.cast_add, Nat.cast_one]
      ring
    exact (add_le_add_left hω (d (k + 1))).trans_eq (by rw [add_assoc, hdstep])
  have hhit : {ω | ∃ k ≤ N, γ ≤ B (X k ω)} ⊆ {ω | ∃ k ≤ N, γ ≤ M k ω} := by
    rintro ω ⟨k, hk, hcross⟩
    exact ⟨k, hk, hcross.trans (le_add_of_nonneg_right (hd k hk))⟩
  refine (measureReal_mono hhit).trans ?_
  have hville := ville_inequality_finite hM N
    (fun k hk ω => add_nonneg (hnonneg _) (hd k hk)) hγ
  simpa [M, d, integral_add (hint 0) (integrable_const _)] using hville

/-- With a fixed initial state the drift contributes `c * N` to the numerator. -/
theorem stochastic_barrier_finite_of_drift_of_initial (h₀ : X 0 =ᵐ[μ] fun _ => x₀)
    (N : ℕ) (hγ : 0 < γ) :
    μ.real {ω | ∃ k ≤ N, γ ≤ B (X k ω)} ≤ (B x₀ + c * N) / γ := by
  simpa only [initial_barrier_integral h₀, mul_comm (N : ℝ) c] using
    stochastic_barrier_finite_of_drift hX hB hnonneg hint hc hstep N hγ

end BoundedDrift

end Stochastic

section Deterministic

variable {f : E → E} {x : ℕ → E} {B : E → ℝ}

/-- For deterministic dynamics the strict sublevel set of a nonincreasing barrier
is invariant. This direct argument works for any real threshold. -/
theorem deterministic_barrier (hx : ∀ k, x (k + 1) = f (x k))
    (hstep : ∀ z, B (f z) ≤ B z) (h₀ : B (x 0) < γ) :
    ∀ k, B (x k) < γ := by
  exact rpi_mem_of_sequence (f := fun z (_ : Unit) => f z) (Wset := univ)
    (Z := {z | B z < γ}) (x := x) (w := fun _ => ())
    (fun z hz _ _ => (hstep z).trans_lt hz) h₀ hx (fun _ => mem_univ _)

/-- On the one-point probability space a crossing has probability one if it occurs.
Ville's bound rules this out for a nonnegative barrier initially below the threshold. -/
theorem deterministic_barrier_of_dirac (hx : ∀ k, x (k + 1) = f (x k))
    (hnonneg : ∀ z, 0 ≤ B z) (hstep : ∀ z, B (f z) ≤ B z) (h₀ : B (x 0) < γ) :
    ∀ k, B (x k) < γ := by
  let _ : MeasurableSpace E := ⊤
  let ν := Measure.dirac ()
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Unit) := Filtration.const ℕ ⊥ bot_le
  let X : ℕ → Unit → E := fun k _ => x k
  have hX : Adapted 𝒢 X := fun _ => measurable_const
  have hcond : ∀ k, ν[fun ω => B (X (k + 1) ω) | 𝒢 k] ≤ᵐ[ν] fun ω => B (X k ω) := by
    intro k
    dsimp only [X]
    rw [condExp_const (𝒢.le k), hx k]
    exact ae_of_all _ fun _ => hstep _
  have hγ := (hnonneg _).trans_lt h₀
  have hprob := stochastic_barrier_infinite_of_initial hX measurable_from_top hnonneg
    (fun k => integrable_const (μ := ν) (B (x k))) hcond (x₀ := x 0) EventuallyEq.rfl hγ
  intro k
  by_contra! hcross
  have hmem : () ∈ {ω | ∃ j, γ ≤ B (X j ω)} := ⟨k, hcross⟩
  rw [measureReal_def, show ν _ = 1 from Measure.dirac_apply_of_mem hmem,
    ENNReal.toReal_one] at hprob
  exact (not_le_of_gt ((div_lt_one hγ).mpr h₀)) hprob

end Deterministic

end ControlPaperLib.Safety
