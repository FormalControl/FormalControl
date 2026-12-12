import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.CertificateCheckers.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Papers.SwitchedAverageDwellTime

open Set Filter ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators

/-- Interval zero starts at the initial time. The two derivatives at a switch
are taken within their respective closed intervals. -/
def IsSwitchedSolution {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → E) (tSeq : ℕ → ℝ) (mode : ℕ → ι) (x : ℝ → E) : Prop :=
  tSeq 0 = 0 ∧ StrictMono tSeq ∧ Tendsto tSeq atTop atTop ∧ ContinuousOn x (Ici 0) ∧
    ∀ k : ℕ, ∀ t ∈ Icc (tSeq k) (tSeq (k + 1)),
      HasDerivWithinAt x (f (mode k) (x t)) (Icc (tSeq k) (tSeq (k + 1))) t

/-- Average dwell time measured from zero, counting each positive partition point. -/
def AverageDwellTimeFromZero (tSeq : ℕ → ℝ) (N₀ τ : ℝ) : Prop :=
  ∀ k : ℕ, (k : ℝ) ≤ N₀ + tSeq k / τ

/-- Multiple Lyapunov functions give an explicit squared-norm estimate. -/
def switched_average_dwell_time_exponential_stability : Prop :=
  ∀ (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → E) (V : ι → E → ℝ) (α₁ α₂ μ lam N₀ τ : ℝ),
    0 < α₁ → 0 < α₂ → 1 ≤ μ → 0 < lam → 0 ≤ N₀ → 0 < τ → Real.log μ < lam * τ →
    (∀ p z, α₁ * ‖z‖ ^ 2 ≤ V p z ∧ V p z ≤ α₂ * ‖z‖ ^ 2) →
    (∀ p q z, V q z ≤ μ * V p z) →
    (∀ p z, ∃ D : E →L[ℝ] ℝ, HasFDerivAt (V p) D z ∧ D (f p z) ≤ -lam * V p z) →
    ∀ (tSeq : ℕ → ℝ) (mode : ℕ → ι) (x : ℝ → E),
      IsSwitchedSolution f tSeq mode x → AverageDwellTimeFromZero tSeq N₀ τ →
      let γ := lam - Real.log μ / τ
      0 < γ ∧ ∀ t ≥ 0, ‖x t‖ ^ 2 ≤
        (α₂ / α₁) * μ ^ N₀ * Real.exp (-γ * t) * ‖x 0‖ ^ 2

abbrev Plane := Fin 2 → ℝ

def ModeExponentialStability (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ (a : Plane) (x : ℝ → Plane),
    IsForwardSolutionIci (fun z => A *ᵥ z) a x →
    ∀ t ≥ 0, ∑ i, (x t i) ^ 2 ≤ C * Real.exp (-lam * t) * ∑ i, (a i) ^ 2

/-- A periodic alternation of two exponentially stable planar fields has an
orbit whose squared Euclidean norm tends to infinity in continuous time. -/
def hurwitz_pair_fast_switching_instability_counterexample : Prop :=
  ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ, ModeExponentialStability A₁ ∧ ModeExponentialStability A₂ ∧
    ∃ (h : ℝ) (tSeq : ℕ → ℝ) (mode : ℕ → Bool) (a : Plane) (x : ℝ → Plane),
      0 < h ∧ (∀ k : ℕ, tSeq k = (k : ℝ) * h) ∧ (∀ k, mode (k + 1) = !(mode k)) ∧
      a ≠ 0 ∧ x 0 = a ∧
      IsSwitchedSolution (fun p z => (if p then A₁ else A₂) *ᵥ z) tSeq mode x ∧
      Tendsto (fun t => ∑ i, (x t i) ^ 2) atTop atTop

/-- Incremental boost converter, inductor current first and capacitor voltage
second. The closed switch isolates the capacitor from the inductor. -/
def converterMatrix (closed : Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  if closed then !![-1, 0; 0, -2] else !![-1, -1; 2, -2]

def diagonalCert (u v : ℚ) : RatLDLT 2 where
  A := !![u, 0; 0, v]
  L := 1
  d := ![u, v]

def converterP (closed : Bool) : RatLDLT 2 :=
  if closed then diagonalCert 1 1 else diagonalCert 2 1

def converterQ (closed : Bool) : RatLDLT 2 :=
  if closed then diagonalCert 2 4 else diagonalCert 4 4

/-- The two exact Lyapunov identities, energy comparisons, and trajectory
estimate for α₁ = 1, α₂ = μ = λ = 2 and average dwell time τ = 1. -/
def switched_power_converter_certified_adt_stability : Prop :=
  (∀ p, (converterP p).verify = true ∧ (converterQ p).verify = true ∧
    (converterQ p).A = -((converterMatrix p)ᵀ * (converterP p).A +
      (converterP p).A * converterMatrix p)) ∧
  (∀ p q (z : Plane),
    let V := fun r => z ⬝ᵥ ((converterP r).realMatrix *ᵥ z)
    (∑ i, (z i) ^ 2) ≤ V p ∧ V p ≤ 2 * ∑ i, (z i) ^ 2 ∧ V q ≤ 2 * V p ∧
      2 * V p ≤ z ⬝ᵥ ((converterQ p).realMatrix *ᵥ z)) ∧
  Real.log 2 < 2 * (1 : ℝ) ∧
  ∀ (N₀ : ℝ) (tSeq : ℕ → ℝ) (mode : ℕ → Bool) (x : ℝ → Plane), 0 ≤ N₀ →
    IsSwitchedSolution (fun p z => ((converterMatrix p).map (Rat.cast : ℚ → ℝ)) *ᵥ z)
      tSeq mode x → AverageDwellTimeFromZero tSeq N₀ 1 →
    ∀ t ≥ 0, ∑ i, (x t i) ^ 2 ≤
      2 * (2 : ℝ) ^ N₀ * Real.exp (-(2 - Real.log 2) * t) * ∑ i, (x 0 i) ^ 2

end Papers.SwitchedAverageDwellTime
