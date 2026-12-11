import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Conjectures.GlobalCLFCBFCompatibility

open Set Filter ControlPaperLib.Foundations
open scoped Topology Matrix ContDiff

abbrev State (n : ℕ) := Fin n → ℝ

/-- U is the admissible input set; univ gives the unbounded-input problem. -/
structure Data (n m : ℕ) where
  f : State n → State n
  g : State n → Matrix (Fin n) (Fin m) ℝ
  U : Set (State m)
  V : State n → ℝ
  h : State n → ℝ
  α : ℝ → ℝ

noncomputable def Data.velocity {n m : ℕ} (D : Data n m) (x : State n) (u : State m) :
    State n := D.f x + D.g x *ᵥ u

def Data.safe {n m : ℕ} (D : Data n m) : Set (State n) := {x | 0 ≤ D.h x}

/-- Global smooth data, proper positive definite CLF, regular barrier boundary, and
separate CLF and CBF feasibility. The barrier uses an extended class-K comparison. -/
def Data.hasCertificates {n m : ℕ} (D : Data n m) : Prop :=
  ContDiff ℝ ∞ D.f ∧ (∀ i j, ContDiff ℝ ∞ (fun x => D.g x i j)) ∧
  ContDiff ℝ ∞ D.V ∧ ContDiff ℝ ∞ D.h ∧
  Continuous D.α ∧ StrictMono D.α ∧ D.α 0 = 0 ∧ 0 ∈ D.safe ∧
  D.V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < D.V x) ∧
  (∀ r : ℝ, IsCompact {x | D.V x ≤ r}) ∧
  (∀ x, D.h x = 0 → fderiv ℝ D.h x ≠ 0) ∧
  (∀ x, x ≠ 0 → ∃ u ∈ D.U, fderiv ℝ D.V x (D.velocity x u) < 0) ∧
  (∀ x ∈ D.safe, ∃ u ∈ D.U, -D.α (D.h x) ≤ fderiv ℝ D.h x (D.velocity x u))

def Data.compatibleAt {n m : ℕ} (D : Data n m) (x : State n) (u : State m) : Prop :=
  u ∈ D.U ∧ (x = 0 → D.velocity x u = 0) ∧
    (x ≠ 0 → fderiv ℝ D.V x (D.velocity x u) < 0) ∧
    -D.α (D.h x) ≤ fderiv ℝ D.h x (D.velocity x u)

def Data.pointwiseCompatible {n m : ℕ} (D : Data n m) : Prop :=
  ∀ x ∈ D.safe, ∃ u, D.compatibleAt x u

/-- Safety and Lyapunov stability cover every finite solution segment. Attraction and
forward existence are required at every safe initial state. -/
def Data.safeStabilizingFeedback {n m : ℕ} (D : Data n m) (k : State n → State m) : Prop :=
  (∀ x, k x ∈ D.U) ∧ (∀ x ∈ D.safe, D.compatibleAt x (k x)) ∧
    let F := fun x => D.velocity x (k x)
    (∀ a ∈ D.safe, ∃ x, IsGlobalForwardSolution F a x) ∧
    (∀ a ∈ D.safe, ∀ x, IsGlobalForwardSolution F a x → Tendsto x atTop (𝓝 0)) ∧
    (∀ a ∈ D.safe, ∀ T > (0 : ℝ), ∀ x, IsForwardSolutionSegment F a x T →
      ∀ t ∈ Icc 0 T, x t ∈ D.safe) ∧
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a ∈ D.safe, ‖a‖ < δ →
      ∀ T > (0 : ℝ), ∀ x, IsForwardSolutionSegment F a x T → ∀ t ∈ Icc 0 T, ‖x t‖ < ε)

/-- The domain of the selection problem fixes the given certificates and pointwise feasibility. -/
abbrev CompatibleData (n m : ℕ) := {D : Data n m // D.hasCertificates ∧ D.pointwiseCompatible}

/-- For which compatible data does a global continuous safe stabilizer exist?
Strict descent excludes every nonzero equilibrium in the safe set, including its boundary. -/
def ContinuousGlobalCLFCBFCompatibility {n m : ℕ} (D : CompatibleData n m) : Prop :=
  ∃ k : State n → State m, Continuous k ∧ D.val.safeStabilizingFeedback k

def SmoothGlobalCLFCBFCompatibility {n m : ℕ} (D : CompatibleData n m) : Prop :=
  ∃ k : State n → State m, ContDiff ℝ ∞ k ∧ D.val.safeStabilizingFeedback k

end Conjectures.GlobalCLFCBFCompatibility
