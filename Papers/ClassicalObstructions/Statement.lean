import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Papers.ClassicalObstructions

open Set Filter ControlPaperLib.Foundations
open scoped Topology Matrix

abbrev State (n : ℕ) := Fin n → ℝ

def CoversZeroNhds {n : ℕ} (F : State n → State n) : Prop :=
  (0 : State n) ∈ interior (range F)

def CoversZeroNhdsLocally {n m : ℕ} (f : State n → State m → State n) : Prop :=
  ∀ U ∈ 𝓝 (0 : State n × State m), Function.uncurry f '' U ∈ 𝓝 (0 : State n)

noncomputable def brockettIntegrator (x : State 3) (u : State 2) : State 3 :=
  ![u 0, u 1, x 0 * u 1 - x 1 * u 0]

noncomputable def unicycleDynamics (x : State 3) (u : State 2) : State 3 :=
  ![u 0 * Real.cos (x 2), u 0 * Real.sin (x 2), u 1]

/-- Continuity of the feedback at zero puts its local graph in each plant neighborhood. -/
def brockett_c1_invertible_linearization_image_condition : Prop :=
  ∀ (n m : ℕ) (f : State n → State m → State n) (k : State n → State m)
    (L : State n ≃L[ℝ] State n), k 0 = 0 → ContinuousAt k 0 → f 0 (k 0) = 0 →
    HasStrictFDerivAt (fun x => f x (k x)) (L : State n →L[ℝ] State n) 0 →
    CoversZeroNhdsLocally f

def brockett_integrator_and_unicycle_fail_image_condition : Prop :=
  (∀ ε : ℝ, ε ≠ 0 → ![0, 0, ε] ∉ range (Function.uncurry brockettIntegrator)) ∧
  (∀ ε : ℝ, ε ≠ 0 → ![0, ε, 0] ∉ Function.uncurry unicycleDynamics ''
    {p : State 3 × State 2 | |p.1 2| < Real.pi / 2}) ∧
  ¬ CoversZeroNhdsLocally brockettIntegrator ∧ ¬ CoversZeroNhdsLocally unicycleDynamics

def HasInvertibleC1Feedback {n m : ℕ} (f : State n → State m → State n) : Prop :=
  ∃ (k : State n → State m) (L : State n ≃L[ℝ] State n),
    k 0 = 0 ∧ f 0 (k 0) = 0 ∧ ContDiffAt ℝ 1 k 0 ∧
    HasStrictFDerivAt (fun x => f x (k x)) (L : State n →L[ℝ] State n) 0

def nonholonomic_no_invertible_c1_stabilizer : Prop :=
  ¬ HasInvertibleC1Feedback brockettIntegrator ∧ ¬ HasInvertibleC1Feedback unicycleDynamics

/-- A boundary homotopy in punctured state space from F to the inward radial field.
The domain of F is the entire closed ball. Only the boundary homotopy must avoid zero. -/
def BrouwerInwardSurjectivity (n : ℕ) : Prop :=
  ∀ (r : ℝ) (_ : 0 < r) (F : State n → State n),
    ContinuousOn F (Metric.closedBall 0 r) →
    (∃ H : Set.Icc (0 : ℝ) 1 × Metric.sphere (0 : State n) r → State n,
      Continuous H ∧ (∀ z, H z ≠ 0) ∧
      (∀ x, H (⟨0, by simp⟩, x) = F x) ∧ (∀ x, H (⟨1, by simp⟩, x) = -x.val)) →
    F '' Metric.closedBall 0 r ∈ 𝓝 (0 : State n)

def HasLocalStrictLyapunov {n : ℕ} (F : State n → State n) : Prop :=
  ∃ (V : State n → ℝ) (r : ℝ), 0 < r ∧ V 0 = 0 ∧
    ContDiffOn ℝ 2 V (Metric.ball 0 r) ∧
    ∀ x ∈ Metric.ball 0 r, x ≠ 0 → 0 < V x ∧ fderiv ℝ V x (F x) < 0

/-- The forward initial-value problem is well posed near the attracting equilibrium.
Uniqueness compares trajectories only on their common forward interval. -/
def LocallyAsymptoticallyStable {n : ℕ} (F : State n → State n) : Prop :=
  F 0 = 0 ∧
  (∃ r > (0 : ℝ), ∀ a ∈ Metric.ball 0 r,
    ∃ x : ℝ → State n, IsGlobalForwardSolution F a x ∧ Tendsto x atTop (𝓝 0) ∧
      ∀ (T : ℝ) (_ : 0 < T) (y : ℝ → State n), IsForwardSolutionSegment F a y T →
        EqOn y x (Icc 0 T)) ∧
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a ∈ Metric.ball 0 δ,
    ∀ (T : ℝ) (_ : 0 < T) (x : ℝ → State n), IsForwardSolutionSegment F a x T →
      ∀ t ∈ Icc 0 T, ‖x t‖ < ε

def HasContinuousStabilizer {n m : ℕ} (f : State n → State m → State n) : Prop :=
  ∃ (k : State n → State m) (U : Set (State n)), U ∈ 𝓝 0 ∧ ContinuousOn k U ∧
    k 0 = 0 ∧ LocallyAsymptoticallyStable (fun x => f x (k x))

/-- Both dynamical hypotheses are independent entry points to the conditional conclusion. -/
def brockett_continuous_obstruction_from_degree_principle : Prop :=
  (∀ (n m : ℕ), BrouwerInwardSurjectivity n →
    ∀ (f : State n → State m → State n) (k : State n → State m) (U : Set (State n)),
    U ∈ 𝓝 0 → ContinuousOn k U → k 0 = 0 → f 0 0 = 0 →
    ContinuousOn (fun x => f x (k x)) U →
    (HasLocalStrictLyapunov (fun x => f x (k x)) ∨
      LocallyAsymptoticallyStable (fun x => f x (k x))) → CoversZeroNhdsLocally f) ∧
  (BrouwerInwardSurjectivity 3 →
    ¬ HasContinuousStabilizer brockettIntegrator ∧ ¬ HasContinuousStabilizer unicycleDynamics)

def aizerman_conjecture_false_dim3 : Prop :=
  ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b c : State 3) (k₁ k₂ : ℝ) (φ : ℝ → ℝ),
    k₁ < k₂ ∧ Continuous φ ∧ φ 0 = 0 ∧
    (∀ σ : ℝ, σ ≠ 0 → k₁ * σ ^ 2 < σ * φ σ ∧ σ * φ σ < k₂ * σ ^ 2) ∧
    (∀ k : ℝ, k₁ < k → k < k₂ → ∃ C > (0 : ℝ), ∃ lam > (0 : ℝ),
      ∀ (a : State 3) (x : ℝ → State 3),
        IsGlobalForwardSolution (fun z => (A + k • Matrix.vecMulVec b c) *ᵥ z) a x →
        ∀ t ≥ 0, ∑ i, (x t i) ^ 2 ≤ C * Real.exp (-lam * t) * ∑ i, (a i) ^ 2) ∧
    ∃ (a : State 3) (x : ℝ → State 3), a ≠ 0 ∧
      IsGlobalForwardSolution (fun z => A *ᵥ z + φ (c ⬝ᵥ z) • b) a x ∧ ¬ Tendsto x atTop (𝓝 0)

end Papers.ClassicalObstructions
