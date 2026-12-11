import ControlPaperLib.Foundations.Dynamics
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

namespace Conjectures.HomogeneousLyapunovDegree

open Filter ControlPaperLib.Foundations
open scoped Topology

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Field (n : ℕ) := Fin n → Poly n
abbrev State (n : ℕ) := Fin n → ℝ

noncomputable def dynamics {n : ℕ} (f : Field n) (x : State n) : State n :=
  fun i => MvPolynomial.eval x (f i)

/-- Componentwise homogeneous polynomials give f(t x) = t^d f(x) for every real t. -/
def HomogeneousField {n : ℕ} (f : Field n) (d : ℕ) : Prop :=
  ∀ i, (f i).IsHomogeneous d

def GloballyAsymptoticallyStable {n : ℕ} (f : Field n) : Prop :=
  dynamics f 0 = 0 ∧
  (∀ a, ∃ x, IsGlobalForwardSolution (dynamics f) a x) ∧
  (∀ a x, IsGlobalForwardSolution (dynamics f) a x → Tendsto x atTop (𝓝 0)) ∧
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a x, ‖a‖ < δ →
    IsGlobalForwardSolution (dynamics f) a x → ∀ t ≥ 0, ‖x t‖ < ε

noncomputable def lieDerivative {n : ℕ} (f : Field n) (V : Poly n) : Poly n :=
  ∑ i, MvPolynomial.pderiv i V * f i

def HomogeneousLyapunov {n : ℕ} (f : Field n) (V : Poly n) (q : ℕ) : Prop :=
  0 < q ∧ V.IsHomogeneous q ∧ MvPolynomial.eval 0 V = 0 ∧
    ∀ x : State n, x ≠ 0 →
      0 < MvPolynomial.eval x V ∧ MvPolynomial.eval x (lieDerivative f V) < 0

/-- Historical uniform-bound assertion, already refuted for fixed dimension and degree. -/
def HomogeneousLyapunovUniformDegreeBoundConjecture : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d → ∃ D : ℕ, ∀ f : Field n,
    HomogeneousField f d → GloballyAsymptoticallyStable f →
      ∃ (q : ℕ) (V : Poly n), q ≤ D ∧ HomogeneousLyapunov f V q

/-- Historical polynomial SOS converse. Ahmadi, Krstić, and Parrilo (2011) constructed
a non-homogeneous polynomial counterexample; the planar cubic of Liu and Fitzsimmons (2026)
rules out a homogeneous polynomial certificate even before SOS constraints are imposed. -/
def SOSLyapunovExistenceConjecture : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d → ∀ f : Field n,
    HomogeneousField f d → GloballyAsymptoticallyStable f →
      ∃ (q : ℕ) (V : Poly n), HomogeneousLyapunov f V q ∧
        IsSumSq V ∧ IsSumSq (-(lieDerivative f V))

end Conjectures.HomogeneousLyapunovDegree
