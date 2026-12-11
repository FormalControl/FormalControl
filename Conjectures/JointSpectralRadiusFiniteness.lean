import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Conjectures.JointSpectralRadiusFiniteness

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The complex roots of the characteristic polynomial include the nonreal eigenvalues. -/
noncomputable def spectralRadius {n : ℕ} (M : Square n) : ℝ :=
  sSup {r : ℝ | ∃ z : ℂ, (M.map (fun a : ℝ => (a : ℂ))).charpoly.IsRoot z ∧ r = ‖z‖}

noncomputable def wordProduct {n m k : ℕ} (A : Fin m → Square n) (w : Fin k → Fin m) :
    Square n :=
  (List.ofFn (fun i => A (w i))).prod

/-- The induced infinity norm is submultiplicative. -/
noncomputable def maxRowSum {n : ℕ} (M : Square n) : ℝ :=
  ⨆ i, ∑ j, |M i j|

/-- Infimum of the k-th roots of the largest product norms, over positive lengths.
For nonempty finite families this is the submultiplicative limit. -/
noncomputable def jointSpectralRadius {n m : ℕ} (A : Fin m → Square n) : ℝ :=
  ⨅ k : ℕ, (⨆ w : Fin (k + 1) → Fin m, maxRowSum (wordProduct A w)) ^
    (1 / ((k + 1 : ℕ) : ℝ))

def HasFinitenessProperty {n m : ℕ} (A : Fin m → Square n) : Prop :=
  ∃ (k : ℕ) (w : Fin (k+1) → Fin m), spectralRadius (wordProduct A w) =
    jointSpectralRadius A ^ (k+1)

def BinaryJSRFinitenessConjecture : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (A : Fin 2 → Square n),
    (∀ a i j, A a i j = 0 ∨ A a i j = 1) → HasFinitenessProperty A

def RationalJSRFinitenessConjecture : Prop :=
  ∀ (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (A : Fin m → Matrix (Fin n) (Fin n) ℚ),
    HasFinitenessProperty (fun a => (A a).map Rat.cast)

end Conjectures.JointSpectralRadiusFiniteness
