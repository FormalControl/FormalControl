import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.DigitalImplementation.EventAndQuantization
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace Papers.ObserverSafetySeparation

open Set ControlPaperLib.Foundations ControlPaperLib.DigitalImplementation
open scoped Matrix Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Uniform state-error radius obtained from the quadratic comparison estimate. -/
noncomputable def observerErrorRadius (q : UniformQuantizerSpec)
    (vBar e₀Bar α₁ α₂ lam β : ℝ) : ℝ :=
  Real.sqrt ((α₂ * e₀Bar ^ 2 + (β / lam) * (q.step / 2 + vBar) ^ 2) / α₁)

/-- The common plant input cancels in the Luenberger error equation. The quadratic
certificate is imposed on its vector field, before any trajectory estimate. -/
def observer_iss_error_bound_with_quantization : Prop :=
  ∀ (n m : ℕ) (A P : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) (x xhat : ℝ → Vec n) (v : ℝ → Vec m)
    (q : UniformQuantizerSpec) (vBar α₁ α₂ lam β : ℝ),
    let e := fun t => x t - xhat t
    let yMeas := fun t => quantizeVec q (C *ᵥ x t + v t)
    let η := fun t => yMeas t - C *ᵥ x t
    let F := fun (z : Vec n) (w : Vec m) => (A - L * C) *ᵥ z - L *ᵥ w
    let V := fun z : Vec n => z ⬝ᵥ (P *ᵥ z)
    0 ≤ vBar → 0 < α₁ → 0 < α₂ → 0 < lam → 0 ≤ β →
    (∀ t ≥ 0, ‖v t‖ ≤ vBar) → Pᵀ = P →
    (∀ z, α₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ α₂ * ‖z‖ ^ 2) →
    (∀ z w, 2 * ((P *ᵥ z) ⬝ᵥ (F z w)) ≤ -lam * V z + β * ‖w‖ ^ 2) →
    IsControlledSolutionIci F η (e 0) e →
    (∀ t ≥ 0, ‖η t‖ ≤ q.step / 2 + vBar ∧
      α₁ * ‖e t‖ ^ 2 ≤ Real.exp (-lam * t) * α₂ * ‖e 0‖ ^ 2 +
        (β / lam) * (q.step / 2 + vBar) ^ 2) ∧
    ∀ e₀Bar : ℝ, ‖e 0‖ ≤ e₀Bar →
      ∀ t ≥ 0, ‖e t‖ ≤ observerErrorRadius q vBar e₀Bar α₁ α₂ lam β

/-- An observer supplying the preceding uniform error bound can be used directly
with its radius as eBar. The margin is checked only when a packet arrives.
Both residuals use the same clamped input throughout the ensuing hold. -/
def observer_based_cbf_safety_separation_with_dropouts : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : SamplingSpec) (d : PacketDropoutSpec) (received : ℕ → Bool)
    (sat : InputSaturationSpec) (f : E → ℝ → E) (k h : E → ℝ) (Dh : E → E →L[ℝ] ℝ)
    (x xhat : ℝ → E) (γ Lx Lu K M eBar : ℝ),
    let sample := fun j : ℕ => (j : ℝ) * s.period
    let held := fun j : ℕ => clampSat sat (k (xhat (sample j)))
    let residual := fun z u => Dh z (f z u) + γ * h z
    let maxAge := ((d.maxConsecutive + 1 : ℕ) : ℝ) * s.period
    HasBoundedDropouts received d → 0 ≤ h (x 0) → 0 < γ →
    0 ≤ Lx → 0 ≤ Lu → 0 ≤ K → 0 ≤ M → 0 ≤ eBar →
    (∀ z, HasFDerivAt h (Dh z) z) →
    (∀ z w, |k z - k w| ≤ K * ‖z - w‖) →
    (∀ z w u u', IsWithinSaturation sat u → IsWithinSaturation sat u' →
      |residual z u - residual w u'| ≤ Lx * ‖z - w‖ + Lu * |u - u'|) →
    (∀ t ≥ 0, ‖x t - xhat t‖ ≤ eBar) → ContinuousOn x (Ici 0) →
    (∀ j : ℕ, let I := Icc (sample j) (sample (j + 1))
              let u := held (lastReceivedIndex received j)
              ∀ t ∈ I, HasDerivWithinAt x (f (x t) u) I t ∧ ‖f (x t) u‖ ≤ M) →
    (∀ j : ℕ, received j = true →
      Lx * (M * maxAge + eBar) ≤ residual (xhat (sample j)) (held j)) →
    ∀ t ≥ 0, 0 ≤ h (x t)

/-- On the safety boundary, the true-state feedback has zero CBF residual.
With observer gain 3/2, the error decays at rate 1/2 while the plant exits at once. -/
def observer_cbf_violation_under_insufficient_margin_counterexample : Prop :=
  let f := fun (z u : ℝ) => z + u
  let h := fun z : ℝ => 1 - z
  let k := fun z : ℝ => 1 - 2 * z
  let x := fun t : ℝ => 1 + 2 * Real.exp (-t / 2) - 2 * Real.exp (-t)
  let xhat := fun t : ℝ => x t - (1 / 2 : ℝ) * Real.exp (-t / 2)
  let u := fun t => k (xhat t)
  (∀ z, -f z (k z) + h z = 0) ∧ x 0 = 1 ∧ xhat 0 = 1 / 2 ∧
    (∀ t ≥ 0, HasDerivAt x (f (x t) (u t)) t ∧
      HasDerivAt xhat (f (xhat t) (u t) + (3 / 2 : ℝ) * (x t - xhat t)) t ∧
      x t - xhat t = (1 / 2 : ℝ) * Real.exp (-t / 2)) ∧
    Filter.Tendsto (fun t => x t - xhat t) Filter.atTop (𝓝 0) ∧
    h (x 0) = 0 ∧ HasDerivAt x 1 0 ∧ (∀ t > 0, h (x t) < 0) ∧
    0 < 2 * Real.log 2 ∧ h (x (2 * Real.log 2)) = -(1 / 2 : ℝ)

end Papers.ObserverSafetySeparation
