import ControlPaperLib.DigitalImplementation.EventAndQuantization
import ControlPaperLib.Foundations.Dynamics
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace ComparatorChallenges.ObserverSafetySeparation

open ControlPaperLib.DigitalImplementation Set Filter
open scoped Matrix Topology

private abbrev SignalSpace (n : ℕ) := Fin n → ℝ
private abbrev Coeff (rows cols : ℕ) := Matrix (Fin rows) (Fin cols) ℝ

private def quadraticCertificate {n m : ℕ} (weight : Coeff n n)
    (field : SignalSpace n → SignalSpace m → SignalSpace n)
    (lo hi rate gain : ℝ) : Prop :=
  weightᵀ = weight ∧ ∀ z, let stored := z ⬝ᵥ (weight *ᵥ z)
    stored ∈ Icc (lo * ‖z‖ ^ 2) (hi * ‖z‖ ^ 2) ∧
      ∀ disturbance, 2 * ((weight *ᵥ z) ⬝ᵥ field z disturbance) ≤
        -rate * stored + gain * ‖disturbance‖ ^ 2

def observer_iss_error_bound_with_quantization : Prop :=
  ∀ (n m : ℕ) (plant : Coeff n n) (output : Coeff m n) (injection : Coeff n m)
    (weight : Coeff n n) (lo hi rate gain : ℝ),
    let field := fun z w => (plant - injection * output) *ᵥ z - injection *ᵥ w
    0 < lo → 0 < hi → 0 < rate → 0 ≤ gain → quadraticCertificate weight field lo hi rate gain →
    ∀ (quantizer : UniformQuantizerSpec) (noiseCap : ℝ) (noise : ℝ → SignalSpace m)
      (state estimate : ℝ → SignalSpace n),
      let error := fun t => state t - estimate t
      let innovation := fun t => let ideal := output *ᵥ state t
                                 quantizeVec quantizer (ideal + noise t) - ideal
      let cap := quantizer.step / 2 + noiseCap
      let offset := (gain / rate) * cap ^ 2
      0 ≤ noiseCap → (∀ t ∈ Ici 0, ‖noise t‖ ≤ noiseCap) →
      (∀ t ∈ Ici 0, HasDerivWithinAt error (field (error t) (innovation t)) (Ici 0) t) →
      ∀ t ∈ Ici 0, ‖innovation t‖ ≤ cap ∧
        lo * ‖error t‖ ^ 2 ≤ Real.exp (-rate * t) * hi * ‖error 0‖ ^ 2 + offset ∧
        ∀ radius ≥ ‖error 0‖, ‖error t‖ ≤ Real.sqrt ((hi * radius ^ 2 + offset) / lo)

/-- Across each sampling interval the plant uses the command from the most
recent reception, including in the bound on the speed of the plant. -/
private def heldTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (state : ℝ → E) (field : E → ℝ → E) (tick command : ℕ → ℝ)
    (received : ℕ → Bool) (speed : ℝ) : Prop :=
  ContinuousOn state (Ici 0) ∧ ∀ j, let segment := Icc (tick j) (tick (j + 1))
    ∀ t ∈ segment, let velocity := field (state t) (command (lastReceivedIndex received j))
                   ‖velocity‖ ≤ speed ∧ HasDerivWithinAt state velocity segment t

def observer_based_cbf_safety_separation_with_dropouts : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (barrier feedback : E → ℝ) (field : E → ℝ → E) (actuator : InputSaturationSpec)
    (decay stateLip inputLip feedbackLip : ℝ),
    let residual := fun z u => fderiv ℝ barrier z (field z u) + decay * barrier z
    Differentiable ℝ barrier → 0 < decay → 0 ≤ stateLip → 0 ≤ inputLip → 0 ≤ feedbackLip →
    (∀ a b, |feedback a - feedback b| ≤ feedbackLip * ‖a - b‖) →
    (∀ u v, IsWithinSaturation actuator u → IsWithinSaturation actuator v →
      ∀ a b, |residual a u - residual b v| ≤ stateLip * ‖a - b‖ + inputLip * |u - v|) →
    ∀ (grid : SamplingSpec) (loss : PacketDropoutSpec) (received : ℕ → Bool)
      (estimate state : ℝ → E) (speed radius : ℝ),
      let tick := fun j : ℕ => (j : ℝ) * grid.period
      let command := fun j => clampSat actuator (feedback (estimate (tick j)))
      let longest := tick (loss.maxConsecutive + 1)
      0 ≤ speed → 0 ≤ radius → HasBoundedDropouts received loss →
      heldTrajectory state field tick command received speed →
      (∀ t ∈ Ici 0, ‖state t - estimate t‖ ≤ radius) →
      (∀ j, received j = true →
        stateLip * (speed * longest + radius) ≤ residual (estimate (tick j)) (command j)) →
      0 ≤ barrier (state 0) → ∀ t ∈ Ici 0, 0 ≤ barrier (state t)

def observer_cbf_violation_under_insufficient_margin_counterexample : Prop :=
  let state := fun t : ℝ => 1 + 2 * Real.exp (-t / 2) - 2 * Real.exp (-t)
  let bias := fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-t / 2)
  let estimate := fun t => state t - bias t
  let feedback := fun z : ℝ => 1 - 2 * z
  let witness := 2 * Real.log 2
  (state 0 = 1 ∧ estimate 0 = 1 / 2 ∧ 1 - state 0 = 0) ∧
    (∀ z, z + feedback z = 1 - z) ∧
    (∀ t ∈ Ici 0, let applied := feedback (estimate t)
                  let error := state t - estimate t
                  error = bias t ∧ HasDerivAt state (state t + applied) t ∧
                    HasDerivAt estimate (estimate t + applied + (3 / 2 : ℝ) * error) t) ∧
    Tendsto (fun t => state t - estimate t) atTop (𝓝 0) ∧ HasDerivAt state 1 0 ∧
    (∀ t > 0, 1 < state t) ∧ 0 < witness ∧ state witness = 3 / 2

end ComparatorChallenges.ObserverSafetySeparation
