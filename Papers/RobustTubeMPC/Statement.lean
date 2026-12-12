import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.CertificateCheckers.Core
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

namespace Papers.RobustTubeMPC

open Set Filter ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

structure TubeData (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  K : Matrix (Fin m) (Fin n) ℝ
  Wset : Set (Vec n)
  Z : Set (Vec n)
  Xset : Set (Vec n)
  Uset : Set (Vec m)
  Xf : Set (Vec n)
  κf : Vec n → Vec m

variable {n m N : ℕ}

noncomputable def nominal (d : TubeData n m) (z : Vec n) (v : Vec m) : Vec n :=
  d.A *ᵥ z + d.B *ᵥ v

def Xtight (d : TubeData n m) := pontryaginDiff d.Xset d.Z
def Utight (d : TubeData n m) := pontryaginDiff d.Uset ((d.K *ᵥ ·) '' d.Z)

def TubeHypotheses (d : TubeData n m) : Prop :=
  IsRobustPositivelyInvariant (fun e w => (d.A + d.B * d.K) *ᵥ e + w) d.Wset d.Z ∧
  d.Xf ⊆ Xtight d ∧ ∀ z ∈ d.Xf, d.κf z ∈ Utight d ∧ nominal d z (d.κf z) ∈ d.Xf

structure NominalPlan (n m N : ℕ) where
  z : Fin (N + 1) → Vec n
  v : Fin N → Vec m

def IsFeasibleNominalPlan (d : TubeData n m) (p : NominalPlan n m N) : Prop :=
  (∀ i : Fin N, p.z i.castSucc ∈ Xtight d ∧ p.v i ∈ Utight d ∧
    p.z i.succ = nominal d (p.z i.castSucc) (p.v i)) ∧ p.z (Fin.last N) ∈ d.Xf

/-- A positive horizon gives both a first move and a first predicted successor. -/
noncomputable def shiftedPlan (d : TubeData n m) (p : NominalPlan n m (N + 1)) :
    NominalPlan n m (N + 1) :=
  let last := p.z (Fin.last (N + 1))
  ⟨Fin.lastCases (nominal d last (d.κf last)) (fun i => p.z i.succ),
   Fin.lastCases (d.κf last) (fun i => p.v i.succ)⟩

noncomputable def applied (d : TubeData n m) (x : Vec n) (p : NominalPlan n m (N + 1)) :=
  p.v 0 + d.K *ᵥ (x - p.z 0)

def TubeMPCStep (d : TubeData n m) (p : NominalPlan n m (N + 1))
    (x xNext w : Vec n) (u : Vec m) : Prop :=
  IsFeasibleNominalPlan d p ∧ x - p.z 0 ∈ d.Z ∧
  u = applied d x p ∧ xNext = nominal d x u + w

def tubeMPC_recursive_feasibility_and_constraint_satisfaction : Prop :=
  ∀ (n m N : ℕ) (d : TubeData n m), TubeHypotheses d →
    ∀ (p₀ : NominalPlan n m (N + 1)) (x₀ : Vec n),
    IsFeasibleNominalPlan d p₀ → x₀ - p₀.z 0 ∈ d.Z →
    (IsFeasibleNominalPlan d (shiftedPlan d p₀) ∧
      ∀ w ∈ d.Wset, (nominal d x₀ (applied d x₀ p₀) + w) - p₀.z 1 ∈ d.Z) ∧
    ∀ w : ℕ → Vec n, (∀ k, w k ∈ d.Wset) →
      ∃ (p : ℕ → NominalPlan n m (N + 1)) (x : ℕ → Vec n) (u : ℕ → Vec m),
        p 0 = p₀ ∧ x 0 = x₀ ∧ ∀ k,
          TubeMPCStep d (p k) (x k) (x (k + 1)) (w k) (u k) ∧
          x k ∈ d.Xset ∧ u k ∈ d.Uset

noncomputable def planCost (ℓ : Vec n → Vec m → ℝ) (Vf : Vec n → ℝ)
    (p : NominalPlan n m N) : ℝ :=
  (∑ i : Fin N, ℓ (p.z i.castSucc) (p.v i)) + Vf (p.z (Fin.last N))

def tubeMPC_nominal_lyapunov_descent_and_ultimate_bound : Prop :=
  ∀ (n m N : ℕ) (d : TubeData n m) (ℓ : Vec n → Vec m → ℝ) (Vf : Vec n → ℝ)
    (c₁ : ℝ), TubeHypotheses d → 0 < c₁ →
    (∀ z ∈ Xtight d, ∀ v ∈ Utight d, c₁ * ‖z‖ ^ 2 ≤ ℓ z v) →
    (∀ z ∈ d.Xf, 0 ≤ Vf z ∧ Vf (nominal d z (d.κf z)) - Vf z ≤ -ℓ z (d.κf z)) →
    ∀ (p : ℕ → NominalPlan n m (N + 1)) (x w : ℕ → Vec n) (u : ℕ → Vec m),
      (∀ k, w k ∈ d.Wset ∧ TubeMPCStep d (p k) (x k) (x (k + 1)) (w k) (u k)) →
      let J := planCost ℓ Vf
      (∀ k, J (p (k + 1)) ≤ J (shiftedPlan d (p k))) →
      (∀ k, J (p (k + 1)) - J (p k) ≤ -ℓ ((p k).z 0) ((p k).v 0) ∧
        -ℓ ((p k).z 0) ((p k).v 0) ≤ -(c₁ * ‖(p k).z 0‖ ^ 2)) ∧
      Summable (fun k => c₁ * ‖(p k).z 0‖ ^ 2) ∧
      (∑' k, c₁ * ‖(p k).z 0‖ ^ 2) ≤ J (p 0) ∧
      Tendsto (fun k => (p k).z 0) atTop (𝓝 0) ∧
      ∀ rZ : ℝ, d.Z ⊆ Metric.closedBall 0 rZ →
        ∀ ε > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x k‖ ≤ rZ + ε

/-- Scalar integrator, zero input, nominal initial state on the upper face. -/
def nominal_mpc_constraint_violation_without_tightening : Prop :=
  ∀ wBar : ℝ, 0 < wBar →
    let Xset := Icc (-1 : ℝ) 1
    let singletonError : Set ℝ := {0}
    let f := fun (x u w : ℝ) => x + u + w
    let z := discreteFlow f 1 (fun _ => 0) (fun _ => 0)
    let x := discreteFlow f 1 (fun _ => 0) (fun _ => wBar)
    pontryaginDiff Xset singletonError = Xset ∧ x 0 = 1 ∧
      (∀ k, z k ∈ Xset) ∧ x 1 = 1 + wBar ∧ 1 < |x 1|

def doubleIntegratorCert : RatLDLT 2 where
  A := !![11, 5; 5, 7/2]
  L := !![1, 0; 5/11, 1]
  d := ![11, 27/22]

noncomputable def energy (e : Vec 2) := e ⬝ᵥ (doubleIntegratorCert.realMatrix *ᵥ e)

noncomputable def doubleIntegrator : TubeData 2 1 where
  A := !![1, 1; 0, 1]
  B := !![1/2; 1]
  K := !![-1, -3/2]
  Wset := {w | energy w ≤ 1/16}
  Z := {e | energy e ≤ 1}
  Xset := {x | ∀ i, |x i| ≤ 2}
  Uset := {u | ∀ i, |u i| ≤ 4}
  Xf := {0}
  κf := fun _ => 0

noncomputable def initialPlan : NominalPlan 2 1 1 :=
  ⟨![![1/8, -1/4], 0], ![![1/4]]⟩

/-- The nilpotent feedback, Young estimate, tightened boxes and nonzero
initial pair are all obligations on the displayed data. -/
def tubeMPC_rational_certified_double_integrator : Prop :=
  let d := doubleIntegrator
  let F := d.A + d.B * d.K
  let ρ : ℚ := 1/2
  let η : ℚ := 1
  let r : ℚ := 1
  let wBound : ℚ := 1/16
  let x₀ : Vec 2 := ![1/4, -1/4]
  doubleIntegratorCert.verify = true ∧ doubleIntegratorCert.realMatrix.PosDef ∧
    F * F = 0 ∧ 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ e, energy (F *ᵥ e) ≤ (ρ : ℝ) ^ 2 * energy e) ∧
    (1 + η) * (ρ ^ 2 * r) + (1 + 1/η) * wBound < r ∧
    TubeHypotheses d ∧ (0 : Vec 2) ∈ Xtight d ∧ (0 : Vec 1) ∈ Utight d ∧
    IsFeasibleNominalPlan d initialPlan ∧ x₀ - initialPlan.z 0 ∈ d.Z

end Papers.RobustTubeMPC
