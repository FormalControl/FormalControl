import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.CertificateCheckers.Core
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

namespace ComparatorChallenges.RobustTubeMPC

open Set Filter ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators Topology

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev M (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
private abbrev Plan (n m h : ℕ) := (Fin (h + 1) → V n) × (Fin h → V m)

variable {n m h : ℕ}

private def feasible (f : V n → V m → V n) (S : Set (V n)) (T : Set (V m))
    (terminal : Set (V n)) (q : Plan n m h) : Prop :=
  q.1 (Fin.last h) ∈ terminal ∧ ∀ i : Fin h, q.1 i.succ = f (q.1 i.castSucc) (q.2 i) ∧
    q.1 i.castSucc ∈ S ∧ q.2 i ∈ T

private def shift (f : V n → V m → V n) (g : V n → V m) (q : Plan n m (h + 1)) :
    Plan n m (h + 1) :=
  let endState := q.1 (Fin.last (h + 1))
  (Fin.lastCases (f endState (g endState)) (q.1 ∘ Fin.succ),
   Fin.lastCases (g endState) (q.2 ∘ Fin.succ))

private noncomputable def feedback (K : M m n) (q : Plan n m (h + 1)) (y : V n) :=
  q.2 0 + K *ᵥ (y - q.1 0)

def tubeMPC_recursive_feasibility_and_constraint_satisfaction : Prop :=
  ∀ (n m h : ℕ) (A : M n n) (B : M n m) (K : M m n)
    (W Z X F : Set (V n)) (U : Set (V m)) (g : V n → V m),
    let f := fun z v => A *ᵥ z + B *ᵥ v
    let S := pontryaginDiff X Z
    let T := pontryaginDiff U ((K *ᵥ ·) '' Z)
    let ok := feasible (h := h + 1) f S T F
    IsRobustPositivelyInvariant (fun e w => (A + B * K) *ᵥ e + w) W Z →
    F ⊆ S → (∀ z ∈ F, g z ∈ T ∧ f z (g z) ∈ F) →
    ∀ (q : Plan n m (h + 1)) (a : V n), ok q → a - q.1 0 ∈ Z →
      (ok (shift f g q) ∧ ∀ b ∈ W, f a (feedback K q a) + b - q.1 1 ∈ Z) ∧
      ∀ b : ℕ → V n, (∀ k, b k ∈ W) →
        ∃ (path : ℕ → Plan n m (h + 1)) (y : ℕ → V n) (u : ℕ → V m),
          path 0 = q ∧ y 0 = a ∧ ∀ k, ok (path k) ∧ y k - (path k).1 0 ∈ Z ∧
            u k = feedback K (path k) (y k) ∧ y (k + 1) = f (y k) (u k) + b k ∧
            y k ∈ X ∧ u k ∈ U

private noncomputable def cost (l : V n → V m → ℝ) (vEnd : V n → ℝ) (q : Plan n m h) :=
  (∑ i : Fin h, l (q.1 i.castSucc) (q.2 i)) + vEnd (q.1 (Fin.last h))

def tubeMPC_nominal_lyapunov_descent_and_ultimate_bound : Prop :=
  ∀ (n m h : ℕ) (A : M n n) (B : M n m) (K : M m n)
    (W Z X F : Set (V n)) (U : Set (V m)) (g : V n → V m)
    (l : V n → V m → ℝ) (vEnd : V n → ℝ) (c : ℝ),
    let f := fun z v => A *ᵥ z + B *ᵥ v
    let S := pontryaginDiff X Z
    let T := pontryaginDiff U ((K *ᵥ ·) '' Z)
    IsRobustPositivelyInvariant (fun e w => (A + B * K) *ᵥ e + w) W Z →
    F ⊆ S → (∀ z ∈ F, g z ∈ T ∧ f z (g z) ∈ F) → 0 < c →
    (∀ z ∈ S, ∀ v ∈ T, c * ‖z‖ ^ 2 ≤ l z v) →
    (∀ z ∈ F, 0 ≤ vEnd z ∧ vEnd (f z (g z)) - vEnd z ≤ -l z (g z)) →
    ∀ (path : ℕ → Plan n m (h + 1)) (y b : ℕ → V n) (u : ℕ → V m),
      (∀ k, feasible f S T F (path k) ∧ b k ∈ W ∧ y k - (path k).1 0 ∈ Z ∧
        u k = feedback K (path k) (y k) ∧ y (k + 1) = f (y k) (u k) + b k) →
      let J := cost l vEnd
      let z := fun k => (path k).1 0
      let loss := fun k => c * ‖z k‖ ^ 2
      (∀ k, J (path (k + 1)) ≤ J (shift f g (path k))) →
      (∀ k, J (path (k + 1)) - J (path k) ≤ -l (z k) ((path k).2 0) ∧
        -l (z k) ((path k).2 0) ≤ -loss k) ∧
      Summable loss ∧ (∑' k, loss k) ≤ J (path 0) ∧ Tendsto z atTop (𝓝 0) ∧
      ∀ R : ℝ, Z ⊆ Metric.closedBall 0 R →
        ∀ ε > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖y k‖ ≤ R + ε

def nominal_mpc_constraint_violation_without_tightening : Prop :=
  ∀ δ : ℝ, 0 < δ →
    let plant := fun (x u w : ℝ) => x + u + w
    let X := Icc (-1 : ℝ) 1
    ∃ z x : ℕ → ℝ, IsDiscreteSolution plant 1 (fun _ => 0) (fun _ => 0) z ∧
      IsDiscreteSolution plant 1 (fun _ => 0) (fun _ => δ) x ∧
      pontryaginDiff X ({0} : Set ℝ) = X ∧ (∀ k, z k ∈ X) ∧
      x 1 = 1 + δ ∧ 1 < |x 1|

def tubeMPC_rational_certified_double_integrator : Prop :=
  let A : M 2 2 := !![1, 1; 0, 1]
  let B : M 2 1 := !![1/2; 1]
  let K : M 1 2 := !![-1, -3/2]
  let H := A + B * K
  let f := fun z v => A *ᵥ z + B *ᵥ v
  let X : Set (V 2) := {z | ∀ i, |z i| ≤ 2}
  let U : Set (V 1) := {v | ∀ i, |v i| ≤ 4}
  let F : Set (V 2) := {0}
  let q : Plan 2 1 1 := (![![1/8, -1/4], 0], ![![1/4]])
  let a : V 2 := ![1/4, -1/4]
  let ρ : ℚ := 1/2
  let η : ℚ := 1
  let r : ℚ := 1
  let wBound : ℚ := 1/16
  ∃ P : RatLDLT 2, P.A = !![11, 5; 5, 7/2] ∧ P.L = !![1, 0; 5/11, 1] ∧
    P.d = ![11, 27/22] ∧ P.verify = true ∧ P.realMatrix.PosDef ∧
    let Vp := fun e => e ⬝ᵥ (P.realMatrix *ᵥ e)
    let Z := {e | Vp e ≤ (r : ℝ)}
    let W := {w | Vp w ≤ (wBound : ℝ)}
    let S := pontryaginDiff X Z
    let T := pontryaginDiff U ((K *ᵥ ·) '' Z)
    H * H = 0 ∧ 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ e, Vp (H *ᵥ e) ≤ (ρ : ℝ) ^ 2 * Vp e) ∧
      (1 + η) * (ρ ^ 2 * r) + (1 + 1/η) * wBound < r ∧
      IsRobustPositivelyInvariant (fun e w => H *ᵥ e + w) W Z ∧
      F ⊆ S ∧ (∀ z ∈ F, (0 : V 1) ∈ T ∧ f z 0 ∈ F) ∧
      (0 : V 2) ∈ S ∧ (0 : V 1) ∈ T ∧ feasible f S T F q ∧ a - q.1 0 ∈ Z

end ComparatorChallenges.RobustTubeMPC
