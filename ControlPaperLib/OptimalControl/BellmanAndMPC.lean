import ControlPaperLib.Foundations.GronwallAndComparison
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Finite-horizon optimal control, receding-horizon descent, and discrete LQR -/

set_option autoImplicit false

namespace ControlPaperLib.OptimalControl

open scoped BigOperators Topology
open Filter Matrix

variable {E U : Type*} {N : ℕ}

/-- States at times zero through the horizon, driven by the given controls. -/
def rollout (f : E → U → E) (x₀ : E) (u : Fin N → U) : Fin (N + 1) → E :=
  Fin.induction (motive := fun _ => E) x₀ (fun i x => f x (u i))

@[simp] theorem rollout_zero (f : E → U → E) (x₀ : E) (u : Fin N → U) :
    rollout f x₀ u 0 = x₀ := rfl

@[simp] theorem rollout_succ (f : E → U → E) (x₀ : E) (u : Fin N → U) (i : Fin N) :
    rollout f x₀ u i.succ = f (rollout f x₀ u i.castSucc) (u i) :=
  Fin.induction_succ ..

/-- Sum of stage costs and the cost of the final state. -/
noncomputable def finiteHorizonCost (f : E → U → E) (stageCost : E → U → ℝ)
    (termCost : E → ℝ) (x₀ : E) (u : Fin N → U) : ℝ :=
  (∑ i, stageCost (rollout f x₀ u i.castSucc) (u i)) + termCost (rollout f x₀ u (Fin.last N))

section MPC

variable (f : E → U → E) (κf : E → U) (x₀ : E) (u : Fin (N + 1) → U)

/-- Drop the applied control and append terminal feedback at the old final state. -/
def shiftControl : Fin (N + 1) → U :=
  Fin.snoc (α := fun _ => U) (fun i => u i.succ) (κf (rollout f x₀ u (Fin.last (N + 1))))

/-- The shared states agree, and the new terminal state takes one terminal feedback step. -/
theorem rollout_shiftControl :
    (∀ i : Fin (N + 1), rollout f (f x₀ (u 0)) (shiftControl f κf x₀ u) i.castSucc =
      rollout f x₀ u i.succ) ∧
    rollout f (f x₀ (u 0)) (shiftControl f κf x₀ u) (Fin.last (N + 1)) =
      f (rollout f x₀ u (Fin.last (N + 1))) (κf (rollout f x₀ u (Fin.last (N + 1)))) := by
  have shared (i : Fin (N + 1)) : rollout f (f x₀ (u 0)) (shiftControl f κf x₀ u) i.castSucc =
      rollout f x₀ u i.succ := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← Fin.succ_castSucc, rollout_succ, ih, rollout_succ f x₀ u j.succ,
        shiftControl, Fin.snoc_castSucc, Fin.succ_castSucc]
  refine ⟨shared, ?_⟩
  change rollout _ _ _ (Fin.last N).succ = _
  rw [rollout_succ, shared, shiftControl, Fin.snoc_last]
  rfl

/-- Each stage satisfies the state and input constraints, and the final state is terminally feasible. -/
def IsFeasiblePlan (f : E → U → E) (Xset : Set E) (Uset : Set U) (Xf : Set E)
    (x₀ : E) (u : Fin N → U) : Prop :=
  (∀ i, rollout f x₀ u i.castSucc ∈ Xset ∧ u i ∈ Uset) ∧ rollout f x₀ u (Fin.last N) ∈ Xf

variable {f κf x₀ u} {Xset Xf : Set E} {Uset : Set U}

theorem mpc_shift_feasible (hsub : Xf ⊆ Xset)
    (hinv : ∀ z ∈ Xf, κf z ∈ Uset ∧ f z (κf z) ∈ Xf)
    (hu : IsFeasiblePlan f Xset Uset Xf x₀ u) :
    IsFeasiblePlan f Xset Uset Xf (f x₀ (u 0)) (shiftControl f κf x₀ u) := by
  obtain ⟨shared, terminal⟩ := rollout_shiftControl f κf x₀ u
  refine ⟨fun i => ?_, terminal ▸ (hinv _ hu.2).2⟩
  rw [shared]
  induction i using Fin.lastCases with
  | last => exact ⟨hsub hu.2, by simpa only [shiftControl, Fin.snoc_last] using (hinv _ hu.2).1⟩
  | cast j => simpa only [Fin.succ_castSucc, shiftControl, Fin.snoc_castSucc] using hu.1 j.succ

variable {stageCost : E → U → ℝ} {termCost : E → ℝ}

theorem mpc_shift_cost_descent (hterminal : rollout f x₀ u (Fin.last (N + 1)) ∈ Xf)
    (hdec : ∀ z ∈ Xf, termCost (f z (κf z)) - termCost z ≤ -stageCost z (κf z)) :
    finiteHorizonCost f stageCost termCost (f x₀ (u 0)) (shiftControl f κf x₀ u) ≤
      finiteHorizonCost f stageCost termCost x₀ u - stageCost x₀ (u 0) := by
  obtain ⟨shared, terminal⟩ := rollout_shiftControl f κf x₀ u
  unfold finiteHorizonCost
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => stageCost (rollout f x₀ u i.castSucc) (u i))]
  simp only [shared, terminal]
  simp only [shiftControl, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero, rollout_zero]
  linarith only [hdec _ hterminal]

/-- Any update no more expensive than the shifted plan inherits its Lyapunov descent. -/
theorem mpc_receding_horizon_convergence [SeminormedAddCommGroup E]
    {x : ℕ → E} {plans : ℕ → Fin (N + 1) → U} {c : ℝ} (hc : 0 < c)
    (hstage : ∀ z v, 0 ≤ stageCost z v) (hterm : ∀ z, 0 ≤ termCost z)
    (hcoercive : ∀ z v, c * ‖z‖ ^ 2 ≤ stageCost z v)
    (hterminal : ∀ k, rollout f (x k) (plans k) (Fin.last (N + 1)) ∈ Xf)
    (hdec : ∀ z ∈ Xf, termCost (f z (κf z)) - termCost z ≤ -stageCost z (κf z))
    (hstep : ∀ k, x (k + 1) = f (x k) (plans k 0))
    (hupdate : ∀ k, finiteHorizonCost f stageCost termCost (x (k + 1)) (plans (k + 1)) ≤
      finiteHorizonCost f stageCost termCost (x (k + 1)) (shiftControl f κf (x k) (plans k))) :
    Tendsto (fun k => ‖x k‖) atTop (𝓝 0) := by
  let J k := finiteHorizonCost f stageCost termCost (x k) (plans k)
  have hJ (k) : 0 ≤ J k :=
    add_nonneg (Finset.sum_nonneg fun _ _ => hstage _ _) (hterm _)
  have descent (k) : J (k + 1) + c * ‖x k‖ ^ 2 ≤ J k := by
    have shifted := mpc_shift_cost_descent (hterminal k) hdec
    rw [← hstep k] at shifted
    dsimp only [J]
    linarith only [(hupdate k).trans shifted, hcoercive (x k) (plans k 0)]
  have h := Foundations.discrete_tendsto_zero_of_lyapunov_descent hJ hc
    (fun k => sq_nonneg ‖x k‖) descent
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

end MPC

section Bellman

variable {f : E → U → E} {stageCost : E → U → ℝ} {termCost : E → ℝ}
  {V : Fin (N + 1) → E → ℝ}

private theorem sum_value_differences (v : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, (v i.castSucc - v i.succ) = v 0 - v (Fin.last N) := by
  rw [Finset.sum_sub_distrib]
  linarith only [(Fin.sum_univ_castSucc v).symm.trans (Fin.sum_univ_succ v)]

theorem bellman_verification_lower_bound (hterm : ∀ x, V (Fin.last N) x ≤ termCost x)
    (hbell : ∀ (i : Fin N) x a, V i.castSucc x ≤ stageCost x a + V i.succ (f x a))
    (x₀ : E) (u : Fin N → U) : V 0 x₀ ≤ finiteHorizonCost f stageCost termCost x₀ u := by
  let v i := V i (rollout f x₀ u i)
  have h (i : Fin N) : v i.castSucc - v i.succ ≤ stageCost (rollout f x₀ u i.castSucc) (u i) := by
    simpa only [v, rollout_succ, sub_le_iff_le_add] using hbell i (rollout f x₀ u i.castSucc) (u i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [sum_value_differences] at hs
  dsimp only [v, rollout_zero] at hs
  unfold finiteHorizonCost
  linarith only [hs, hterm (rollout f x₀ u (Fin.last N))]

/-- The open-loop control sequence generated by applying a time-dependent policy along its trajectory. -/
def feedbackControl (f : E → U → E) (π : Fin N → E → U) (x₀ : E) (i : Fin N) : U :=
  π i (Fin.induction (motive := fun _ => E) x₀ (fun j x => f x (π j x)) i.castSucc)

theorem feedbackControl_eq (f : E → U → E) (π : Fin N → E → U) (x₀ : E) (i : Fin N) :
    feedbackControl f π x₀ i = π i (rollout f x₀ (feedbackControl f π x₀) i.castSucc) := by
  have states (j : Fin (N + 1)) :
      Fin.induction (motive := fun _ => E) x₀ (fun k x => f x (π k x)) j =
      rollout f x₀ (feedbackControl f π x₀) j := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [Fin.induction_succ, rollout_succ]
      exact congrArg₂ f ih rfl
  exact congrArg (π i) (states i.castSucc)

/-- A policy attaining a Bellman lower bound realizes the value and minimizes total cost. -/
theorem bellman_verification_optimal (π : Fin N → E → U)
    (hterm : ∀ x, V (Fin.last N) x = termCost x)
    (hbell : ∀ (i : Fin N) x a, V i.castSucc x ≤ stageCost x a + V i.succ (f x a))
    (hπ : ∀ (i : Fin N) x, V i.castSucc x = stageCost x (π i x) + V i.succ (f x (π i x)))
    (x₀ : E) :
    finiteHorizonCost f stageCost termCost x₀ (feedbackControl f π x₀) = V 0 x₀ ∧
    ∀ u : Fin N → U, finiteHorizonCost f stageCost termCost x₀ (feedbackControl f π x₀) ≤
      finiteHorizonCost f stageCost termCost x₀ u := by
  let u := feedbackControl f π x₀
  let v i := V i (rollout f x₀ u i)
  have h (i : Fin N) : v i.castSucc - v i.succ = stageCost (rollout f x₀ u i.castSucc) (u i) := by
    dsimp only [v]
    rw [rollout_succ, show u i = _ from feedbackControl_eq f π x₀ i]
    linarith only [hπ i (rollout f x₀ u i.castSucc)]
  have hs := sum_value_differences v
  simp only [h] at hs
  dsimp only [v, rollout_zero] at hs
  rw [hterm] at hs
  have heq : finiteHorizonCost f stageCost termCost x₀ u = V 0 x₀ := by
    unfold finiteHorizonCost
    linarith only [hs]
  exact ⟨heq, fun a => heq.le.trans (bellman_verification_lower_bound (fun z => (hterm z).le)
    hbell x₀ a)⟩

end Bellman

section LQR

variable {n m : ℕ}

noncomputable section

/-- Matrix of the quadratic input term in the discrete Riccati step. -/
def lqrInputWeight (R : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) := R + Bᵀ * P * B

/-- Feedback gain with the sign convention that the optimal input is directly `K *ᵥ x`. -/
def lqrGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (Sinv : Matrix (Fin m) (Fin m) ℝ) :=
  -(Sinv * (Bᵀ * P * A))

/-- Backward Riccati update from the next state's value matrix. -/
def lqrRiccatiUpdate (Q A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (Sinv : Matrix (Fin m) (Fin m) ℝ) :=
  Q + Aᵀ * P * A - Aᵀ * P * B * Sinv * Bᵀ * P * A

variable {Q A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {R Sinv : Matrix (Fin m) (Fin m) ℝ}

/-- The excess one-step cost is the input error weighted by the Riccati input matrix. -/
theorem lqr_bellman_completing_the_square (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hinv : lqrInputWeight R B P * Sinv = 1) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
    x ⬝ᵥ (lqrRiccatiUpdate Q A B P Sinv *ᵥ x) +
      (u - lqrGain A B P Sinv *ᵥ x) ⬝ᵥ (lqrInputWeight R B P *ᵥ (u - lqrGain A B P Sinv *ᵥ x)) := by
  let a := A *ᵥ x
  let d := Bᵀ *ᵥ (P *ᵥ a)
  let w := Sinv *ᵥ d
  let S := lqrInputWeight R B P
  have hS : Sᵀ = S := by simp [S, lqrInputWeight, transpose_mul, hR, hP, Matrix.mul_assoc]
  have hw : S *ᵥ w = d := by simp only [w, mulVec_mulVec, S, hinv, one_mulVec]
  have hgain : lqrGain A B P Sinv *ᵥ x = -w := by
    simp only [lqrGain, neg_mulVec, ← mulVec_mulVec, w, d, a]
  have hcross : w ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ d := by
    simpa only [hS, hw] using dotProduct_transpose_mulVec S w u
  have hdual (v : Fin m → ℝ) : v ⬝ᵥ d = (P *ᵥ a) ⬝ᵥ (B *ᵥ v) :=
    dotProduct_transpose_mulVec B v (P *ᵥ a)
  have hsym (v : Fin m → ℝ) : a ⬝ᵥ (P *ᵥ (B *ᵥ v)) = (B *ᵥ v) ⬝ᵥ (P *ᵥ a) := by
    simpa only [hP] using dotProduct_transpose_mulVec P a (B *ᵥ v)
  have hvalue : x ⬝ᵥ (lqrRiccatiUpdate Q A B P Sinv *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + a ⬝ᵥ (P *ᵥ a) - w ⬝ᵥ d := by
    simp only [lqrRiccatiUpdate, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
      ← mulVec_mulVec, dotProduct_transpose_mulVec]
    change _ + (P *ᵥ a) ⬝ᵥ a - (P *ᵥ (B *ᵥ w)) ⬝ᵥ a = _
    rw [dotProduct_comm (P *ᵥ a) a, dotProduct_comm (P *ᵥ (B *ᵥ w)) a, hsym, hdual,
      dotProduct_comm (B *ᵥ w)]
  have hinput : u ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (R *ᵥ u) + (B *ᵥ u) ⬝ᵥ (P *ᵥ (B *ᵥ u)) := by
    simp only [S, lqrInputWeight, add_mulVec, dotProduct_add, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ (B *ᵥ u))]
  rw [hvalue, hgain, sub_neg_eq_add]
  change _ + (a + B *ᵥ u) ⬝ᵥ (P *ᵥ (a + B *ᵥ u)) = _ + (u + w) ⬝ᵥ (S *ᵥ (u + w))
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hw, hcross, hinput, hsym, hdual,
    dotProduct_comm (P *ᵥ a) (B *ᵥ u)]
  ring

/-- At the Riccati gain the Bellman value is exact; every competing input costs at least as much. -/
theorem lqr_bellman_minimum (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hinv : lqrInputWeight R B P * Sinv = 1) (hpsd : (lqrInputWeight R B P).PosSemidef)
    (x : Fin n → ℝ) :
    let cost := fun u => x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))
    cost (lqrGain A B P Sinv *ᵥ x) = x ⬝ᵥ (lqrRiccatiUpdate Q A B P Sinv *ᵥ x) ∧
      ∀ u, cost (lqrGain A B P Sinv *ᵥ x) ≤ cost u := by
  dsimp only
  simp only [lqr_bellman_completing_the_square hP hR hinv, sub_self, mulVec_zero,
    zero_dotProduct, add_zero, true_and, le_add_iff_nonneg_right]
  intro u
  simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (u - lqrGain A B P Sinv *ᵥ x)

/-- A backward Riccati sequence gives the exact finite-horizon value and an optimal feedback plan. -/
theorem lqr_finite_horizon_optimal
    (values : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (inverses : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i : Fin N, (values i.succ)ᵀ = values i.succ) (hR : Rᵀ = R)
    (hinv : ∀ i : Fin N, lqrInputWeight R B (values i.succ) * inverses i = 1)
    (hpsd : ∀ i : Fin N, (lqrInputWeight R B (values i.succ)).PosSemidef)
    (hrec : ∀ i : Fin N, values i.castSucc = lqrRiccatiUpdate Q A B (values i.succ) (inverses i))
    (x₀ : Fin n → ℝ) :
    let f := fun x u => A *ᵥ x + B *ᵥ u
    let stage := fun x u => x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)
    let terminal := fun x => x ⬝ᵥ (values (Fin.last N) *ᵥ x)
    let π := fun (i : Fin N) x => lqrGain A B (values i.succ) (inverses i) *ᵥ x
    let plan := feedbackControl f π x₀
    finiteHorizonCost f stage terminal x₀ plan = x₀ ⬝ᵥ (values 0 *ᵥ x₀) ∧
      ∀ u : Fin N → Fin m → ℝ, finiteHorizonCost f stage terminal x₀ plan ≤
        finiteHorizonCost f stage terminal x₀ u := by
  dsimp only
  apply bellman_verification_optimal (V := fun i x => x ⬝ᵥ (values i *ᵥ x))
  · exact fun _ => rfl
  · intro i x u
    obtain ⟨heq, hmin⟩ := lqr_bellman_minimum (Q := Q) (A := A)
      (hP i) hR (hinv i) (hpsd i) x
    rw [hrec i]
    exact heq.ge.trans (hmin u)
  · intro i x
    rw [hrec i]
    exact (lqr_bellman_minimum (Q := Q) (A := A) (hP i) hR (hinv i) (hpsd i) x).1.symm

end

end LQR

end ControlPaperLib.OptimalControl
