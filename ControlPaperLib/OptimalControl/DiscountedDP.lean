import ControlPaperLib.OptimalControl.BellmanAndMPC
import Mathlib.Basic.Real.Pointwise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted deterministic dynamic programming

A discrete state topology makes every bounded real value function continuous.
The control set need only be nonempty for the Bellman equation and value iteration.
Finiteness enters when selecting minimizers and proving finite policy iteration.

Reference: D. P. Bertsekas, *Dynamic Programming and Optimal Control*, Vol. II,
4th edition, Chapter 1.
-/

set_option autoImplicit false

noncomputable section

namespace ControlPaperLib.OptimalControl

open Filter Topology BoundedContinuousFunction

/-- Deterministic transitions, uniformly bounded signed costs and a discount in [0, 1). -/
structure DiscountedModel (X U : Type*) where
  f : X → U → X
  c : X → U → ℝ
  γ : ℝ
  discount_nonneg : 0 ≤ γ
  discount_lt_one : γ < 1
  bound : ℝ
  cost_bound : ∀ x u, |c x u| ≤ bound

variable {X U : Type*} (D : DiscountedModel X U)

private theorem lowerBound_of_abs {ι : Type*} {g : ι → ℝ} {C : ℝ}
    (h : ∀ i, |g i| ≤ C) : BddBelow (Set.range g) :=
  ⟨-C, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (h i)).1⟩

private theorem norm_ciInf_le {ι : Type*} [Nonempty ι] {g : ι → ℝ} {C : ℝ}
    (h : ∀ i, |g i| ≤ C) : ‖⨅ i, g i‖ ≤ C := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_ciInf fun j => (abs_le.mp (h j)).1,
    (ciInf_le (lowerBound_of_abs h) i).trans (abs_le.mp (h i)).2⟩

section Operators

variable [TopologicalSpace X] [DiscreteTopology X]

omit [DiscreteTopology X] in
private theorem step_bound (V : X →ᵇ ℝ) (x : X) (u : U) :
    |D.c x u + D.γ * V (D.f x u)| ≤ D.bound + D.γ * ‖V‖ := by
  refine (abs_add_le _ _).trans (add_le_add (D.cost_bound x u) ?_)
  rw [abs_mul, abs_of_nonneg D.discount_nonneg, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm _) D.discount_nonneg

/-- One step with a prescribed stationary policy. -/
def policyBellmanOp (π : X → U) (V : X →ᵇ ℝ) : X →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => D.c x (π x) + D.γ * V (D.f x (π x)))
    continuous_of_discreteTopology (D.bound + D.γ * ‖V‖)
    fun x => by rw [Real.norm_eq_abs]; exact step_bound D V x (π x)

@[simp] theorem policyBellmanOp_apply (π : X → U) (V : X →ᵇ ℝ) (x : X) :
    policyBellmanOp D π V x = D.c x (π x) + D.γ * V (D.f x (π x)) := rfl

theorem policyBellmanOp_mono (π : X → U) : Monotone (policyBellmanOp D π) :=
  fun _ _ h x => add_le_add le_rfl (mul_le_mul_of_nonneg_left (h (D.f x (π x))) D.discount_nonneg)

omit [DiscreteTopology X] in
private theorem step_dist (V W : X →ᵇ ℝ) (x : X) (u : U) :
    dist (D.c x u + D.γ * V (D.f x u)) (D.c x u + D.γ * W (D.f x u)) ≤
      D.γ * dist V W := by
  rw [dist_add_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg D.discount_nonneg,
    ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_coe_le_dist _) D.discount_nonneg

theorem policyBellmanOp_contractingWith (π : X → U) :
    ContractingWith ⟨D.γ, D.discount_nonneg⟩ (policyBellmanOp D π) := by
  refine ⟨D.discount_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  exact (BoundedContinuousFunction.dist_le (mul_nonneg D.discount_nonneg dist_nonneg)).2
    fun x => step_dist D V W x (π x)

/-- The unique bounded value of a stationary policy. -/
def policyValue (π : X → U) : X →ᵇ ℝ :=
  (policyBellmanOp_contractingWith D π).fixedPoint (policyBellmanOp D π)

theorem policyValue_fixedPoint (π : X → U) :
    policyBellmanOp D π (policyValue D π) = policyValue D π :=
  (policyBellmanOp_contractingWith D π).fixedPoint_isFixedPt

variable [Nonempty U]

/-- Bellman minimization without an assumption of attainment. -/
def bellmanOp (V : X →ᵇ ℝ) : X →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => ⨅ u, D.c x u + D.γ * V (D.f x u))
    continuous_of_discreteTopology (D.bound + D.γ * ‖V‖)
    fun x => norm_ciInf_le (step_bound D V x)

theorem bellmanOp_apply (V : X →ᵇ ℝ) (x : X) :
    bellmanOp D V x = ⨅ u, D.c x u + D.γ * V (D.f x u) := rfl

theorem bellmanOp_le (V : X →ᵇ ℝ) (x : X) (u : U) :
    bellmanOp D V x ≤ D.c x u + D.γ * V (D.f x u) :=
  ciInf_le (lowerBound_of_abs (step_bound D V x)) u

theorem bellmanOp_mono : Monotone (bellmanOp D) := by
  intro V W h x
  change bellmanOp D V x ≤ bellmanOp D W x
  rw [bellmanOp_apply D W]
  exact le_ciInf fun u => (bellmanOp_le D V x u).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h _) D.discount_nonneg))

private theorem bellmanOp_sub_le (V W : X →ᵇ ℝ) (x : X) :
    bellmanOp D V x - bellmanOp D W x ≤ D.γ * dist V W := by
  rw [sub_le_comm, bellmanOp_apply D W]
  refine le_ciInf fun u => ?_
  have h := step_dist D V W x u
  rw [Real.dist_eq, abs_sub_le_iff] at h
  exact (sub_le_sub_right (bellmanOp_le D V x u) _).trans (sub_le_comm.mp h.1)

theorem bellmanOp_contractingWith :
    ContractingWith ⟨D.γ, D.discount_nonneg⟩ (bellmanOp D) := by
  refine ⟨D.discount_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  apply (BoundedContinuousFunction.dist_le (mul_nonneg D.discount_nonneg dist_nonneg)).2
  intro x
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bellmanOp_sub_le D V W x, by rw [dist_comm]; exact bellmanOp_sub_le D W V x⟩

/-- The optimal value, identified below with the infimum over infinite input sequences. -/
def optimalValue : X →ᵇ ℝ :=
  (bellmanOp_contractingWith D).fixedPoint (bellmanOp D)

theorem optimalValue_fixedPoint : bellmanOp D (optimalValue D) = optimalValue D :=
  (bellmanOp_contractingWith D).fixedPoint_isFixedPt

theorem existsUnique_bellman_fixedPoint : ∃! V, bellmanOp D V = V :=
  ⟨optimalValue D, optimalValue_fixedPoint D, fun _ h =>
    (bellmanOp_contractingWith D).fixedPoint_unique h⟩

theorem valueIteration_tendsto (V : X →ᵇ ℝ) :
    Tendsto (fun k : ℕ => (bellmanOp D)^[k] V) atTop (𝓝 (optimalValue D)) :=
  (bellmanOp_contractingWith D).tendsto_iterate_fixedPoint V

theorem valueIteration_error_bound (V : X →ᵇ ℝ) (k : ℕ) :
    dist ((bellmanOp D)^[k] V) (optimalValue D) ≤ D.γ ^ k * dist V (optimalValue D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have h := (bellmanOp_contractingWith D).dist_le_mul ((bellmanOp D)^[k] V) (optimalValue D)
    rw [optimalValue_fixedPoint] at h
    exact h.trans (mul_le_mul_of_nonneg_left ih D.discount_nonneg)

theorem valueIteration_residual_bound (V : X →ᵇ ℝ) (k : ℕ) :
    dist ((bellmanOp D)^[k] V) (optimalValue D) ≤
      D.γ ^ k / (1 - D.γ) * dist (bellmanOp D V) V := by
  rw [div_mul_eq_mul_div, mul_comm, dist_comm (bellmanOp D V) V]
  exact (bellmanOp_contractingWith D).apriori_dist_iterate_fixedPoint_le V k

end Operators

section InfiniteHorizon

/-- State at time `k` under an infinite sequence of inputs, starting at `x`. -/
def discountedState (x : X) (u : ℕ → U) : ℕ → X :=
  Nat.rec x fun k y => D.f y (u k)

@[simp] theorem discountedState_zero (x : X) (u : ℕ → U) :
    discountedState D x u 0 = x := rfl

theorem discountedState_succ (x : X) (u : ℕ → U) (k : ℕ) :
    discountedState D x u (k + 1) = D.f (discountedState D x u k) (u k) := rfl

private theorem discountedState_tail (x : X) (u : ℕ → U) (k : ℕ) :
    discountedState D x u (k + 1) =
      discountedState D (D.f x (u 0)) (fun i => u (i + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [discountedState_succ, ih, discountedState_succ]

/-- Infinite-horizon cost of an open-loop sequence. -/
def discountedCost (x : X) (u : ℕ → U) : ℝ :=
  ∑' k, D.γ ^ k * D.c (discountedState D x u k) (u k)

private theorem discountedTerm_bound (x : X) (u : ℕ → U) (k : ℕ) :
    ‖D.γ ^ k * D.c (discountedState D x u k) (u k)‖ ≤ D.γ ^ k * D.bound := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg D.discount_nonneg k)]
  exact mul_le_mul_of_nonneg_left (D.cost_bound _ _) (pow_nonneg D.discount_nonneg _)

theorem discountedCost_summable (x : X) (u : ℕ → U) :
    Summable fun k => D.γ ^ k * D.c (discountedState D x u k) (u k) :=
  ((summable_geometric_of_lt_one D.discount_nonneg D.discount_lt_one).mul_right D.bound).of_norm_bounded
    (discountedTerm_bound D x u)

private theorem discountedCost_bound (x : X) (u : ℕ → U) :
    |discountedCost D x u| ≤ ∑' k : ℕ, D.γ ^ k * D.bound := by
  have hg := (summable_geometric_of_lt_one D.discount_nonneg D.discount_lt_one).mul_right D.bound
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg _) (discountedTerm_bound D x u) hg
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (discountedTerm_bound D x u) hg)

/-- Splitting off the first term leaves the discounted cost from the successor state. -/
theorem discountedCost_split (x : X) (u : ℕ → U) :
    discountedCost D x u = D.c x (u 0) +
      D.γ * discountedCost D (D.f x (u 0)) (fun i => u (i + 1)) := by
  unfold discountedCost
  rw [(discountedCost_summable D x u).tsum_eq_zero_add, pow_zero, one_mul,
    discountedState_zero, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [pow_succ', mul_assoc, discountedState_tail]

variable [TopologicalSpace X] [DiscreteTopology X]

/-- A stationary policy's fixed point is the actual cost along its closed-loop trajectory. -/
theorem policyValue_eq_discountedCost (π : X → U) (x : X) :
    policyValue D π x = discountedCost D x (fun k => π ((fun y => D.f y (π y))^[k] x)) := by
  let controls (y : X) (k : ℕ) := π ((fun z => D.f z (π z))^[k] y)
  let J : X →ᵇ ℝ := ofNormedAddCommGroup (fun y => discountedCost D y (controls y))
    continuous_of_discreteTopology (∑' k : ℕ, D.γ ^ k * D.bound)
    fun y => by rw [Real.norm_eq_abs]; exact discountedCost_bound D y (controls y)
  have hJ : policyBellmanOp D π J = J := by
    apply BoundedContinuousFunction.ext
    intro y
    change D.c y (π y) + D.γ * discountedCost D (D.f y (π y)) (controls (D.f y (π y))) =
      discountedCost D y (controls y)
    exact (discountedCost_split D y (controls y)).symm
  have heq : J = policyValue D π := (policyBellmanOp_contractingWith D π).fixedPoint_unique hJ
  rw [← heq]
  rfl

variable [Nonempty U]

/-- Bellman's fixed point equals the infimum of actual infinite-horizon costs.
Splitting and prepending inputs gives both inequalities even without a minimizing input. -/
theorem optimalValue_eq_iInf_discountedCost (x : X) :
    optimalValue D x = ⨅ u : ℕ → U, discountedCost D x u := by
  let J : X →ᵇ ℝ := ofNormedAddCommGroup (fun y => ⨅ u, discountedCost D y u)
    continuous_of_discreteTopology (∑' k : ℕ, D.γ ^ k * D.bound)
    fun y => norm_ciInf_le (discountedCost_bound D y)
  have lower (y : X) (u : ℕ → U) : J y ≤ discountedCost D y u :=
    ciInf_le (lowerBound_of_abs (discountedCost_bound D y)) u
  have hJ : bellmanOp D J = J := by
    apply BoundedContinuousFunction.ext
    intro y
    apply le_antisymm
    · change bellmanOp D J y ≤ ⨅ u, discountedCost D y u
      apply le_ciInf
      intro u
      rw [discountedCost_split]
      exact (bellmanOp_le D J y (u 0)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (lower _ _) D.discount_nonneg))
    · rw [bellmanOp_apply]
      apply le_ciInf
      intro a
      change J y ≤ D.c y a + D.γ * ⨅ u, discountedCost D (D.f y a) u
      rw [← sub_le_iff_le_add', Real.mul_iInf_of_nonneg D.discount_nonneg]
      apply le_ciInf
      intro u
      rw [sub_le_iff_le_add']
      let v : ℕ → U := fun n => Nat.casesOn n a u
      exact (lower y v).trans_eq (discountedCost_split D y v)
  have heq : J = optimalValue D := (bellmanOp_contractingWith D).fixedPoint_unique hJ
  rw [← heq]
  rfl

end InfiniteHorizon

section PolicyIteration

variable [TopologicalSpace X] [DiscreteTopology X]

/-- A policy whose update decreases a candidate value has cost below that update. -/
theorem policyValue_le_update (π : X → U) (V : X →ᵇ ℝ) (h : policyBellmanOp D π V ≤ V) :
    policyValue D π ≤ policyBellmanOp D π V := by
  have hm := (policyBellmanOp_mono D π).antitone_iterate_of_map_le h
  have ht := (policyBellmanOp_contractingWith D π).tendsto_iterate_fixedPoint V
  intro x
  have he : Continuous (fun W : X →ᵇ ℝ => W x) := continuous_eval_const x
  exact le_of_tendsto (he.continuousAt.tendsto.comp ht)
    ((eventually_ge_atTop 1).mono fun _ hk => hm hk x)

variable [Nonempty U]

/-- The new policy attains the Bellman infimum at every state. -/
def IsGreedyPolicy (V : X →ᵇ ℝ) (π : X → U) : Prop :=
  policyBellmanOp D π V = bellmanOp D V

theorem policyIteration_monotone_improvement (π π' : X → U)
    (hg : IsGreedyPolicy D (policyValue D π) π') :
    policyValue D π' ≤ policyBellmanOp D π' (policyValue D π) ∧
      policyBellmanOp D π' (policyValue D π) ≤ policyValue D π := by
  have h : policyBellmanOp D π' (policyValue D π) ≤ policyValue D π := by
    calc
      _ = bellmanOp D (policyValue D π) := hg
      _ ≤ policyBellmanOp D π (policyValue D π) := fun x => bellmanOp_le D _ x (π x)
      _ = _ := policyValue_fixedPoint D π
  exact ⟨policyValue_le_update D π' _ h, h⟩

/-- With a greedy update, equality of values certifies optimality even if policies differ. -/
theorem policyIteration_optimal_of_eq (π π' : X → U)
    (hg : IsGreedyPolicy D (policyValue D π) π') (heq : policyValue D π' = policyValue D π) :
    policyValue D π = optimalValue D := by
  apply (bellmanOp_contractingWith D).fixedPoint_unique
  change bellmanOp D (policyValue D π) = policyValue D π
  rw [← show policyBellmanOp D π' (policyValue D π) = _ from hg, ← heq,
    policyValue_fixedPoint]

/-- Any greedy choices give a pointwise nonincreasing sequence of costs. -/
theorem policyIteration_antitone (π : ℕ → X → U)
    (hg : ∀ n, IsGreedyPolicy D (policyValue D (π n)) (π (n + 1))) :
    Antitone fun n => policyValue D (π n) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨h₁, h₂⟩ := policyIteration_monotone_improvement D _ _ (hg n)
  exact h₁.trans h₂

variable [Finite U]

theorem exists_greedyPolicy (V : X →ᵇ ℝ) : ∃ π, IsGreedyPolicy D V π := by
  choose π hπ using fun x : X => Finite.exists_min (fun u => D.c x u + D.γ * V (D.f x u))
  refine ⟨π, BoundedContinuousFunction.ext fun x => le_antisymm ?_ (bellmanOp_le D V x (π x))⟩
  rw [bellmanOp_apply]
  exact le_ciInf (hπ x)

/-- Starting from any policy, finite input sets permit an infinite sequence of greedy updates. -/
theorem exists_policyIteration (π₀ : X → U) :
    ∃ π : ℕ → X → U, π 0 = π₀ ∧
      ∀ n, IsGreedyPolicy D (policyValue D (π n)) (π (n + 1)) := by
  choose improve h using fun π : X → U => exists_greedyPolicy D (policyValue D π)
  refine ⟨fun n => improve^[n] π₀, rfl, fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact h _

/-- Finitely many policies force a repeated policy. The intervening values agree,
so the first greedy update in that interval already certifies optimality. -/
theorem policyIteration_finite_termination [Finite X] (π : ℕ → X → U)
    (hg : ∀ n, IsGreedyPolicy D (policyValue D (π n)) (π (n + 1))) :
    ∃ n, policyValue D (π n) = optimalValue D := by
  have hm := policyIteration_antitone D π hg
  have doneAt (i j : ℕ) (hlt : i < j) (heq : π i = π j) :
      policyValue D (π i) = optimalValue D :=
    policyIteration_optimal_of_eq D _ _ (hg i)
      (hm.eq_of_ge_of_le (congrArg (policyValue D) heq) (Nat.le_succ i) hlt)
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite π
  rcases hne.lt_or_gt with hlt | hgt
  · exact ⟨i, doneAt i j hlt heq⟩
  · exact ⟨j, doneAt j i hgt heq.symm⟩

end PolicyIteration

end ControlPaperLib.OptimalControl

end
