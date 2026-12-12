import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.OptimalControl.BellmanAndMPC

/-!
# Economic MPC with a terminal equality

The terminal state is fixed at the feasible steady state. Storage therefore changes every
feasible objective at a given initial state by the same amount. Shifting a minimizing plan
and appending the steady input yields descent for the rotated value and a finite-time
performance bound for the original economic objective.

The horizon of a controller is written as `N + 1` so that every plan has a first input.
The cost identities also hold at horizon zero. Stability is relative to the feasible set
and allows arbitrary choices among minimizers at each step.

References
* M. Diehl, R. Amrit and J. B. Rawlings, *A Lyapunov function for economic optimizing
  model predictive control*, IEEE TAC 56(3), 2011.
* D. Angeli, R. Amrit and J. B. Rawlings, *On average performance and stability of
  economic model predictive control*, IEEE TAC 57(7), 2012.
-/

set_option autoImplicit false

noncomputable section

namespace ControlPaperLib.OptimalControl

open Foundations Filter Set
open scoped Topology

/-- Economic stage cost, product constraints and a feasible equilibrium. -/
structure EconomicMPC (E U : Type*) where
  f : E → U → E
  l : E → U → ℝ
  X : Set E
  Uset : Set U
  xs : E
  us : U
  xs_mem : xs ∈ X
  us_mem : us ∈ Uset
  steady : f xs us = xs

namespace EconomicMPC

variable {E U : Type*} (P : EconomicMPC E U) {N : ℕ} {a : E} {p : Fin N → U}

/-- The admissible plans with terminal equality and their prescribed initial state. -/
def feasiblePlans (N : ℕ) (a : E) : Set (Fin N → U) :=
  {p | IsFeasiblePlan P.f P.X P.Uset {P.xs} a p}

/-- The domain of the horizon-`N` optimization problem. -/
def feasibleSet (N : ℕ) : Set E := {a | (P.feasiblePlans N a).Nonempty}

/-- The rotated stage cost retains the storage difference without a normalization. -/
def rotatedStageCost (S : E → ℝ) (a : E) (v : U) : ℝ :=
  P.l a v - P.l P.xs P.us + S a - S (P.f a v)

@[simp] theorem rotatedStageCost_steady (S : E → ℝ) : P.rotatedStageCost S P.xs P.us = 0 := by
  simp [rotatedStageCost, P.steady]

section Dissipativity

variable [NormedAddCommGroup E] {S : E → ℝ} {α : ℝ → ℝ} {v : U}

/-- Strict dissipativity on the constraint set, witnessed by storage and a class K margin. -/
def IsStrictlyDissipative (S : E → ℝ) (α : ℝ → ℝ) : Prop :=
  IsClassK α ∧ ∀ a ∈ P.X, ∀ v ∈ P.Uset,
    S (P.f a v) - S a ≤ P.l a v - P.l P.xs P.us - α ‖a - P.xs‖

theorem rotatedStageCost_lower_bound (hd : P.IsStrictlyDissipative S α)
    (ha : a ∈ P.X) (hv : v ∈ P.Uset) : α ‖a - P.xs‖ ≤ P.rotatedStageCost S a v := by
  unfold rotatedStageCost
  linarith only [hd.2 a ha v hv]

theorem rotatedStageCost_nonneg (hd : P.IsStrictlyDissipative S α)
    (ha : a ∈ P.X) (hv : v ∈ P.Uset) : 0 ≤ P.rotatedStageCost S a v :=
  (hd.1.nonneg (norm_nonneg _)).trans (P.rotatedStageCost_lower_bound hd ha hv)

theorem rotatedStageCost_pos (hd : P.IsStrictlyDissipative S α)
    (ha : a ∈ P.X) (hv : v ∈ P.Uset) (hne : a ≠ P.xs) : 0 < P.rotatedStageCost S a v :=
  (hd.1.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le
    (P.rotatedStageCost_lower_bound hd ha hv)

end Dissipativity

/-- The objective of a plan has no terminal penalty. -/
def planCost (c : E → U → ℝ) (a : E) (p : Fin N → U) : ℝ :=
  finiteHorizonCost P.f c (fun _ => 0) a p

/-- The minimum economic objective, expressed as an infimum on the feasible domain. -/
def economicValue (N : ℕ) (a : E) : ℝ :=
  sInf (P.planCost P.l a '' P.feasiblePlans N a)

/-- The value obtained by optimizing the rotated stage cost over the same plans. -/
def rotatedValue (S : E → ℝ) (N : ℕ) (a : E) : ℝ :=
  sInf (P.planCost (P.rotatedStageCost S) a '' P.feasiblePlans N a)

/-- A feasible plan minimizing the original economic cost. -/
def IsOptimalPlan (a : E) (p : Fin N → U) : Prop :=
  p ∈ P.feasiblePlans N a ∧ IsMinOn (P.planCost P.l a) (P.feasiblePlans N a) p

/-- Attainment is only required at feasible initial states. -/
def HasMinimizers (N : ℕ) : Prop :=
  ∀ a ∈ P.feasibleSet N, ∃ p : Fin N → U, P.IsOptimalPlan a p

/-- The storage terms telescope along every plan ending at the steady state. -/
theorem rotated_planCost_eq (S : E → ℝ) (hp : p ∈ P.feasiblePlans N a) :
    P.planCost (P.rotatedStageCost S) a p =
      P.planCost P.l a p + S a - S P.xs - N * P.l P.xs P.us := by
  let w i := S (rollout P.f a p i)
  have hsum := (Fin.sum_univ_castSucc w).symm.trans (Fin.sum_univ_succ w)
  have ht : rollout P.f a p (Fin.last N) = P.xs := hp.2
  simp only [w, ht, rollout_zero] at hsum
  simp only [planCost, finiteHorizonCost, add_zero, rotatedStageCost, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← rollout_succ]
  linarith only [hsum]

theorem rotated_planCost_eq_normalized {S : E → ℝ} (hS : S P.xs = 0)
    (hp : p ∈ P.feasiblePlans N a) :
    P.planCost (P.rotatedStageCost S) a p = P.planCost P.l a p + S a - N * P.l P.xs P.us := by
  rw [P.rotated_planCost_eq S hp, hS, sub_zero]

/-- Cost rotation preserves the entire set of minimizers, including ties. -/
theorem rotated_isMinOn_iff (S : E → ℝ) (hp : p ∈ P.feasiblePlans N a) :
    IsMinOn (P.planCost (P.rotatedStageCost S) a) (P.feasiblePlans N a) p ↔
      IsMinOn (P.planCost P.l a) (P.feasiblePlans N a) p := by
  rw [isMinOn_iff, isMinOn_iff]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  rw [P.rotated_planCost_eq S hp, P.rotated_planCost_eq S hq]
  simp only [sub_le_sub_iff_right, add_le_add_iff_right]

private theorem value_eq_of_min {c : E → U → ℝ} (hp : p ∈ P.feasiblePlans N a)
    (hm : IsMinOn (P.planCost c a) (P.feasiblePlans N a) p) :
    sInf (P.planCost c a '' P.feasiblePlans N a) = P.planCost c a p := by
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ hp, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact isMinOn_iff.mp hm q hq

theorem economicValue_eq_cost (hp : P.IsOptimalPlan a p) :
    P.economicValue N a = P.planCost P.l a p :=
  P.value_eq_of_min hp.1 hp.2

theorem rotatedValue_eq_cost (S : E → ℝ) (hp : P.IsOptimalPlan a p) :
    P.rotatedValue S N a = P.planCost (P.rotatedStageCost S) a p :=
  P.value_eq_of_min hp.1 ((P.rotated_isMinOn_iff S hp.1).mpr hp.2)

/-- The value shift includes the terminal storage for an arbitrary choice of storage origin. -/
theorem rotatedValue_eq (S : E → ℝ) (hmin : P.HasMinimizers N) (ha : a ∈ P.feasibleSet N) :
    P.rotatedValue S N a = P.economicValue N a + S a - S P.xs - N * P.l P.xs P.us := by
  obtain ⟨p, hp⟩ := hmin a ha
  rw [P.rotatedValue_eq_cost S hp, P.economicValue_eq_cost hp, P.rotated_planCost_eq S hp.1]

theorem rotatedValue_eq_normalized {S : E → ℝ} (hS : S P.xs = 0)
    (hmin : P.HasMinimizers N) (ha : a ∈ P.feasibleSet N) :
    P.rotatedValue S N a = P.economicValue N a + S a - N * P.l P.xs P.us := by
  rw [P.rotatedValue_eq S hmin ha, hS, sub_zero]

section Attainment

variable [TopologicalSpace E] [T2Space E] [TopologicalSpace U]

/-- Compact constraints and continuous data ensure attainment at every feasible state. -/
theorem hasMinimizers_of_compact (hX : IsCompact P.X) (hU : IsCompact P.Uset)
    (hf : Continuous (Function.uncurry P.f))
    (hl : ContinuousOn (Function.uncurry P.l) (P.X ×ˢ P.Uset)) (N : ℕ) :
    P.HasMinimizers N := by
  intro a ha
  have hr (i : Fin (N + 1)) : Continuous (fun p : Fin N → U => rollout P.f a p i) := by
    induction i using Fin.induction with
    | zero => exact continuous_const
    | succ j ih =>
      simp only [rollout_succ]
      exact hf.comp (ih.prodMk (continuous_apply j))
  have hc : IsCompact (P.feasiblePlans N a) := by
    have heq : P.feasiblePlans N a =
        univ.pi (fun _ : Fin N => P.Uset) ∩
          ((⋂ i : Fin N, {p : Fin N → U | rollout P.f a p i.castSucc ∈ P.X}) ∩
            {p : Fin N → U | rollout P.f a p (Fin.last N) = P.xs}) := by
      ext p
      simp only [feasiblePlans, IsFeasiblePlan, mem_ofPred_eq, mem_singleton_iff, mem_inter_iff,
        mem_univ_pi, mem_iInter, forall_and]
      exact and_assoc.trans and_left_comm
    rw [heq]
    exact (isCompact_univ_pi fun _ => hU).inter_right
      ((isClosed_iInter fun i : Fin N => hX.isClosed.preimage (hr i.castSucc)).inter
        (isClosed_eq (hr (Fin.last N)) continuous_const))
  have hcost : ContinuousOn (P.planCost P.l a) (P.feasiblePlans N a) := by
    change ContinuousOn (fun p : Fin N → U => P.planCost P.l a p) _
    simp only [planCost, finiteHorizonCost, add_zero]
    apply continuousOn_finsetSum
    intro i _
    exact hl.comp ((hr i.castSucc).prodMk (continuous_apply i)).continuousOn
      (fun _ hp => hp.1 i)
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ha hcost
  exact ⟨p, hp, hmin⟩

end Attainment

private theorem rollout_steady (i : Fin (N + 1)) :
    rollout P.f P.xs (fun _ => P.us) i = P.xs := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => rw [rollout_succ, ih, P.steady]

/-- The steady input repeated for any horizon is feasible at the equilibrium. -/
theorem steady_plan_feasible (N : ℕ) :
    (fun _ => P.us) ∈ P.feasiblePlans N P.xs := by
  exact ⟨fun i => ⟨by rw [P.rollout_steady]; exact P.xs_mem, P.us_mem⟩, P.rollout_steady _⟩

/-- Applying the first input leaves a feasible plan after appending the steady input. -/
theorem shift_feasible {q : Fin (N + 1) → U} (hq : q ∈ P.feasiblePlans (N + 1) a) :
    shiftControl P.f (fun _ => P.us) a q ∈ P.feasiblePlans (N + 1) (P.f a (q 0)) := by
  apply mpc_shift_feasible (singleton_subset_iff.mpr P.xs_mem) _ hq
  rintro z (rfl : z = P.xs)
  exact ⟨P.us_mem, P.steady⟩

theorem recursive_feasibility {q : Fin (N + 1) → U} (hq : q ∈ P.feasiblePlans (N + 1) a) :
    P.f a (q 0) ∈ P.feasibleSet (N + 1) :=
  ⟨_, P.shift_feasible hq⟩

/-- At each time the applied input is the first entry of an economic minimizer. -/
def IsClosedLoop (N : ℕ) [NeZero N] (x : ℕ → E) (u : ℕ → U) : Prop :=
  IsDiscreteSolution (fun z v (_ : Unit) => P.f z v) (x 0) u (fun _ => ()) x ∧
    ∀ k, ∃ q : Fin N → U, P.IsOptimalPlan (x k) q ∧ u k = q 0

/-- Shift feasibility permits infinite receding-horizon operation from every feasible state. -/
theorem exists_closedLoop (hmin : P.HasMinimizers (N + 1)) (ha : a ∈ P.feasibleSet (N + 1)) :
    ∃ (x : ℕ → E) (u : ℕ → U), x 0 = a ∧ P.IsClosedLoop (N + 1) x u := by
  let D := P.feasibleSet (N + 1)
  choose plan hplan using fun z : D => hmin z z.property
  let step (z : D) : D := ⟨P.f z (plan z 0), P.recursive_feasibility (hplan z).1⟩
  let z (k : ℕ) : D := step^[k] ⟨a, ha⟩
  refine ⟨fun k => z k, fun k => plan (z k) 0, rfl, ⟨rfl, ?_⟩,
    fun k => ⟨plan (z k), hplan (z k), rfl⟩⟩
  intro k
  exact congrArg Subtype.val (Function.iterate_succ_apply' step k (⟨a, ha⟩ : D))

variable {x : ℕ → E} {u : ℕ → U}

theorem closedLoop_feasible (hx : P.IsClosedLoop (N + 1) x u) (k : ℕ) :
    x k ∈ P.feasibleSet (N + 1) ∧ x k ∈ P.X ∧ u k ∈ P.Uset := by
  obtain ⟨q, hq, hu⟩ := hx.2 k
  rw [hu]
  exact ⟨⟨q, hq.1⟩, hq.1.1 0⟩

/- The terminal feedback is constant. Its rotated stage cost vanishes at the terminal
state, so the general terminal-cost shift lemma applies with zero terminal cost. -/
private theorem rotated_shift_bound (S : E → ℝ) {q : Fin (N + 1) → U}
    (hq : q ∈ P.feasiblePlans (N + 1) a) :
    P.planCost (P.rotatedStageCost S) (P.f a (q 0)) (shiftControl P.f (fun _ => P.us) a q) ≤
      P.planCost (P.rotatedStageCost S) a q - P.rotatedStageCost S a (q 0) := by
  apply mpc_shift_cost_descent (κf := fun _ => P.us) (termCost := fun _ => 0)
    (stageCost := P.rotatedStageCost S) (Xf := {P.xs}) hq.2
  rintro z (rfl : z = P.xs)
  simp

/-- The next optimizer costs at most the shifted plan, for any storage function. -/
theorem rotatedValue_descent (S : E → ℝ) (hx : P.IsClosedLoop (N + 1) x u) (k : ℕ) :
    P.rotatedValue S (N + 1) (x (k + 1)) - P.rotatedValue S (N + 1) (x k) ≤
      -P.rotatedStageCost S (x k) (u k) := by
  obtain ⟨q, hq, hu⟩ := hx.2 k
  obtain ⟨r, hr, _⟩ := hx.2 (k + 1)
  have hstep : x (k + 1) = P.f (x k) (q 0) := by rw [← hu]; exact hx.1.2 k
  have hs := P.shift_feasible hq.1
  have hd := P.rotated_shift_bound S hq.1
  rw [← hstep] at hs hd
  have hmin := (P.rotated_isMinOn_iff S hr.1).mpr hr.2
  rw [P.rotatedValue_eq_cost S hr, P.rotatedValue_eq_cost S hq, hu]
  linarith only [(isMinOn_iff.mp hmin _ hs).trans hd]

section Stability

variable [NormedAddCommGroup E] {S : E → ℝ} {α : ℝ → ℝ}

private theorem rotated_planCost_lower_bound (hd : P.IsStrictlyDissipative S α)
    {q : Fin (N + 1) → U} (hq : q ∈ P.feasiblePlans (N + 1) a) :
    α ‖a - P.xs‖ ≤ P.planCost (P.rotatedStageCost S) a q := by
  have hn (i : Fin (N + 1)) :
      0 ≤ P.rotatedStageCost S (rollout P.f a q i.castSucc) (q i) :=
    P.rotatedStageCost_nonneg hd (hq.1 i).1 (hq.1 i).2
  simp only [planCost, finiteHorizonCost, add_zero]
  exact (P.rotatedStageCost_lower_bound hd (hq.1 0).1 (hq.1 0).2).trans
    (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ 0))

/-- The first stage alone provides a class K lower bound on the feasible domain. -/
theorem rotatedValue_lower_bound (hd : P.IsStrictlyDissipative S α)
    (ha : a ∈ P.feasibleSet (N + 1)) : α ‖a - P.xs‖ ≤ P.rotatedValue S (N + 1) a := by
  apply le_csInf (Set.Nonempty.image _ ha)
  rintro _ ⟨q, hq, rfl⟩
  exact P.rotated_planCost_lower_bound hd hq

theorem rotatedValue_pos (hd : P.IsStrictlyDissipative S α)
    (ha : a ∈ P.feasibleSet (N + 1)) (hne : a ≠ P.xs) : 0 < P.rotatedValue S (N + 1) a :=
  (hd.1.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le (P.rotatedValue_lower_bound hd ha)

/-- At the steady state the constant plan attains the lower bound zero. -/
theorem rotatedValue_steady (hd : P.IsStrictlyDissipative S α) (N : ℕ) :
    P.rotatedValue S (N + 1) P.xs = 0 := by
  have hzero : P.planCost (P.rotatedStageCost S) P.xs (fun _ : Fin (N + 1) => P.us) = 0 := by
    simp [planCost, finiteHorizonCost, P.rollout_steady]
  refine Eq.trans (P.value_eq_of_min (P.steady_plan_feasible (N + 1)) ?_) hzero
  apply isMinOn_iff.mpr
  intro q hq
  rw [hzero]
  exact (hd.1.nonneg (norm_nonneg _)).trans (P.rotated_planCost_lower_bound hd hq)

/-- Strict dissipativity converts shift descent into strict Lyapunov descent in the state. -/
theorem lyapunov_descent (hd : P.IsStrictlyDissipative S α)
    (hx : P.IsClosedLoop (N + 1) x u) (k : ℕ) :
    P.rotatedValue S (N + 1) (x (k + 1)) - P.rotatedValue S (N + 1) (x k) ≤
      -P.rotatedStageCost S (x k) (u k) ∧
    -P.rotatedStageCost S (x k) (u k) ≤ -α ‖x k - P.xs‖ := by
  obtain ⟨_, ha, hv⟩ := P.closedLoop_feasible hx k
  exact ⟨P.rotatedValue_descent S hx k, neg_le_neg (P.rotatedStageCost_lower_bound hd ha hv)⟩

private theorem value_step (hd : P.IsStrictlyDissipative S α)
    (hx : P.IsClosedLoop (N + 1) x u) (k : ℕ) :
    P.rotatedValue S (N + 1) (x (k + 1)) + α ‖x k - P.xs‖ ≤ P.rotatedValue S (N + 1) (x k) := by
  obtain ⟨h₁, h₂⟩ := P.lyapunov_descent hd hx k
  linarith only [h₁.trans h₂]

private theorem value_antitone (hd : P.IsStrictlyDissipative S α)
    (hx : P.IsClosedLoop (N + 1) x u) :
    Antitone (fun k => P.rotatedValue S (N + 1) (x k)) :=
  antitone_nat_of_succ_le fun k =>
    (le_add_of_nonneg_right (hd.1.nonneg (norm_nonneg _))).trans (P.value_step hd hx k)

/-- Every optimizer selection preserves the steady state, even when optimal inputs differ. -/
theorem closedLoop_steady (hd : P.IsStrictlyDissipative S α)
    (hx : P.IsClosedLoop (N + 1) x u) (h₀ : x 0 = P.xs) (k : ℕ) : x k = P.xs := by
  have h : P.rotatedValue S (N + 1) (x k) ≤ P.rotatedValue S (N + 1) (x 0) :=
    P.value_antitone hd hx (Nat.zero_le k)
  rw [h₀, P.rotatedValue_steady hd] at h
  by_contra hne
  exact (P.rotatedValue_pos hd (P.closedLoop_feasible hx k).1 hne).not_ge h

/-- Every closed-loop trajectory converges, with no upper comparison bound needed. -/
theorem closedLoop_tendsto (hd : P.IsStrictlyDissipative S α)
    (hx : P.IsClosedLoop (N + 1) x u) : Tendsto x atTop (𝓝 P.xs) := by
  have hv (k : ℕ) : 0 ≤ P.rotatedValue S (N + 1) (x k) :=
    (hd.1.nonneg (norm_nonneg _)).trans
      (P.rotatedValue_lower_bound hd (P.closedLoop_feasible hx k).1)
  have hlim := discrete_tendsto_zero_of_lyapunov_descent hv zero_lt_one
    (a := fun k => α ‖x k - P.xs‖) (fun k => hd.1.nonneg (norm_nonneg _))
    (fun k => by simpa only [one_mul] using P.value_step hd hx k)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually_lt_const (hd.1.pos hε)] with k hk
  rw [dist_eq_norm]
  exact lt_of_not_ge fun h => hk.not_ge (hd.1.strictMonoOn.monotoneOn hε.le (norm_nonneg _) h)

/-- Continuity at the steady state relative to the feasible set gives Lyapunov stability.
The attraction statement holds for all feasible initial conditions and all optimizer choices. -/
theorem asymptotic_stability (hd : P.IsStrictlyDissipative S α)
    (hc : ContinuousWithinAt (P.rotatedValue S (N + 1)) (P.feasibleSet (N + 1)) P.xs) :
    (∀ ε > 0, ∃ δ > 0, ∀ (x : ℕ → E) (u : ℕ → U), P.IsClosedLoop (N + 1) x u →
      ‖x 0 - P.xs‖ < δ → ∀ k, ‖x k - P.xs‖ < ε) ∧
    (∀ (x : ℕ → E) (u : ℕ → U), P.IsClosedLoop (N + 1) x u → Tendsto x atTop (𝓝 P.xs)) := by
  refine ⟨?_, fun _ _ hx => P.closedLoop_tendsto hd hx⟩
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp hc (α ε) (hd.1.pos hε)
  refine ⟨δ, hδ, fun x u hx h₀ k => ?_⟩
  have hinit := hsmall (P.closedLoop_feasible hx 0).1 (by rwa [dist_eq_norm])
  rw [P.rotatedValue_steady hd, Real.dist_eq, sub_zero] at hinit
  have hmono := P.value_antitone hd hx (Nat.zero_le k)
  have hlow := P.rotatedValue_lower_bound hd (P.closedLoop_feasible hx k).1
  exact lt_of_not_ge fun h => hinit.not_ge
    ((hd.1.strictMonoOn.monotoneOn hε.le (norm_nonneg _) h).trans
      (hlow.trans (hmono.trans (le_abs_self _))))

end Stability

section Performance

/-- The realized economic stage cost averaged over times zero through `T - 1`. -/
def averageCost (x : ℕ → E) (u : ℕ → U) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, P.l (x k) (u k)

/-- Zero storage gives the one-step economic performance inequality without dissipativity. -/
theorem economicValue_descent (hx : P.IsClosedLoop (N + 1) x u) (k : ℕ) :
    P.l (x k) (u k) - P.l P.xs P.us ≤
      P.economicValue (N + 1) (x k) - P.economicValue (N + 1) (x (k + 1)) := by
  obtain ⟨q, hq, _⟩ := hx.2 k
  obtain ⟨r, hr, _⟩ := hx.2 (k + 1)
  have h := P.rotatedValue_descent (fun _ => 0) hx k
  rw [P.rotatedValue_eq_cost _ hr, P.rotatedValue_eq_cost _ hq,
    P.rotated_planCost_eq _ hr.1, P.rotated_planCost_eq _ hq.1] at h
  simp only [rotatedStageCost, add_zero, sub_zero] at h
  rw [P.economicValue_eq_cost hq, P.economicValue_eq_cost hr]
  linarith only [h]

/-- The finite-time bound keeps the exact difference of the two endpoint values. -/
theorem averageCost_le (hx : P.IsClosedLoop (N + 1) x u) {T : ℕ} (hT : 0 < T) :
    P.averageCost x u T ≤ P.l P.xs P.us +
      (P.economicValue (N + 1) (x 0) - P.economicValue (N + 1) (x T)) / T := by
  have hs := Finset.sum_le_sum (s := Finset.range T) fun k _ => P.economicValue_descent hx k
  rw [Finset.sum_range_sub' (fun k => P.economicValue (N + 1) (x k)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  rw [averageCost, one_div, inv_mul_eq_div, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith only [hs]

/-- A lower bound on the economic values along the trajectory suffices for every margin. -/
theorem eventually_averageCost_le (hx : P.IsClosedLoop (N + 1) x u)
    {B : ℝ} (hB : ∀ k, B ≤ P.economicValue (N + 1) (x k)) :
    ∀ ε > 0, ∀ᶠ T in atTop, P.averageCost x u T ≤ P.l P.xs P.us + ε := by
  have hlim : Tendsto (fun T : ℕ => (P.economicValue (N + 1) (x 0) - B) / (T : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const hε] with T hT h
  exact (P.averageCost_le hx hT).trans (add_le_add le_rfl
    ((div_le_div_of_nonneg_right (sub_le_sub_left (hB T) _) (Nat.cast_nonneg T)).trans h.le))

/-- A lower stage-cost bound keeps the real averages bounded below, as required by
the conditionally complete real-valued limsup. -/
theorem limsup_averageCost_le (hx : P.IsClosedLoop (N + 1) x u)
    {B b : ℝ} (hB : ∀ k, B ≤ P.economicValue (N + 1) (x k))
    (hb : ∀ k, b ≤ P.l (x k) (u k)) :
    Filter.limsup (P.averageCost x u) atTop ≤ P.l P.xs P.us := by
  have hlow : ∀ᶠ T in atTop, b ≤ P.averageCost x u T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    have ht : (0 : ℝ) < T := by exact_mod_cast hT
    rw [averageCost, one_div, inv_mul_eq_div, le_div_iff₀ ht, mul_comm]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range T) fun k _ => hb k)
  exact le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hlow.frequently)
      (P.eventually_averageCost_le hx hB ε hε)

/-- A uniform stage-cost floor gives the corresponding lower bound on the entire feasible set. -/
theorem economicValue_lower_bound {b : ℝ} (hb : ∀ z ∈ P.X, ∀ v ∈ P.Uset, b ≤ P.l z v)
    (ha : a ∈ P.feasibleSet N) : N * b ≤ P.economicValue N a := by
  apply le_csInf (Set.Nonempty.image _ ha)
  rintro _ ⟨q, hq, rfl⟩
  simpa only [planCost, finiteHorizonCost, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb _ (hq.1 i).1 _ (hq.1 i).2)

/-- On compact constraints the continuous economic cost supplies both lower bounds.
All closed-loop averages eventually meet every positive margin above the steady cost. -/
theorem average_performance_of_compact [TopologicalSpace E] [TopologicalSpace U]
    (hX : IsCompact P.X) (hU : IsCompact P.Uset)
    (hl : ContinuousOn (Function.uncurry P.l) (P.X ×ˢ P.Uset))
    (hx : P.IsClosedLoop (N + 1) x u) :
    (∀ ε > 0, ∀ᶠ T in atTop, P.averageCost x u T ≤ P.l P.xs P.us + ε) ∧
    Filter.limsup (fun T : ℕ => (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, P.l (x k) (u k))
      atTop ≤ P.l P.xs P.us := by
  obtain ⟨b, hb⟩ := (hX.prod hU).bddBelow_image hl
  have hstage (z : E) (hz : z ∈ P.X) (v : U) (hv : v ∈ P.Uset) : b ≤ P.l z v :=
    hb (mem_image_of_mem (Function.uncurry P.l) (show (z, v) ∈ P.X ×ˢ P.Uset from ⟨hz, hv⟩))
  have hB (k : ℕ) := P.economicValue_lower_bound hstage (P.closedLoop_feasible hx k).1
  refine ⟨P.eventually_averageCost_le hx hB, P.limsup_averageCost_le hx hB (b := b) ?_⟩
  intro k
  obtain ⟨_, hz, hv⟩ := P.closedLoop_feasible hx k
  exact hstage _ hz _ hv

end Performance

end EconomicMPC

end ControlPaperLib.OptimalControl
