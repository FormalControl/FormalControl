import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.OptimalControl.BellmanAndMPC
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! # Controlled-invariant kernels for discrete-time systems

Each input is chosen before the current disturbance. With a singleton disturbance
space, horizon `k` describes a feasible plan with `k` inputs and `k + 1` states.
The intersection of the horizons contains every controlled-invariant subset.
Finite stabilization or compactness and continuity ensure its own invariance.
-/

set_option autoImplicit false

namespace ControlPaperLib.Safety

open Set ControlPaperLib.Foundations ControlPaperLib.OptimalControl

variable {E U W : Type*}

/-- States admitting a single input that works for every allowed disturbance. -/
def robustPre (f : E → U → W → E) (Uset : Set U) (Wset : Set W) (S : Set E) : Set E :=
  {x | ∃ u ∈ Uset, ∀ w ∈ Wset, f x u w ∈ S}

/-- Every state in the set admits a robustly safe input. -/
def IsRobustControlledInvariant (f : E → U → W → E) (Uset : Set U) (Wset : Set W)
    (S : Set E) : Prop :=
  S ⊆ robustPre f Uset Wset S

/-- Backward iteration with the same state constraint at every time. -/
def kernelIter (f : E → U → W → E) (Xset : Set E) (Uset : Set U) (Wset : Set W) :
    ℕ → Set E
  | 0 => Xset
  | k + 1 => Xset ∩ robustPre f Uset Wset (kernelIter f Xset Uset Wset k)

/-- The infinite intersection of finite-horizon kernels. Its invariance requires proof. -/
def maximalControlledInvariant (f : E → U → W → E) (Xset : Set E) (Uset : Set U)
    (Wset : Set W) : Set E :=
  ⋂ k : ℕ, kernelIter f Xset Uset Wset k

variable {f : E → U → W → E} {Xset S T : Set E} {Uset : Set U} {Wset : Set W}

theorem robustPre_mono (h : S ⊆ T) :
    robustPre f Uset Wset S ⊆ robustPre f Uset Wset T := by
  rintro x ⟨u, hu, hstep⟩
  exact ⟨u, hu, fun w hw => h (hstep w hw)⟩

theorem kernelIter_antitone (f : E → U → W → E) (Xset : Set E) (Uset : Set U)
    (Wset : Set W) : Antitone (kernelIter f Xset Uset Wset) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero => exact inter_subset_left
  | succ k ih => exact inter_subset_inter_right _ (robustPre_mono ih)

theorem subset_kernelIter_of_controlledInvariant (hS : S ⊆ Xset)
    (hinv : IsRobustControlledInvariant f Uset Wset S) (k : ℕ) :
    S ⊆ kernelIter f Xset Uset Wset k := by
  induction k with
  | zero => exact hS
  | succ k ih => exact subset_inter hS (hinv.trans (robustPre_mono ih))

theorem subset_maximalControlledInvariant_of_controlledInvariant (hS : S ⊆ Xset)
    (hinv : IsRobustControlledInvariant f Uset Wset S) :
    S ⊆ maximalControlledInvariant f Xset Uset Wset :=
  subset_iInter (subset_kernelIter_of_controlledInvariant hS hinv)

/-- A stabilized iterate equals the infinite intersection and contains every robust
controlled-invariant subset of the state constraint. -/
theorem kernelIter_fixed_point_maximal {k : ℕ}
    (hfix : kernelIter f Xset Uset Wset (k + 1) = kernelIter f Xset Uset Wset k) :
    IsRobustControlledInvariant f Uset Wset (kernelIter f Xset Uset Wset k) ∧
    kernelIter f Xset Uset Wset k = maximalControlledInvariant f Xset Uset Wset ∧
    IsGreatest {S | S ⊆ Xset ∧ IsRobustControlledInvariant f Uset Wset S}
      (kernelIter f Xset Uset Wset k) := by
  have hsub : kernelIter f Xset Uset Wset k ⊆ Xset :=
    kernelIter_antitone f Xset Uset Wset (Nat.zero_le k)
  have hinv : IsRobustControlledInvariant f Uset Wset (kernelIter f Xset Uset Wset k) := by
    intro x hx
    rw [← hfix] at hx
    exact hx.2
  exact ⟨hinv, Subset.antisymm (subset_maximalControlledInvariant_of_controlledInvariant hsub hinv)
    (iInter_subset _ k), ⟨hsub, hinv⟩, fun _ h => subset_kernelIter_of_controlledInvariant h.1 h.2 k⟩

/-- Every inclusion-maximal invariant subset agrees with a stabilized iterate. -/
theorem kernelIter_eq_of_maximal {k : ℕ}
    (hfix : kernelIter f Xset Uset Wset (k + 1) = kernelIter f Xset Uset Wset k)
    (hS : Maximal (fun S => S ⊆ Xset ∧ IsRobustControlledInvariant f Uset Wset S) S) :
    kernelIter f Xset Uset Wset k = S := by
  have h := (kernelIter_fixed_point_maximal hfix).2.2
  exact (hS.eq_of_le h.1 (h.2 hS.1)).symm

section Deterministic

variable {g : E → U → E} {k : ℕ} {x : E}

private theorem feasible_cons_iff (a : U) (u : Fin k → U) :
    IsFeasiblePlan g Xset Uset Xset x (Fin.cons (α := fun _ => U) a u) ↔
      x ∈ Xset ∧ a ∈ Uset ∧ IsFeasiblePlan g Xset Uset Xset (g x a) u := by
  have shift (i : Fin (k + 1)) :
      rollout g x (Fin.cons (α := fun _ => U) a u) i.succ = rollout g (g x a) u i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [rollout_succ, ← Fin.succ_castSucc, ih, Fin.cons_succ, rollout_succ]
  constructor
  · intro h
    refine ⟨(h.1 0).1, (h.1 0).2, fun i => ?_, ?_⟩
    · simpa only [← Fin.succ_castSucc, shift, Fin.cons_succ] using h.1 i.succ
    · rw [← shift, Fin.succ_last]
      exact h.2
  · rintro ⟨hx, ha, hu⟩
    refine ⟨fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact ⟨hx, ha⟩
      | succ j => simpa only [← Fin.succ_castSucc, shift, Fin.cons_succ] using hu.1 j
    · rw [← Fin.succ_last, shift]
      exact hu.2

/-- For deterministic dynamics, membership is exactly feasibility through time `k`,
including both the initial state and the terminal state. -/
theorem mem_kernelIter_iff_exists_feasiblePlan :
    x ∈ kernelIter (fun x u (_ : Unit) => g x u) Xset Uset univ k ↔
      ∃ u : Fin k → U, IsFeasiblePlan g Xset Uset Xset x u := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun hx => ⟨Fin.elim0, fun i => Fin.elim0 i, hx⟩, fun ⟨_, h⟩ => h.2⟩
  | succ k ih =>
    constructor
    · rintro ⟨hx, a, ha, hnext⟩
      obtain ⟨u, hu⟩ := (ih (x := g x a)).mp (hnext () trivial)
      exact ⟨_, (feasible_cons_iff a u).mpr ⟨hx, ha, hu⟩⟩
    · rintro ⟨u, hu⟩
      rw [← Fin.cons_self_tail u] at hu
      obtain ⟨hx, ha, htail⟩ := (feasible_cons_iff _ _).mp hu
      exact ⟨hx, u 0, ha, fun _ _ => (ih (x := g x (u 0))).mpr ⟨_, htail⟩⟩

end Deterministic

section CompactInputs

variable [TopologicalSpace E] [TopologicalSpace U]

private theorem closed_safe_pairs
    (hf : ∀ w ∈ Wset, Continuous (fun p : E × U => f p.1 p.2 w)) (hS : IsClosed S) :
    IsClosed {p : E × Uset | MapsTo (f p.1 p.2) Wset S} :=
  hS.setOfPred_mapsTo fun w hw =>
    (hf w hw).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Projection along the compact input subtype preserves closedness. -/
theorem robustPre_closed
    (hf : ∀ w ∈ Wset, Continuous (fun p : E × U => f p.1 p.2 w))
    (hU : IsCompact Uset) (hS : IsClosed S) : IsClosed (robustPre f Uset Wset S) := by
  let : CompactSpace Uset := isCompact_iff_compactSpace.mp hU
  have heq : robustPre f Uset Wset S =
      Prod.fst '' {p : E × Uset | MapsTo (f p.1 p.2) Wset S} := by
    ext x
    constructor
    · rintro ⟨u, hu, hstep⟩
      exact ⟨(x, ⟨u, hu⟩), fun _ hw => hstep _ hw, rfl⟩
    · rintro ⟨⟨x, u⟩, hstep, rfl⟩
      exact ⟨u, u.property, fun _ hw => hstep hw⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (closed_safe_pairs hf hS)

theorem kernelIter_closed
    (hf : ∀ w ∈ Wset, Continuous (fun p : E × U => f p.1 p.2 w))
    (hX : IsClosed Xset) (hU : IsCompact Uset) (k : ℕ) :
    IsClosed (kernelIter f Xset Uset Wset k) := by
  induction k with
  | zero => exact hX
  | succ k ih => exact hX.inter (robustPre_closed hf hU ih)

theorem maximalControlledInvariant_closed
    (hf : ∀ w ∈ Wset, Continuous (fun p : E × U => f p.1 p.2 w))
    (hX : IsClosed Xset) (hU : IsCompact Uset) :
    IsClosed (maximalControlledInvariant f Xset Uset Wset) :=
  isClosed_iInter (kernelIter_closed hf hX hU)

/-- At each state the safe first inputs form nested nonempty closed subsets of
the compact input space. Their intersection supplies one input for all horizons. -/
theorem maximalControlledInvariant_invariant_of_compact
    (hf : ∀ w ∈ Wset, Continuous (fun p : E × U => f p.1 p.2 w))
    (hX : IsClosed Xset) (hU : IsCompact Uset) :
    IsRobustControlledInvariant f Uset Wset (maximalControlledInvariant f Xset Uset Wset) := by
  intro x hx
  let : CompactSpace Uset := isCompact_iff_compactSpace.mp hU
  let inputs (k : ℕ) := {u : Uset | MapsTo (f x u) Wset (kernelIter f Xset Uset Wset k)}
  have hnested (k : ℕ) : inputs (k + 1) ⊆ inputs k :=
    fun _ hu _ hw => kernelIter_antitone f Xset Uset Wset (Nat.le_succ k) (hu hw)
  have hne (k : ℕ) : (inputs k).Nonempty := by
    obtain ⟨u, hu, hstep⟩ := (mem_iInter.mp hx (k + 1)).2
    exact ⟨⟨u, hu⟩, fun _ hw => hstep _ hw⟩
  have hclosed (k : ℕ) : IsClosed (inputs k) :=
    (closed_safe_pairs hf (kernelIter_closed hf hX hU k)).preimage (Continuous.prodMk_right x)
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    inputs hnested hne (hclosed 0).isCompact hclosed
  exact ⟨u, u.property, fun _ hw => mem_iInter.mpr fun k => mem_iInter.mp hu k hw⟩

/-- The compact-input limit is the greatest robust controlled-invariant subset of `Xset`. -/
theorem maximalControlledInvariant_isGreatest_of_compact
    (hf : ∀ w ∈ Wset, Continuous (fun p : E × U => f p.1 p.2 w))
    (hX : IsClosed Xset) (hU : IsCompact Uset) :
    IsGreatest {S | S ⊆ Xset ∧ IsRobustControlledInvariant f Uset Wset S}
      (maximalControlledInvariant f Xset Uset Wset) :=
  ⟨⟨iInter_subset (kernelIter f Xset Uset Wset) 0,
    maximalControlledInvariant_invariant_of_compact hf hX hU⟩,
    fun _ h => subset_maximalControlledInvariant_of_controlledInvariant h.1 h.2⟩

end CompactInputs

section Linear

variable [AddCommMonoid E] [Module ℝ E] [AddCommMonoid U] [Module ℝ U]
  (A : E →ₗ[ℝ] E) (B : U →ₗ[ℝ] E) (D : Set E)

/-- The same disturbance is used for both successors, so its set may be arbitrary. -/
theorem robustPre_convex (hU : Convex ℝ Uset) (hS : Convex ℝ S) :
    Convex ℝ (robustPre (fun x u w => A x + B u + w) Uset D S) := by
  rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩ a b ha hb hab
  refine ⟨a • u + b • v, hU hu hv ha hb hab, fun w hw => ?_⟩
  have heq : A (a • x + b • y) + B (a • u + b • v) + w =
      a • (A x + B u + w) + b • (A y + B v + w) := by
    have hw' : a • w + b • w = w := by rw [← add_smul, hab, one_smul]
    simp only [map_add, map_smul, smul_add]
    conv_lhs => rw [← hw']
    ac_rfl
  simpa only [heq] using hS (hx w hw) (hy w hw) ha hb hab

theorem kernelIter_convex (hX : Convex ℝ Xset) (hU : Convex ℝ Uset) (k : ℕ) :
    Convex ℝ (kernelIter (fun x u w => A x + B u + w) Xset Uset D k) := by
  induction k with
  | zero => exact hX
  | succ k ih => exact hX.inter (robustPre_convex A B D hU ih)

theorem maximalControlledInvariant_convex (hX : Convex ℝ Xset) (hU : Convex ℝ Uset) :
    Convex ℝ (maximalControlledInvariant (fun x u w => A x + B u + w) Xset Uset D) :=
  convex_iInter (kernelIter_convex A B D hX hU)

end Linear

/-- Choose a stationary feedback on the invariant set and extend it arbitrarily outside.
Nonemptiness of the input type permits this extension even when the invariant set is empty. -/
theorem exists_safe_feedback_on_controlledInvariant [Nonempty U] (hS : S ⊆ Xset)
    (hinv : IsRobustControlledInvariant f Uset Wset S) :
    ∃ κ : E → U, (∀ x ∈ S, κ x ∈ Uset) ∧
      IsRobustPositivelyInvariant (fun x w => f x (κ x) w) Wset S ∧
      ∀ (x : ℕ → E) (w : ℕ → W), x 0 ∈ S →
        (∀ k, x (k + 1) = f (x k) (κ (x k)) (w k)) → (∀ k, w k ∈ Wset) →
        ∀ k, x k ∈ S ∧ x k ∈ Xset := by
  classical
  let κ (x : E) := if hx : x ∈ S then (hinv hx).choose else Classical.arbitrary U
  have safe (x : E) (hx : x ∈ S) : κ x ∈ Uset ∧ ∀ w ∈ Wset, f x (κ x) w ∈ S := by
    simpa only [κ, dite_eq_left hx] using (hinv hx).choose_spec
  have hrpi : IsRobustPositivelyInvariant (fun x w => f x (κ x) w) Wset S :=
    fun x hx => (safe x hx).2
  refine ⟨κ, fun x hx => (safe x hx).1, hrpi, fun x w hx hstep hw k => ?_⟩
  have hk := rpi_mem_of_sequence hrpi hx hstep hw k
  exact ⟨hk, hS hk⟩

end ControlPaperLib.Safety
