import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Foundations.NagumoAndInvariance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Maximal output admissible sets for discrete linear systems

Gilbert and Tan (1991), *Linear systems with state and control constraints:
the theory and application of maximal output admissible sets*. The horizon
`k` includes time zero, so there are `k + 1` output observations.
-/

set_option autoImplicit false

namespace ControlPaperLib.Safety

open ControlPaperLib.Foundations Matrix Set Filter
open scoped Topology

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
  (Y : Set (Fin p → ℝ))

/-- Initial states satisfying the output constraint at times zero through `k`. -/
def outputAdmissibleStep (k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j ≤ k, C *ᵥ (A ^ j *ᵥ x) ∈ Y}

/-- Initial states satisfying the output constraint for all future times, including zero. -/
def maximalOutputAdmissibleSet : Set (Fin n → ℝ) :=
  {x | ∀ j : ℕ, C *ᵥ (A ^ j *ᵥ x) ∈ Y}

theorem maximalOutputAdmissibleSet_eq_iInter :
    maximalOutputAdmissibleSet A C Y = ⋂ k, outputAdmissibleStep A C Y k := by
  ext x
  exact ⟨fun hx => mem_iInter.mpr fun _ j _ => hx j,
    fun hx j => mem_iInter.mp hx j j le_rfl⟩

theorem outputAdmissibleStep_antitone : Antitone (outputAdmissibleStep A C Y) :=
  fun _ _ h _ hx j hj => hx j (hj.trans h)

variable {A C Y} {k : ℕ}

theorem maximalOutputAdmissibleSet_positivelyInvariant {x : Fin n → ℝ}
    (hx : x ∈ maximalOutputAdmissibleSet A C Y) :
    A *ᵥ x ∈ maximalOutputAdmissibleSet A C Y := by
  intro j
  rw [mulVec_mulVec x, ← pow_succ]
  exact hx (j + 1)

/-- Every positively invariant subset of the instantaneous constraint lies in the maximal set. -/
theorem maximalOutputAdmissibleSet_maximal {S : Set (Fin n → ℝ)}
    (hinv : ∀ x ∈ S, A *ᵥ x ∈ S) (hout : ∀ x ∈ S, C *ᵥ x ∈ Y) :
    S ⊆ maximalOutputAdmissibleSet A C Y := by
  intro x hx j
  apply hout
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact hinv _ ih

theorem outputAdmissibleStep_convex (hY : Convex ℝ Y) :
    Convex ℝ (outputAdmissibleStep A C Y k) := by
  simp only [outputAdmissibleStep, ofPred_forall]
  exact convex_iInter fun j => convex_iInter fun _ =>
    hY.linear_preimage (C.mulVecLin.comp (A ^ j).mulVecLin)

theorem maximalOutputAdmissibleSet_convex (hY : Convex ℝ Y) :
    Convex ℝ (maximalOutputAdmissibleSet A C Y) := by
  rw [maximalOutputAdmissibleSet_eq_iInter]
  exact convex_iInter fun _ => outputAdmissibleStep_convex hY

theorem outputAdmissibleStep_closed (hY : IsClosed Y) :
    IsClosed (outputAdmissibleStep A C Y k) := by
  simp only [outputAdmissibleStep, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    hY.preimage (C.mulVecLin.comp (A ^ j).mulVecLin).continuous_of_finiteDimensional

theorem maximalOutputAdmissibleSet_closed (hY : IsClosed Y) :
    IsClosed (maximalOutputAdmissibleSet A C Y) := by
  rw [maximalOutputAdmissibleSet_eq_iInter]
  exact isClosed_iInter fun _ => outputAdmissibleStep_closed hY

/-- Redundancy of the next output constraint makes the current set positively invariant. -/
theorem outputAdmissibleStep_positivelyInvariant_of_subset
    (hnext : outputAdmissibleStep A C Y k ⊆ {x | C *ᵥ (A ^ (k + 1) *ᵥ x) ∈ Y})
    {x : Fin n → ℝ} (hx : x ∈ outputAdmissibleStep A C Y k) :
    A *ᵥ x ∈ outputAdmissibleStep A C Y k := by
  intro j hj
  rw [mulVec_mulVec x, ← pow_succ]
  rcases hj.lt_or_eq with h | rfl
  · exact hx (j + 1) h
  · exact hnext hx

/-- A single redundant constraint certifies all later constraints. -/
theorem finite_determination_iff_subset :
    outputAdmissibleStep A C Y k = maximalOutputAdmissibleSet A C Y ↔
      outputAdmissibleStep A C Y k ⊆ {x | C *ᵥ (A ^ (k + 1) *ᵥ x) ∈ Y} := by
  constructor
  · intro h
    rw [h]
    exact fun _ hx => hx (k + 1)
  · intro hnext
    refine Subset.antisymm (maximalOutputAdmissibleSet_maximal
      (fun _ hx => outputAdmissibleStep_positivelyInvariant_of_subset hnext hx) ?_)
      (fun _ hx j _ => hx j)
    intro x hx
    simpa using hx 0 (Nat.zero_le k)

/-- Gilbert–Tan stopping criterion for consecutive finite horizons. -/
theorem finite_determination_of_eq_succ :
    outputAdmissibleStep A C Y (k + 1) = outputAdmissibleStep A C Y k ↔
      outputAdmissibleStep A C Y k = maximalOutputAdmissibleSet A C Y := by
  rw [finite_determination_iff_subset (k := k)]
  constructor
  · intro h x hx
    rw [← h] at hx
    exact hx (k + 1) le_rfl
  · intro hnext
    refine Subset.antisymm (outputAdmissibleStep_antitone A C Y (Nat.le_succ k)) ?_
    intro x hx j hj
    rcases Nat.le_succ_iff.mp hj with h | rfl
    · exact hx j h
    · exact hnext hx

/-- Observability through time `k` makes the stacked output map injective.
Its inverse on its image takes bounded output histories to bounded states. -/
theorem outputAdmissibleStep_bounded_of_observable
    (hobs : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ j < k + 1, C *ᵥ (A ^ j *ᵥ v) ≠ 0)
    (hY : Bornology.IsBounded Y) :
    Bornology.IsBounded (outputAdmissibleStep A C Y k) := by
  let F := (observabilityMatrix A C (k + 1)).mulVecLin
  have row (x : Fin n → ℝ) (j : Fin (k + 1)) (i : Fin p) :
      F x (j, i) = (C *ᵥ (A ^ (j : ℕ) *ᵥ x)) i := by
    rw [mulVec_mulVec]
    rfl
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hne
    obtain ⟨j, hj, hne'⟩ := hobs v hne
    apply hne'
    ext i
    exact (row v ⟨j, hj⟩ i).symm.trans (congrFun hv (⟨j, hj⟩, i))
  obtain ⟨_, _, hF⟩ := F.injective_iff_antilipschitz.mp inj
  obtain ⟨R, hR⟩ := hY.exists_norm_le
  refine (hF.isBounded_preimage (Metric.isBounded_closedBall
    (x := 0) (r := max R 0))).subset ?_
  intro x hx
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
  rintro ⟨j, i⟩
  rw [row]
  exact (norm_le_pi_norm _ i).trans
    ((hR _ (hx j (Nat.le_of_lt_succ j.isLt))).trans (le_max_left R 0))

theorem maximalOutputAdmissibleSet_compact_of_observable
    (hobs : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ j < k + 1, C *ᵥ (A ^ j *ᵥ v) ≠ 0)
    (hY : IsCompact Y) :
    IsCompact (maximalOutputAdmissibleSet A C Y) :=
  Metric.isCompact_of_isClosed_isBounded (maximalOutputAdmissibleSet_closed hY.isClosed)
    ((outputAdmissibleStep_bounded_of_observable hobs hY.isBounded).subset
      (fun _ hx j _ => hx j))

/-- Exponential decay uniformly brings every state in one bounded horizon
into a neighborhood of zero on which the output constraint holds. -/
theorem exists_finite_determination_of_exponential_decay
    (hdecay : ∃ M > (0 : ℝ), ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ (j : ℕ) (x : Fin n → ℝ),
      ‖A ^ j *ᵥ x‖ ≤ M * ρ ^ j * ‖x‖)
    (hbounded : ∃ k₀ : ℕ, Bornology.IsBounded (outputAdmissibleStep A C Y k₀))
    (hzero : 0 ∈ interior Y) :
    ∃ k : ℕ, outputAdmissibleStep A C Y k = maximalOutputAdmissibleSet A C Y := by
  obtain ⟨M, hM, ρ, hρ, hdec⟩ := hdecay
  obtain ⟨k₀, hb⟩ := hbounded
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hnear : C.mulVecLin ⁻¹' Y ∈ 𝓝 0 := by
    apply C.mulVecLin.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact mem_interior_iff_mem_nhds.mp hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hlim : Tendsto (fun j : ℕ => M * ρ ^ j * R) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).const_mul M).mul_const R
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  let k := max k₀ N
  refine ⟨k, finite_determination_iff_subset.mpr ?_⟩
  intro x hx
  have hx₀ := outputAdmissibleStep_antitone A C Y (le_max_left k₀ N) hx
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact ((hdec (k + 1) x).trans (mul_le_mul_of_nonneg_left (hR x hx₀)
    (mul_nonneg hM.le (pow_nonneg hρ.1 _)))).trans_lt
      (hN (k + 1) (Nat.le_succ_of_le (le_max_right k₀ N)))

/-- For an observable, exponentially stable system with compact output constraints
containing a neighborhood of zero, the maximal set is compact and finitely determined. -/
theorem maximalOutputAdmissibleSet_compact_and_finitely_determined {N : ℕ}
    (hdecay : ∃ M > (0 : ℝ), ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ (j : ℕ) (x : Fin n → ℝ),
      ‖A ^ j *ᵥ x‖ ≤ M * ρ ^ j * ‖x‖)
    (hobs : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ j < N, C *ᵥ (A ^ j *ᵥ v) ≠ 0)
    (hY : IsCompact Y) (hzero : 0 ∈ interior Y) :
    IsCompact (maximalOutputAdmissibleSet A C Y) ∧
      ∃ k : ℕ, outputAdmissibleStep A C Y k = maximalOutputAdmissibleSet A C Y := by
  have obs (v : Fin n → ℝ) (hv : v ≠ 0) : ∃ j < N + 1, C *ᵥ (A ^ j *ᵥ v) ≠ 0 := by
    obtain ⟨j, hj, hjv⟩ := hobs v hv
    exact ⟨j, Nat.lt_succ_of_lt hj, hjv⟩
  exact ⟨maximalOutputAdmissibleSet_compact_of_observable obs hY,
    exists_finite_determination_of_exponential_decay hdecay
      ⟨N, outputAdmissibleStep_bounded_of_observable obs hY.isBounded⟩ hzero⟩

/-- Stack the inequalities at each observation time. For `m` output inequalities
and a determining horizon `k`, this gives `(k + 1) * m` state inequalities. -/
theorem maximalOutputAdmissibleSet_eq_polytope_of_finite_determination {m : ℕ}
    {H : Matrix (Fin m) (Fin p) ℝ} {b : Fin m → ℝ}
    (hdet : outputAdmissibleStep A C (Polytope H b) k =
      maximalOutputAdmissibleSet A C (Polytope H b)) :
    ∃ (G : Matrix (Fin ((k + 1) * m)) (Fin n) ℝ) (d : Fin ((k + 1) * m) → ℝ),
      maximalOutputAdmissibleSet A C (Polytope H b) = Polytope G d := by
  let e : Fin (k + 1) × Fin m ≃ Fin ((k + 1) * m) := finProdFinEquiv
  let G : Matrix (Fin ((k + 1) * m)) (Fin n) ℝ :=
    fun r => observabilityMatrix A (H * C) (k + 1) (e.symm r)
  let d := fun r => b (e.symm r).2
  refine ⟨G, d, ?_⟩
  rw [← hdet]
  ext x
  change (∀ j ≤ k, ∀ i, (H *ᵥ (C *ᵥ (A ^ j *ᵥ x))) i ≤ b i) ↔
    ∀ r, (G *ᵥ x) r ≤ d r
  rw [← e.forall_congr_right]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc]
  simp only [Prod.forall, Fin.forall_iff, Nat.lt_succ_iff, G, d, mulVec,
    observabilityMatrix, e.symm_apply_apply]

end ControlPaperLib.Safety
