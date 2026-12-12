import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Foundations.GronwallAndComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! # Average consensus on a fixed weighted network

For the continuous-time protocol of Olfati-Saber and Murray (2004), balance
conserves the mean and gives a Dirichlet form on the underlying undirected
support. A lower bound on this form on the zero-sum subspace gives the decay
rate. On the complete graph the bound is attained for every trajectory.
-/

set_option autoImplicit false

namespace ControlPaperLib.Applications

open ControlPaperLib.Foundations Matrix Set Filter
open scoped Topology

noncomputable section

variable {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}

/-- Row-degree Laplacian. Self-loops cancel in its action. -/
def graphLaplacian (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, W i j) - W

theorem graphLaplacian_mulVec_apply (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) : (graphLaplacian W *ᵥ x) i = ∑ j, W i j * (x i - x j) := by
  rw [graphLaplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_apply_eq_sum,
    Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem graphLaplacian_mulVec_const (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    graphLaplacian W *ᵥ (fun _ => c) = 0 := by
  funext i
  simp [graphLaplacian_mulVec_apply]

theorem graphLaplacian_transpose_of_symm (hs : Wᵀ = W) :
    (graphLaplacian W)ᵀ = graphLaplacian W := by
  rw [graphLaplacian, transpose_sub, diagonal_transpose, hs]

theorem weightBalanced_of_symm (hs : Wᵀ = W) :
    ∀ i, ∑ j, W i j = ∑ j, W j i := by
  intro i
  exact Finset.sum_congr rfl fun j _ => congrArg (fun A => A j i) hs

/-- Balance makes the column sums of the row-degree Laplacian vanish. -/
theorem graphLaplacian_sum_mulVec_eq_zero
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) (x : Fin n → ℝ) :
    ∑ i, (graphLaplacian W *ᵥ x) i = 0 := by
  simp only [graphLaplacian_mulVec_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hb]
  rw [sub_eq_zero, Finset.sum_comm (f := fun i j => W i j * x j)]
  simp only [Finset.sum_mul]

/-- The Dirichlet identity also holds for a balanced, nonsymmetric weight matrix. -/
theorem graphLaplacian_quadForm_eq_balanced
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) (x : Fin n → ℝ) :
    x ⬝ᵥ (graphLaplacian W *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
  have hz := graphLaplacian_sum_mulVec_eq_zero hb (fun i => x i ^ 2)
  calc
    _ = (1 / 2 : ℝ) * (2 * (x ⬝ᵥ (graphLaplacian W *ᵥ x)) -
        ∑ i, (graphLaplacian W *ᵥ (fun j => x j ^ 2)) i) := by rw [hz]; ring
    _ = _ := by
      simp only [dotProduct, graphLaplacian_mulVec_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

theorem graphLaplacian_quadForm_eq_symm (hs : Wᵀ = W) (x : Fin n → ℝ) :
    x ⬝ᵥ (graphLaplacian W *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 :=
  graphLaplacian_quadForm_eq_balanced (weightBalanced_of_symm hs) x

theorem graphLaplacian_quadForm_nonneg (hw : ∀ i j, 0 ≤ W i j)
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (graphLaplacian W *ᵥ x) := by
  rw [graphLaplacian_quadForm_eq_balanced hb]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _))

theorem graphLaplacian_posSemidef (hw : ∀ i j, 0 ≤ W i j) (hs : Wᵀ = W) :
    (graphLaplacian W).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, graphLaplacian_transpose_of_symm hs]
  · rw [star_trivial]
    exact graphLaplacian_quadForm_nonneg hw (weightBalanced_of_symm hs) x

/-- Zero energy means agreement on every positive-weight arc. -/
theorem graphLaplacian_quadForm_eq_zero_iff (hw : ∀ i j, 0 ≤ W i j)
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) (x : Fin n → ℝ) :
    x ⬝ᵥ (graphLaplacian W *ᵥ x) = 0 ↔ ∀ i j, 0 < W i j → x i = x j := by
  rw [graphLaplacian_quadForm_eq_balanced hb, mul_eq_zero, or_iff_right (by norm_num)]
  have hn (i j : Fin n) := mul_nonneg (hw i j) (sq_nonneg (x i - x j))
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn i j),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn _ j), Finset.mem_univ, forall_const,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h i j hij => (h i j).resolve_left hij.ne',
    fun h i j => (hw i j).eq_or_lt.imp Eq.symm (h i j)⟩

theorem graphLaplacian_mulVec_eq_zero_iff (hw : ∀ i j, 0 ≤ W i j)
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) (x : Fin n → ℝ) :
    graphLaplacian W *ᵥ x = 0 ↔ ∀ i j, 0 < W i j → x i = x j := by
  constructor
  · intro h
    exact (graphLaplacian_quadForm_eq_zero_iff hw hb x).mp (by rw [h, dotProduct_zero])
  · intro h
    funext i
    rw [graphLaplacian_mulVec_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    rcases (hw i j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i j hp, sub_self, mul_zero]

/-- For balanced networks the kernel dimension counts weak components of the
positive-weight support. In particular this counts components for symmetric weights. -/
theorem graphLaplacian_finrank_ker (hw : ∀ i j, 0 ≤ W i j)
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) :
    Module.finrank ℝ (graphLaplacian W).toLin'.ker =
      Nat.card (SimpleGraph.fromRel (fun i j => 0 < W i j)).ConnectedComponent := by
  classical
  let G := SimpleGraph.fromRel (fun i j => 0 < W i j)
  have hk : (graphLaplacian W).toLin'.ker = (G.lapMatrix ℝ).toLin'.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, toLin'_apply, toLin'_apply,
      graphLaplacian_mulVec_eq_zero_iff hw hb, G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    constructor
    · intro h i j hij
      exact hij.2.elim (h i j) fun hji => (h j i hji).symm
    · intro h i j hij
      by_cases he : i = j
      · rw [he]
      · exact h i j ⟨he, Or.inl hij⟩
  rw [hk, ← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  exact Nat.card_eq_fintype_card.symm

/-- Arithmetic mean of the scalar states. -/
def stateAverage (x : Fin n → ℝ) : ℝ := (∑ i, x i) / (n : ℝ)

/-- State relative to its instantaneous mean. -/
def disagreement (x : Fin n → ℝ) (i : Fin n) : ℝ := x i - stateAverage x

theorem sum_disagreement (x : Fin n → ℝ) : ∑ i, disagreement x i = 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  simp only [disagreement, stateAverage, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), sub_self]

private theorem exp_eq_on_Ici {V : ℝ → ℝ} {k : ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt V (k * V t) (Ici 0) t) :
    ∀ t ≥ 0, V t = Real.exp (k * t) * V 0 := by
  intro t ht
  refine le_antisymm (exp_decay_on_Ici hd (fun _ _ => le_rfl) t ht) ?_
  have h := exp_decay_on_Ici (V := fun s => -V s) (k := k)
    (d := fun s => -(k * V s)) (fun s hs => (hd s hs).neg)
    (fun _ _ => by rw [mul_neg]) t ht
  simpa only [mul_neg, neg_le_neg_iff] using h

variable {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}

/-- The total state is a first integral of the balanced consensus dynamics. -/
theorem consensus_sum_invariant (hb : ∀ i, ∑ j, W i j = ∑ j, W j i)
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x) :
    ∀ t ≥ 0, ∑ i, x t i = ∑ i, a i := by
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun s => ∑ i, x s i) (0 * ∑ i, x t i) (Ici 0) t := by
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun i _ => hasDerivWithinAt_pi.mp (hx.2 t ht) i)
    simpa only [Pi.neg_apply, Finset.sum_neg_distrib, graphLaplacian_sum_mulVec_eq_zero hb,
      neg_zero, zero_mul] using h
  intro t ht
  simpa [hx.1] using exp_eq_on_Ici hd t ht

theorem consensus_average_invariant (hb : ∀ i, ∑ j, W i j = ∑ j, W j i)
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x) :
    ∀ t ≥ 0, stateAverage (x t) = stateAverage a := by
  intro t ht
  rw [stateAverage, stateAverage, consensus_sum_invariant hb hx t ht]

/-- Center the trajectory at its conserved mean before differentiating. -/
private theorem consensus_energy_deriv (hb : ∀ i, ∑ j, W i j = ∑ j, W j i)
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x)
    (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s => ∑ i, (x s i - stateAverage a) ^ 2)
      (-2 * (disagreement (x t) ⬝ᵥ (graphLaplacian W *ᵥ disagreement (x t)))) (Ici 0) t := by
  have hL : graphLaplacian W *ᵥ disagreement (x t) = graphLaplacian W *ᵥ x t := by
    change graphLaplacian W *ᵥ (x t - fun _ => stateAverage (x t)) = _
    rw [mulVec_sub, graphLaplacian_mulVec_const, sub_zero]
  rw [hL, dotProduct, Finset.mul_sum]
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hi := (hasDerivWithinAt_pi.mp (hx.2 t ht) i).sub_const (stateAverage a)
  simp only [disagreement, consensus_average_invariant hb hx t ht]
  convert hi.pow 2 using 1
  simp only [Pi.neg_apply]
  ring

/-- A positive spectral gap on zero-sum vectors gives exponential decay of
squared disagreement and convergence of every state to the initial mean. -/
theorem consensus_exponential_convergence {lam2 : ℝ}
    (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) (hlam : 0 < lam2)
    (hgap : ∀ δ : Fin n → ℝ, ∑ i, δ i = 0 →
      lam2 * ∑ i, (δ i) ^ 2 ≤ δ ⬝ᵥ (graphLaplacian W *ᵥ δ))
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x) :
    (∀ t ≥ 0, ∑ i, (x t i - stateAverage a) ^ 2 ≤
      Real.exp (-2 * lam2 * t) * ∑ i, (a i - stateAverage a) ^ 2) ∧
    Tendsto x atTop (𝓝 (fun _ => stateAverage a)) := by
  have hdec := exp_decay_on_Ici (k := -2 * lam2) (consensus_energy_deriv hb hx) (by
    intro t ht
    have h := hgap _ (sum_disagreement (x t))
    rw [← consensus_average_invariant hb hx t ht, mul_assoc]
    exact mul_le_mul_of_nonpos_left h (by norm_num))
  rw [hx.1] at hdec
  refine ⟨hdec, tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun t : ℝ => Real.exp (-2 * lam2 * t) *
      ∑ j, (a j - stateAverage a) ^ 2) atTop (𝓝 0) := by
    have hk : -2 * lam2 < 0 := mul_neg_of_neg_of_pos (by norm_num) hlam
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hk)).mul_const (∑ j, (a j - stateAverage a) ^ 2)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually_lt_const (sq_pos_of_pos hε)]
    with t ht he
  have hi : (x t i - stateAverage a) ^ 2 ≤ ∑ j, (x t j - stateAverage a) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x t j - stateAverage a)) (Finset.mem_univ i)
  simpa only [Real.dist_eq, abs_of_pos hε] using
    sq_lt_sq.mp ((hi.trans (hdec t ht)).trans_lt he)

/-- Unit weights on all distinct pairs of vertices of the complete graph. -/
def completeGraphWeights (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

theorem completeGraphWeights_nonneg (i j : Fin n) : 0 ≤ completeGraphWeights n i j := by
  by_cases hij : i = j <;> simp [completeGraphWeights, hij]

theorem completeGraphWeights_symm (n : ℕ) :
    (completeGraphWeights n)ᵀ = completeGraphWeights n := by
  ext i j
  simp [completeGraphWeights, eq_comm]

/-- The complete-graph Laplacian acts as multiplication by the vertex count
on the entire zero-sum subspace. -/
theorem completeGraph_mulVec_of_sum_eq_zero (δ : Fin n → ℝ) (hδ : ∑ i, δ i = 0) :
    graphLaplacian (completeGraphWeights n) *ᵥ δ = (n : ℝ) • δ := by
  funext i
  rw [graphLaplacian_mulVec_apply]
  calc
    _ = ∑ j, (δ i - δ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [completeGraphWeights, hij]
    _ = _ := by simp [Finset.sum_sub_distrib, hδ]

theorem completeGraph_spectral_gap (δ : Fin n → ℝ) (hδ : ∑ i, δ i = 0) :
    (n : ℝ) * ∑ i, (δ i) ^ 2 = δ ⬝ᵥ (graphLaplacian (completeGraphWeights n) *ᵥ δ) := by
  rw [completeGraph_mulVec_of_sum_eq_zero δ hδ, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

/-- On the complete graph the squared disagreement decays exactly at rate twice
the vertex count, including for initial states already at consensus. -/
theorem completeGraph_consensus_exponential_convergence (hn : 2 ≤ n)
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian (completeGraphWeights n) *ᵥ z)) a x) :
    (∀ t ≥ 0, ∑ i, (x t i - stateAverage a) ^ 2 =
      Real.exp (-2 * (n : ℝ) * t) * ∑ i, (a i - stateAverage a) ^ 2) ∧
    Tendsto x atTop (𝓝 (fun _ => stateAverage a)) := by
  have hb := weightBalanced_of_symm (completeGraphWeights_symm n)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hn)
  refine ⟨?_, (consensus_exponential_convergence hb hn'
    (fun δ hδ => (completeGraph_spectral_gap δ hδ).le) hx).2⟩
  have he := exp_eq_on_Ici (V := fun t => ∑ i, (x t i - stateAverage a) ^ 2)
    (k := -2 * (n : ℝ)) (by
      intro t ht
      have h := consensus_energy_deriv hb hx t ht
      rw [← completeGraph_spectral_gap _ (sum_disagreement (x t))] at h
      simpa only [mul_assoc, disagreement, consensus_average_invariant hb hx t ht] using h)
  rwa [hx.1] at he

end

end ControlPaperLib.Applications
