import ControlPaperLib.Applications.NetworkConsensus
import Mathlib.Analysis.Matrix.PosDef

/-! # Algebraic connectivity and the Fiedler rate for average consensus

The spectral theorem orders eigenvalues with multiplicity. Connectivity makes
the last eigenvalue in descending order a simple zero, and the preceding
eigenvalue controls disagreement. For balanced directed networks the same
argument applies to the symmetric part of the Laplacian.
-/

set_option autoImplicit false

namespace ControlPaperLib.Applications

open ControlPaperLib.Foundations Matrix Set Filter WithLp
open scoped Topology RealInnerProductSpace

noncomputable section

variable {n : ℕ} {W L : Matrix (Fin n) (Fin n) ℝ}

/-- The Euclidean unit sphere orthogonal to the constant vectors. -/
def zeroSumUnitSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {v | ∑ i, v i = 0 ∧ ∑ i, (v i) ^ 2 = 1}

theorem zeroSumUnitSphere_nonempty (hn : 2 ≤ n) : (zeroSumUnitSphere n).Nonempty := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let c := Real.sqrt (1 / 2)
  let v : Fin n → ℝ := Pi.single i c - Pi.single j c
  refine ⟨v, ?_, ?_⟩
  · simp [v, Finset.sum_sub_distrib, Pi.single_apply]
  · change ∑ k, (v k) ^ 2 = 1
    have h : v ⬝ᵥ v = 1 := by
      rw [show v = Pi.single i c - Pi.single j c from rfl, dotProduct_sub, dotProduct_single,
        dotProduct_single]
      simp [hij, hij.symm]
      nlinarith [show c ^ 2 = 1 / 2 from Real.sq_sqrt (by norm_num)]
    simpa only [dotProduct, sq] using h

theorem zeroSumUnitSphere_isCompact (n : ℕ) : IsCompact (zeroSumUnitSphere n) := by
  refine (isCompact_Icc (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)) ?_
  intro v hv
  have h (i : Fin n) : (v i) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => (v j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hv.2
  exact ⟨fun i => by dsimp; nlinarith [h i], fun i => by dsimp; nlinarith [h i]⟩

/-- The penultimate entry of the descending real spectrum, counting multiplicity. -/
def secondSmallestEigenvalue (hn : 2 ≤ n) (hL : L.IsHermitian) : ℝ :=
  hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩

private theorem simple_zero (hw : ∀ i j, 0 ≤ W i j) (hs : Wᵀ = W)
    (hc : (SimpleGraph.fromRel (fun i j => 0 < W i j)).Connected)
    (hL : (graphLaplacian W).IsHermitian) :
    ∃ k, ∀ i, hL.eigenvalues₀ i = 0 ↔ i = k := by
  have hk := graphLaplacian_finrank_ker hw (weightBalanced_of_symm hs)
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hk
  have hr := (graphLaplacian W).toLin'.finrank_range_add_finrank_ker
  rw [hk, Module.finrank_pi] at hr
  change (graphLaplacian W).rank + 1 = _ at hr
  have ht := (graphLaplacian W).toEuclideanLin.finrank_range_add_finrank_ker
  have hrank : Module.finrank ℝ (graphLaplacian W).toEuclideanLin.range =
      (graphLaplacian W).rank := by
    rw [toEuclideanLin, toLpLin_eq_toLin, ← rank_eq_finrank_range_toLin]
  rw [finrank_euclideanSpace, hrank] at ht
  have hcard : Finset.card {i | hL.eigenvalues₀ i = 0} = 1 := by
    have he := (isSymmetric_toEuclideanLin_iff.mpr hL).card_filter_eigenvalues_eq
      finrank_euclideanSpace 0
    rw [Module.End.eigenspace_zero] at he
    exact he.trans (Nat.add_left_cancel (ht.trans hr.symm))
  obtain ⟨k, hk'⟩ := Finset.card_eq_one.mp hcard
  exact ⟨k, fun i => by simpa using Finset.ext_iff.mp hk' i⟩

private theorem second_pos (hn : 2 ≤ n) (hw : ∀ i j, 0 ≤ W i j) (hs : Wᵀ = W)
    (hc : (SimpleGraph.fromRel (fun i j => 0 < W i j)).Connected)
    (hL : (graphLaplacian W).IsHermitian) :
    0 < secondSmallestEigenvalue hn hL ∧
      hL.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ = 0 := by
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  have hnonneg (i : Fin (Fintype.card (Fin n))) : 0 ≤ hL.eigenvalues₀ i := by
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have h := (graphLaplacian_posSemidef hw hs).eigenvalues_nonneg (e i)
    simpa only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using h
  obtain ⟨k, hk⟩ := simple_zero hw hs hc hL
  have hlast : hL.eigenvalues₀ last = 0 := by
    refine le_antisymm ((hL.eigenvalues₀_antitone ?_).trans_eq ((hk k).mpr rfl)) (hnonneg _)
    have := k.isLt.trans_eq (Fintype.card_fin n)
    change k.val ≤ n - 1
    omega
  refine ⟨lt_of_le_of_ne (hnonneg _) ?_, hlast⟩
  intro he
  have h := ((hk _).mp he.symm).trans ((hk last).mp hlast).symm
  have hv : n - 2 = n - 1 := congrArg Fin.val h
  omega

private theorem kernel_constant (hw : ∀ i j, 0 ≤ W i j) (hs : Wᵀ = W)
    (hc : (SimpleGraph.fromRel (fun i j => 0 < W i j)).Connected)
    {v : Fin n → ℝ} (hv : graphLaplacian W *ᵥ v = 0) (i j : Fin n) : v i = v j := by
  have ha := (graphLaplacian_mulVec_eq_zero_iff hw (weightBalanced_of_symm hs) v).mp hv
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc.preconnected i j)
  induction h with
  | refl => rfl
  | @tail u w _ huw ih =>
    exact ih.trans (huw.2.elim (ha u w) fun hwu => (ha w u hwu).symm)

private theorem ordered_eigenvector (hL : L.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    let b := (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvectorBasis finrank_euclideanSpace
    L *ᵥ (b i).ofLp = hL.eigenvalues₀ i • (b i).ofLp := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr hL).apply_eigenvectorBasis
    finrank_euclideanSpace i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp) h

/-- Expansion in an orthonormal eigenbasis removes the constant mode. -/
private theorem rayleigh_bound (hn : 2 ≤ n) (hw : ∀ i j, 0 ≤ W i j) (hs : Wᵀ = W)
    (hc : (SimpleGraph.fromRel (fun i j => 0 < W i j)).Connected)
    (hL : (graphLaplacian W).IsHermitian) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    secondSmallestEigenvalue hn hL * ∑ i, (v i) ^ 2 ≤ v ⬝ᵥ (graphLaplacian W *ᵥ v) := by
  let T := (graphLaplacian W).toEuclideanLin
  have hT := isSymmetric_toEuclideanLin_iff.mpr hL
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let y : EuclideanSpace ℝ (Fin n) := toLp 2 v
  let last : Fin (Fintype.card (Fin n)) := ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  have hz : graphLaplacian W *ᵥ (b last).ofLp = 0 := by
    rw [show graphLaplacian W *ᵥ (b last).ofLp = hL.eigenvalues₀ last • (b last).ofLp from
      ordered_eigenvector hL last, (second_pos hn hw hs hc hL).2, zero_smul]
  have horth : (b.repr y) last = 0 := by
    obtain ⟨j⟩ := hc.nonempty
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change ∑ i, v i * (b last).ofLp i = 0
    simp_rw [fun i => kernel_constant hw hs hc hz i j, ← Finset.sum_mul, hv, zero_mul]
  have hq : v ⬝ᵥ (graphLaplacian W *ᵥ v) = ⟪T y, y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have hnorm : ∑ i, (v i) ^ 2 = ‖b.repr y‖ ^ 2 := by
    rw [b.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [hq, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, hnorm, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcoeff : (b.repr (T y)) i = hL.eigenvalues₀ i * (b.repr y) i :=
    hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace y i
  rw [hcoeff, mul_left_comm, ← sq]
  by_cases hi : i = last
  · simp [hi, horth]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply hL.eigenvalues₀_antitone
  have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
  have := i.isLt.trans_eq (Fintype.card_fin n)
  change i.val ≤ n - 2
  omega

/-- Rayleigh and spectral characterizations of the algebraic connectivity of a Laplacian. -/
structure IsAlgebraicConnectivity (L : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop where
  positive : 0 < r
  leastPositive : IsLeast {μ : ℝ | μ ∈ spectrum ℝ L ∧ 0 < μ} r
  bound : ∀ v : Fin n → ℝ, ∑ i, v i = 0 → r * ∑ i, (v i) ^ 2 ≤ v ⬝ᵥ (L *ᵥ v)
  attained : ∃ v ∈ zeroSumUnitSphere n, v ≠ 0 ∧ L *ᵥ v = r • v ∧ v ⬝ᵥ (L *ᵥ v) = r

theorem IsAlgebraicConnectivity.minimum {r : ℝ} (h : IsAlgebraicConnectivity L r) :
    IsLeast ((fun v => v ⬝ᵥ (L *ᵥ v)) '' zeroSumUnitSphere n) r := by
  obtain ⟨v, hv, _, _, he⟩ := h.attained
  refine ⟨⟨v, hv, he⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa only [hw.2, mul_one] using h.bound w hw.1

/-- The Rayleigh quotient also attains its infimum without unit normalization. -/
theorem IsAlgebraicConnectivity.quotient_minimum {r : ℝ} (h : IsAlgebraicConnectivity L r) :
    IsLeast ((fun v => (v ⬝ᵥ (L *ᵥ v)) / ∑ i, (v i) ^ 2) ''
      {v : Fin n → ℝ | ∑ i, v i = 0 ∧ v ≠ 0}) r := by
  obtain ⟨v, hv, hn, _, he⟩ := h.attained
  refine ⟨⟨v, ⟨hv.1, hn⟩, by simp only [he, hv.2, div_one]⟩, ?_⟩
  rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
  have hp : 0 < ∑ i, (w i) ^ 2 := by
    simpa only [star_trivial, dotProduct, sq] using dotProduct_star_self_pos_iff.mpr hne
  exact (le_div_iff₀ hp).mpr (h.bound w hw)

private theorem least_positive_eigenvalue (hn : 2 ≤ n) (hL : L.IsHermitian)
    (hp : 0 < secondSmallestEigenvalue hn hL)
    (hz : hL.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ = 0) :
    IsLeast {μ : ℝ | μ ∈ spectrum ℝ L ∧ 0 < μ} (secondSmallestEigenvalue hn hL) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k : Fin (Fintype.card (Fin n)) := ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
  refine ⟨⟨?_, hp⟩, ?_⟩
  · simpa only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, k,
      secondSmallestEigenvalue] using hL.eigenvalues_mem_spectrum_real (e k)
  rintro μ ⟨hμ, hpos⟩
  rw [hL.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  let i := e.symm j
  change 0 < hL.eigenvalues₀ i at hpos
  have hne : i.val ≠ n - 1 := by
    intro he
    exact hpos.ne' ((congrArg hL.eigenvalues₀ (Fin.ext he)).trans hz)
  have := i.isLt.trans_eq (Fintype.card_fin n)
  exact hL.eigenvalues₀_antitone (show i ≤ k from show i.val ≤ n - 2 by omega)

/-- For connected undirected support, the second smallest eigenvalue is the
strictly positive minimum of the Laplacian energy on the zero-sum unit sphere. -/
theorem graphLaplacian_algebraic_connectivity (hn : 2 ≤ n) (hw : ∀ i j, 0 ≤ W i j)
    (hs : Wᵀ = W) (hc : (SimpleGraph.fromRel (fun i j => 0 < W i j)).Connected) :
    IsAlgebraicConnectivity (graphLaplacian W)
      (secondSmallestEigenvalue hn (graphLaplacian_posSemidef hw hs).isHermitian) := by
  have hL := (graphLaplacian_posSemidef hw hs).isHermitian
  obtain ⟨hp, hz⟩ := second_pos hn hw hs hc hL
  refine ⟨hp, least_positive_eigenvalue hn hL hp hz, rayleigh_bound hn hw hs hc hL, ?_⟩
  let k : Fin (Fintype.card (Fin n)) := ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
  let b := (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvectorBasis finrank_euclideanSpace
  let v := (b k).ofLp
  have he : graphLaplacian W *ᵥ v = secondSmallestEigenvalue hn hL • v :=
    ordered_eigenvector hL k
  have hsum := graphLaplacian_sum_mulVec_eq_zero (weightBalanced_of_symm hs) v
  rw [he] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hu : ∑ i, (v i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq (b k), b.norm_eq_one, one_pow]
  refine ⟨v, ⟨(mul_eq_zero.mp hsum).resolve_left hp.ne', hu⟩,
    (ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero k), he, ?_⟩
  rw [he, dotProduct_smul, smul_eq_mul, dotProduct]
  simp only [← sq, hu, mul_one]

/-- The symmetric part of a real matrix, used for both weights and Laplacians. -/
def symmetricPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

theorem symmetricPart_symm (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmetricPart A)ᵀ = symmetricPart A := by
  rw [symmetricPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem symmetricPart_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmetricPart A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, symmetricPart_symm]

/-- Balance identifies the symmetric part with the Laplacian of the averaged weights. -/
theorem graphLaplacian_symmetricPart (hb : ∀ i, ∑ j, W i j = ∑ j, W j i) :
    graphLaplacian (symmetricPart W) = symmetricPart (graphLaplacian W) := by
  have hdeg (i : Fin n) : ∑ j, symmetricPart W i j = ∑ j, W i j := by
    simp only [symmetricPart, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, transpose_apply,
      ← Finset.mul_sum, Finset.sum_add_distrib, hb i]
    ring
  rw [graphLaplacian, graphLaplacian, funext hdeg, symmetricPart, symmetricPart,
    transpose_sub, diagonal_transpose]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

theorem symmetricPart_quadForm (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (symmetricPart A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  rw [symmetricPart, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
    dotProduct_mulVec v Aᵀ, vecMul_transpose, dotProduct_comm (A *ᵥ v)]
  ring

/-- Directed reachability via positive arcs implies connected symmetrized support.
Self-loops require no edge in the simple graph. -/
theorem symmetricPart_connected_of_strongly_connected (hn : 2 ≤ n)
    (hw : ∀ i j, 0 ≤ W i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => 0 < W u v) i j) :
    (SimpleGraph.fromRel (fun i j => 0 < symmetricPart W i j)).Connected := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun i j => ?_⟩
  induction hc i j with
  | refl => exact .rfl
  | @tail u v _ huv ih =>
    by_cases he : u = v
    · exact he ▸ ih
    refine ih.trans (SimpleGraph.Adj.reachable ⟨he, Or.inl ?_⟩)
    exact mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (add_pos_of_pos_of_nonneg huv (hw v u))

/-- The Fiedler value of the symmetric part of a strongly connected balanced digraph. -/
theorem balanced_graphLaplacian_algebraic_connectivity (hn : 2 ≤ n)
    (hw : ∀ i j, 0 ≤ W i j) (hb : ∀ i, ∑ j, W i j = ∑ j, W j i)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => 0 < W u v) i j) :
    IsAlgebraicConnectivity (symmetricPart (graphLaplacian W))
      (secondSmallestEigenvalue hn (symmetricPart_isHermitian (graphLaplacian W))) := by
  have hw' (i j) : 0 ≤ symmetricPart W i j :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (add_nonneg (hw i j) (hw j i))
  have h := graphLaplacian_algebraic_connectivity hn hw' (symmetricPart_symm W)
    (symmetricPart_connected_of_strongly_connected hn hw hc)
  suffices ∀ hL : (symmetricPart (graphLaplacian W)).IsHermitian,
      IsAlgebraicConnectivity (symmetricPart (graphLaplacian W))
        (secondSmallestEigenvalue hn hL) from this _
  rw [← graphLaplacian_symmetricPart hb]
  exact fun _ => h

variable {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}

/-- Average consensus with explicit bounds in squared distance and Euclidean norm. -/
structure ConsensusAtRate (x : ℝ → Fin n → ℝ) (r : ℝ) : Prop where
  average : ∀ t ≥ 0, stateAverage (x t) = stateAverage (x 0)
  squared : ∀ t ≥ 0, ∑ i, (x t i - stateAverage (x 0)) ^ 2 ≤
    Real.exp (-2 * r * t) * ∑ i, (x 0 i - stateAverage (x 0)) ^ 2
  norm : ∀ t ≥ 0, ‖toLp 2 (disagreement (x t))‖ ≤
    Real.exp (-r * t) * ‖toLp 2 (disagreement (x 0))‖
  limit : Tendsto x atTop (𝓝 (fun _ => stateAverage (x 0)))

private theorem consensus_of_bound {r : ℝ} (hb : ∀ i, ∑ j, W i j = ∑ j, W j i)
    (hp : 0 < r)
    (h : ∀ v : Fin n → ℝ, ∑ i, v i = 0 → r * ∑ i, (v i) ^ 2 ≤ v ⬝ᵥ (graphLaplacian W *ᵥ v))
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x) :
    ConsensusAtRate x r := by
  obtain ⟨hsq, hlim⟩ := consensus_exponential_convergence hb hp h hx
  have hav := consensus_average_invariant hb hx
  refine ⟨by rwa [hx.1], by rwa [hx.1], ?_, by rwa [hx.1]⟩
  intro t ht
  have hexp : Real.exp (-r * t) ^ 2 = Real.exp (-2 * r * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [mul_pow, hexp, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [ofLp_toLp, disagreement, hav t ht, hx.1] using hsq t ht

/-- A connected undirected network converges at its second eigenvalue, with no
additional hypothesis on the Rayleigh quotient. -/
theorem undirected_consensus_fiedler_rate (hn : 2 ≤ n) (hw : ∀ i j, 0 ≤ W i j)
    (hs : Wᵀ = W) (hc : (SimpleGraph.fromRel (fun i j => 0 < W i j)).Connected)
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x) :
    ConsensusAtRate x (secondSmallestEigenvalue hn (graphLaplacian_posSemidef hw hs).isHermitian) := by
  have h := graphLaplacian_algebraic_connectivity hn hw hs hc
  exact consensus_of_bound (weightBalanced_of_symm hs) h.positive h.bound hx

/-- A strongly connected balanced digraph preserves the initial mean and
converges at least as fast as the Fiedler rate of the symmetric part. -/
theorem balanced_digraph_consensus_fiedler_rate (hn : 2 ≤ n)
    (hw : ∀ i j, 0 ≤ W i j) (hb : ∀ i, ∑ j, W i j = ∑ j, W j i)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => 0 < W u v) i j)
    (hx : IsForwardSolutionIci (fun z => -(graphLaplacian W *ᵥ z)) a x) :
    ConsensusAtRate x
      (secondSmallestEigenvalue hn (symmetricPart_isHermitian (graphLaplacian W))) := by
  have h := balanced_graphLaplacian_algebraic_connectivity hn hw hb hc
  refine consensus_of_bound hb h.positive (fun v hv => ?_) hx
  exact (h.bound v hv).trans_eq (symmetricPart_quadForm _ _)

end

end ControlPaperLib.Applications
