import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.Composition.PassivityAndSmallGain
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Maximum-form small gain for finite networks

The cycle criterion is proved by vertex elimination. When restoring a vertex we
solve a scalar strictly increasing equation for each incident constraint, so
even a flat gain causes no loss of strictness. The trajectory argument uses the
original component derivatives and requires no differentiability of the path.

Reference: S. N. Dashkovskiy, B. S. Rüffer and F. R. Wirth, SIAM J. Control
Optim. 48 (2010), 4089–4118.
-/

set_option autoImplicit false

namespace ControlPaperLib.Composition

open ControlPaperLib.Foundations Matrix Set Filter
open scoped Matrix Topology NNReal ENNReal

noncomputable section

variable {N : ℕ} {Γ : Fin N → Fin N → ℝ → ℝ} {σ : Fin N → ℝ → ℝ}

/-- Gains on the positive ray, including zero and all class K-infinity gains. -/
structure IsNetworkGain (g : ℝ → ℝ) : Prop where
  map_zero : g 0 = 0
  continuousOn : ContinuousOn g (Ici 0)
  mono : MonotoneOn g (Ici 0)

section Scalar

variable {f g : ℝ → ℝ}

theorem IsNetworkGain.of_classK (hf : IsClassK f) : IsNetworkGain f :=
  ⟨hf.zero_eq, hf.continuousOn, hf.strictMonoOn.monotoneOn⟩

theorem IsNetworkGain.nonneg (hf : IsNetworkGain f) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f r :=
  hf.map_zero.ge.trans (hf.mono (le_refl (0 : ℝ)) hr hr)

private theorem gain_comp (hf : IsNetworkGain f) (hg : IsNetworkGain g) :
    IsNetworkGain (f ∘ g) :=
  ⟨by simp [hg.map_zero, hf.map_zero],
    hf.continuousOn.comp hg.continuousOn (fun _ hx => hg.nonneg hx),
    hf.mono.comp hg.mono (fun _ hx => hg.nonneg hx)⟩

private theorem gain_max (hf : IsNetworkGain f) (hg : IsNetworkGain g) :
    IsNetworkGain (fun x => max (f x) (g x)) :=
  ⟨by simp [hf.map_zero, hg.map_zero], hf.continuousOn.sup hg.continuousOn,
    hf.mono.max hg.mono⟩

private theorem gain_add (hf : IsNetworkGain f) (hg : IsClassKInf g) :
    IsClassKInf (fun x => f x + g x) :=
  ⟨⟨by simp [hf.map_zero, hg.zero_eq], hf.continuousOn.add hg.continuousOn,
    fun _ hx _ hy h => add_lt_add_of_le_of_lt (hf.mono hx hy h.le) (hg.strictMonoOn hx hy h)⟩,
    tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun _ hx =>
      le_add_of_nonneg_left (hf.nonneg hx)) hg.tendsto_atTop⟩

private theorem classKInf_id : IsClassKInf (fun x => x) :=
  ⟨⟨rfl, continuousOn_id, fun _ _ _ _ h => h⟩, tendsto_id⟩

private theorem classKInf_min (hf : IsClassKInf f) (hg : IsClassKInf g) :
    IsClassKInf (fun x => min (f x) (g x)) := by
  refine ⟨⟨by simp [hf.zero_eq, hg.zero_eq], hf.continuousOn.inf hg.continuousOn,
    fun _ hx _ hy h => min_lt_min (hf.strictMonoOn hx hy h) (hg.strictMonoOn hx hy h)⟩,
    tendsto_atTop.mpr fun b => ?_⟩
  filter_upwards [hf.tendsto_atTop.eventually_ge_atTop b,
    hg.tendsto_atTop.eventually_ge_atTop b] with _ h k
  exact le_min h k

/-- Inverse on the nonnegative ray. Values at negative arguments are immaterial. -/
def gainInverse (f : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn f (Ici 0)

private theorem gain_preimage (hf : IsClassKInf f) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ Ici (0 : ℝ), f x = y := by
  obtain ⟨b, hb, hby⟩ := ((eventually_ge_atTop 0).and
    (hf.tendsto_atTop.eventually_ge_atTop y)).exists
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb (hf.continuousOn.mono Icc_subset_Ici_self)
    (show y ∈ Icc (f 0) (f b) from ⟨hf.zero_eq.le.trans hy, hby⟩)
  exact ⟨x, hx.1, he⟩

theorem apply_gainInverse (hf : IsClassKInf f) {y : ℝ} (hy : 0 ≤ y) :
    f (gainInverse f y) = y :=
  (Function.invFunOn_pos (gain_preimage hf hy)).2

theorem gainInverse_apply (hf : IsClassKInf f) {x : ℝ} (hx : 0 ≤ x) :
    gainInverse f (f x) = x :=
  hf.strictMonoOn.injOn (Function.invFunOn_pos (gain_preimage hf (hf.nonneg hx))).1
    hx (apply_gainInverse hf (hf.nonneg hx))

theorem gainInverse_classKInf (hf : IsClassKInf f) : IsClassKInf (gainInverse f) := by
  have hn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gainInverse f y :=
    (Function.invFunOn_pos (gain_preimage hf hy)).1
  have hm : StrictMonoOn (gainInverse f) (Ici 0) := by
    intro a ha b hb hab
    rw [← hf.strictMonoOn.lt_iff_lt (hn ha) (hn hb), apply_gainInverse hf ha,
      apply_gainInverse hf hb]
    exact hab
  refine ⟨⟨by simpa only [hf.zero_eq] using gainInverse_apply hf (le_refl 0), ?_, hm⟩,
    tendsto_atTop.mpr fun b => ?_⟩
  · let p : Ici (0 : ℝ) → Ici (0 : ℝ) := fun x => ⟨gainInverse f x, hn x.property⟩
    have hp : StrictMono p := fun a b h => hm a.property b.property h
    have hsurj : Function.Surjective p := fun x =>
      ⟨⟨f x, hf.nonneg x.property⟩, Subtype.ext (gainInverse_apply hf x.property)⟩
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtype_val.comp (hp.orderIsoOfSurjective p hsurj).continuous)
  · have hb := le_max_right b (0 : ℝ)
    filter_upwards [eventually_ge_atTop (f (max b 0))] with y hy
    exact (le_max_left b 0).trans ((gainInverse_apply hf hb).ge.trans
      (hm.monotoneOn (hf.nonneg hb) ((hf.nonneg hb).trans hy) hy))

end Scalar

/-- The maximum gain operator, defined row by row. -/
def maxGain [NeZero N] (Γ : Fin N → Fin N → ℝ → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => Γ i j (x j)

/-- The intermediate vertices are listed in composition order, excluding both endpoints. -/
def walkGain (Γ : Fin N → Fin N → ℝ → ℝ) (i : Fin N) : List (Fin N) → Fin N → ℝ → ℝ
  | [], k => Γ i k
  | j :: l, k => Γ i j ∘ walkGain Γ j l k

/-- Every simple directed cycle contracts all positive levels. The empty list tests a loop. -/
def CyclicSmallGain (Γ : Fin N → Fin N → ℝ → ℝ) : Prop :=
  ∀ i l, (i :: l).Nodup → ∀ r > 0, walkGain Γ i l i r < r

/-- A componentwise strict path for the maximum gain operator. -/
structure IsOmegaPath (Γ : Fin N → Fin N → ℝ → ℝ) (σ : Fin N → ℝ → ℝ) : Prop where
  classKInf : ∀ i, IsClassKInf (σ i)
  edge : ∀ r > 0, ∀ i j, Γ i j (σ j r) < σ i r

theorem isOmegaPath_iff_maxGain [NeZero N] :
    IsOmegaPath Γ σ ↔ (∀ i, IsClassKInf (σ i)) ∧
      ∀ r > 0, ∀ i, maxGain Γ (fun j => σ j r) i < σ i r := by
  simp only [maxGain, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]
  exact ⟨fun h => ⟨h.classKInf, h.edge⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem walk_regular (hg : ∀ i j, IsNetworkGain (Γ i j))
    (i : Fin N) (l : List (Fin N)) (k : Fin N) : IsNetworkGain (walkGain Γ i l k) := by
  induction l generalizing i with
  | nil => exact hg i k
  | cons j l ih => exact gain_comp (hg i j) (ih j)

private theorem walk_snoc (i : Fin N) (l : List (Fin N)) (j k : Fin N) (r : ℝ) :
    walkGain Γ i (l ++ [j]) k r = walkGain Γ i l j (Γ j k r) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, walkGain, Function.comp_apply, ih]

/-- The path inequality contracts even closed walks with repeated vertices. -/
theorem IsOmegaPath.walk_lt (h : IsOmegaPath Γ σ) (hg : ∀ i j, IsNetworkGain (Γ i j))
    (i : Fin N) (l : List (Fin N)) (k : Fin N) {r : ℝ} (hr : 0 < r) :
    walkGain Γ i l k (σ k r) < σ i r := by
  induction l generalizing i with
  | nil => exact h.edge r hr i k
  | cons j l ih =>
    exact ((hg i j).mono ((walk_regular hg j l k).nonneg ((h.classKInf k).nonneg hr.le))
      ((h.classKInf j).nonneg hr.le) (ih j).le).trans_lt (h.edge r hr i j)

theorem IsOmegaPath.cyclicSmallGain (h : IsOmegaPath Γ σ)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) : CyclicSmallGain Γ := by
  intro i l _ r hr
  have ht := h.walk_lt hg i l i ((gainInverse_classKInf (h.classKInf i)).pos hr)
  rwa [apply_gainInverse (h.classKInf i) hr.le] at ht

/- A nonempty set of positive levels cannot have a noncontracting successor
at every vertex. This formulation passes directly through elimination. -/
private def HasContractingRow (Γ : Fin N → Fin N → ℝ → ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∀ x : Fin N → ℝ, (∀ i ∈ T, 0 < x i) →
    ∃ i ∈ T, ∀ j ∈ T, Γ i j (x j) < x i

private theorem contractingRow_of_cyclic (hg : ∀ i j, IsNetworkGain (Γ i j))
    (hc : CyclicSmallGain Γ) : HasContractingRow Γ Finset.univ := by
  intro T _ hT x hx
  by_contra! hnext
  -- Every visited vertex has a simple path to the current vertex.
  let paths (S : Finset (Fin N)) (i : Fin N) := ∀ a ∈ S, ∃ l : List (Fin N),
    (a :: l).Nodup ∧ (∀ b ∈ a :: l, b ∈ S) ∧ x a ≤ walkGain Γ a l i (x i)
  have impossible (n : ℕ) (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ T)
      (hn : N < S.card + n) (hp : paths S i) : False := by
    induction n generalizing S i with
    | zero =>
      have hb := Finset.card_le_univ S
      rw [Fintype.card_fin] at hb
      omega
    | succ n ih =>
      by_cases hmem : i ∈ S
      · obtain ⟨l, hl, _, hle⟩ := hp i hmem
        exact (hc i l hl _ (hx i hi)).not_ge hle
      obtain ⟨j, hj, hij⟩ := hnext i hi
      refine ih (insert i S) j hj (by rw [Finset.card_insert_of_notMem hmem]; omega) ?_
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨[], by simp, by simp, hij⟩
      obtain ⟨l, hl, hsub, hle⟩ := hp a ha
      have hfresh : i ∉ a :: l := fun h => hmem (hsub _ h)
      refine ⟨l ++ [i], ?_, ?_, ?_⟩
      · rw [← List.cons_append]
        exact List.nodup_append.mpr ⟨hl, by simp, fun b hb c hc he => by
          obtain rfl := List.mem_singleton.mp hc
          exact hfresh (he ▸ hb)⟩
      · rw [← List.cons_append]
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact Finset.mem_insert_of_mem (hsub _ hb)
        · exact Finset.mem_insert.mpr (.inl (List.mem_singleton.mp hb))
      · rw [walk_snoc]
        exact hle.trans ((walk_regular hg a l i).mono (hx i hi).le
          ((hg i j).nonneg (hx j hj).le) hij)
  obtain ⟨i, hi⟩ := hT
  exact impossible (N + 1) ∅ i hi (by simp) (by simp [paths])

private def bypass (Γ : Fin N → Fin N → ℝ → ℝ) (k i j : Fin N) (r : ℝ) :=
  max (Γ i j r) (Γ i k (Γ k j r))

private theorem contractingRow_bypass {S : Finset (Fin N)} {k : Fin N} (hk : k ∉ S)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hc : HasContractingRow Γ (insert k S)) :
    HasContractingRow (bypass Γ k) S := by
  intro T hT hne x hx
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image T (fun j => Γ k j (x j)) hne
  let b := Γ k m (x m)
  have hb : 0 ≤ b := (hg k m).nonneg (hx m hm).le
  have hne' (i) (hi : i ∈ T) : i ≠ k := fun he => hk (he ▸ hT hi)
  rcases hb.eq_or_lt with hz | hp
  · obtain ⟨i, hi, hrow⟩ := hc T (hT.trans (Finset.subset_insert _ _)) hne x hx
    refine ⟨i, hi, fun j hj => max_lt (hrow j hj) ?_⟩
    have he := le_antisymm ((hmax j hj).trans hz.ge) ((hg k j).nonneg (hx j hj).le)
    rw [he, (hg i k).map_zero]
    exact hx i hi
  let y := Function.update x k b
  have hy (i) (hi : i ∈ T) : y i = x i := Function.update_of_ne (hne' i hi) _ _
  have hyk : y k = b := Function.update_self _ _ _
  have hpos : ∀ i ∈ insert k T, 0 < y i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rwa [hyk]
    · rw [hy i hi]
      exact hx i hi
  obtain ⟨i, hi, hrow⟩ := hc (insert k T) (Finset.insert_subset_insert k hT)
    (Finset.insert_nonempty _ _) y hpos
  rcases Finset.mem_insert.mp hi with rfl | hi
  · have h := hrow m (Finset.mem_insert_of_mem hm)
    rw [hy m hm, hyk] at h
    exact (lt_irrefl b h).elim
  refine ⟨i, hi, fun j hj => max_lt ?_ ?_⟩
  · simpa only [hy i hi, hy j hj] using hrow j (Finset.mem_insert_of_mem hj)
  · have h := hrow k (Finset.mem_insert_self _ _)
    rw [hyk, hy i hi] at h
    exact ((hg i k).mono ((hg k j).nonneg (hx j hj).le) hb (hmax j hj)).trans_lt h

private theorem contractingRow_loop {S : Finset (Fin N)} {k : Fin N}
    (hc : HasContractingRow Γ (insert k S)) {r : ℝ} (hr : 0 < r) : Γ k k r < r := by
  obtain ⟨i, hi, hrow⟩ := hc {k} (by simp) (by simp) (fun _ => r) (fun _ _ => hr)
  obtain rfl := Finset.mem_singleton.mp hi
  exact hrow _ (Finset.mem_singleton_self _)

private theorem gain_sup {S : Finset (Fin N)} (hne : S.Nonempty)
    {f : Fin N → ℝ → ℝ} (hf : ∀ i ∈ S, IsNetworkGain (f i)) :
    IsNetworkGain (S.sup' hne f) := by
  refine ⟨?_, ContinuousOn.finset_sup' hne fun i hi => (hf i hi).continuousOn, ?_⟩
  · rw [Finset.sup'_apply]
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hne (fun i => f i 0)
    exact he.trans (hf i hi).map_zero
  · intro r hr t ht hrt
    rw [Finset.sup'_apply, Finset.sup'_apply]
    exact Finset.sup'_le hne _ fun i hi => ((hf i hi).mono hr ht hrt).trans
      (Finset.le_sup' (fun j => f j t) hi)

/-- Solve `g(z) + z = y + f`. Whenever `g(y) < f`, the solution has
`y < z` and `g(z) < f`, even when the gain is only weakly increasing. -/
private theorem interpolate_gain {y g f : ℝ → ℝ} (hy : IsNetworkGain y)
    (hg : IsNetworkGain g) (hf : IsClassKInf f) (h : ∀ r > 0, g (y r) < f r) :
    ∃ z, IsClassKInf z ∧ ∀ r > 0, y r < z r ∧ g (z r) < f r := by
  let z := gainInverse (fun x => g x + x) ∘ (fun x => y x + f x)
  have ha := gain_add hg classKInf_id
  have hb := gain_add hy hf
  have hz := (gainInverse_classKInf ha).comp hb
  refine ⟨z, hz, fun r hr => ?_⟩
  have he : g (z r) + z r = y r + f r := apply_gainInverse ha (hb.nonneg hr.le)
  have hyz : y r < z r := by
    apply (ha.strictMonoOn.lt_iff_lt (hy.nonneg hr.le) (hz.nonneg hr.le)).mp
    change g (y r) + y r < g (z r) + z r
    linarith only [he, h r hr]
  exact ⟨hyz, by linarith only [he, hyz]⟩

private theorem interpolate_rows {y : ℝ → ℝ} (hy : IsNetworkGain y) (k : Fin N)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : ∀ i, IsClassKInf (σ i))
    (S : Finset (Fin N)) (h : ∀ i ∈ S, ∀ r > 0, Γ i k (y r) < σ i r) :
    ∃ z, IsClassKInf z ∧ ∀ r > 0, y r < z r ∧ ∀ i ∈ S, Γ i k (z r) < σ i r := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨_, gain_add hy classKInf_id, fun _ hr =>
      ⟨lt_add_of_pos_right _ hr, by simp⟩⟩
  | @insert i S _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨b, hb, hb'⟩ := interpolate_gain hy (hg i k) (hσ i) (h i (Finset.mem_insert_self _ _))
    have hm := classKInf_min ha hb
    refine ⟨_, hm, fun r hr => ⟨lt_min (ha' r hr).1 (hb' r hr).1, fun j hj => ?_⟩⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ((hg j k).mono (hm.nonneg hr.le) (hb.nonneg hr.le)
        (min_le_right _ _)).trans_lt (hb' r hr).2
    · exact ((hg j k).mono (hm.nonneg hr.le) (ha.nonneg hr.le)
        (min_le_left _ _)).trans_lt ((ha' r hr).2 j hj)

private theorem restore_vertex {S : Finset (Fin N)} (k : Fin N)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : ∀ i, IsClassKInf (σ i))
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ r > 0, bypass Γ k i j (σ j r) < σ i r) :
    ∃ z, IsClassKInf z ∧ ∀ i ∈ S, ∀ r > 0, Γ k i (σ i r) < z r ∧ Γ i k (z r) < σ i r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨_, classKInf_id, by simp⟩
  let f (j : Fin N) := Γ k j ∘ σ j
  let y := S.sup' hne f
  have hy : IsNetworkGain y := gain_sup hne fun i _ =>
    gain_comp (hg k i) (IsNetworkGain.of_classK (hσ i).toIsClassK)
  have hb : ∀ i ∈ S, ∀ r > 0, Γ i k (y r) < σ i r := by
    intro i hi r hr
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hne (fun j => f j r)
    rw [show y r = f j r from (Finset.sup'_apply hne f r).trans he]
    exact (le_max_right _ _).trans_lt (h i hi j hj r hr)
  obtain ⟨z, hz, hz'⟩ := interpolate_rows hy k hg hσ S hb
  refine ⟨_, hz, fun i hi r hr => ⟨?_, (hz' r hr).2 i hi⟩⟩
  exact (show f i r ≤ y r from Finset.le_sup' f hi r).trans_lt (hz' r hr).1

private theorem path_of_contractingRow (S : Finset (Fin N))
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hc : HasContractingRow Γ S) :
    ∃ σ : Fin N → ℝ → ℝ, (∀ i, IsClassKInf (σ i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ r > 0, Γ i j (σ j r) < σ i r := by
  induction S using Finset.induction_on generalizing Γ with
  | empty => exact ⟨fun _ r => r, fun _ => classKInf_id, by simp⟩
  | @insert k S hk ih =>
    obtain ⟨σ, hσ, h⟩ := ih (Γ := bypass Γ k)
      (fun i j => gain_max (hg i j) (gain_comp (hg i k) (hg k j)))
      (contractingRow_bypass hk hg hc)
    obtain ⟨z, hz, hz'⟩ := restore_vertex k hg hσ h
    let τ := Function.update σ k z
    have ht (i) (hi : i ∈ S) : τ i = σ i :=
      Function.update_of_ne (fun he : i = k => hk (he ▸ hi)) _ _
    have htk : τ k = z := Function.update_self _ _ _
    refine ⟨τ, fun i => ?_, fun i hi j hj r hr => ?_⟩
    · by_cases he : i = k
      · rwa [he, htk]
      · simpa only [τ, Function.update_of_ne he] using hσ i
    rcases Finset.mem_insert.mp hi with ei | hi' <;>
      rcases Finset.mem_insert.mp hj with ej | hj'
    · rw [ei, ej, htk]
      exact contractingRow_loop hc (hz.pos hr)
    · rw [ei, htk, ht j hj']
      exact (hz' j hj' r hr).1
    · rw [ej, ht i hi', htk]
      exact (hz' i hi' r hr).2
    · rw [ht i hi', ht j hj']
      exact (le_max_left _ _).trans_lt (h i hi' j hj' r hr)

/-- Finite maximum-form small gain, with a strict class K-infinity path.
No restriction on diagonal entries is needed beyond the one-edge cycle test. -/
theorem cyclicSmallGain_iff_exists_omegaPath (hg : ∀ i j, IsNetworkGain (Γ i j)) :
    CyclicSmallGain Γ ↔ ∃ σ, IsOmegaPath Γ σ := by
  constructor
  · intro hc
    obtain ⟨σ, hσ, h⟩ := path_of_contractingRow _ hg (contractingRow_of_cyclic hg hc)
    exact ⟨σ, hσ, fun r hr i j => h i (Finset.mem_univ i) j (Finset.mem_univ j) r hr⟩
  · rintro ⟨σ, h⟩
    exact h.cyclicSmallGain hg

section Linear

open scoped Matrix.Norms.Operator

variable {G : Matrix (Fin N) (Fin N) ℝ}

/-- The scalar gains of a real matrix, interpreted in maximum form. -/
def linearGains (G : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (s : ℝ) := G i j * s

/-- Product along a walk, including the final edge into the specified endpoint. -/
def walkProduct (G : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : List (Fin N) → Fin N → ℝ
  | [], k => G i k
  | j :: l, k => G i j * walkProduct G j l k

def CycleProductsLtOne (G : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i l, (i :: l).Nodup → walkProduct G i l i < 1

theorem linearGains_regular (hG : ∀ i j, 0 ≤ G i j) (i j : Fin N) :
    IsNetworkGain (linearGains G i j) :=
  ⟨mul_zero _, (continuous_const.mul continuous_id).continuousOn,
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (hG i j)⟩

theorem walkGain_linear (G : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (l : List (Fin N))
    (k : Fin N) (s : ℝ) : walkGain (linearGains G) i l k s = walkProduct G i l k * s := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    simp only [walkGain, Function.comp_apply, ih, linearGains, walkProduct, mul_assoc]

theorem linear_cyclicSmallGain_iff_cycleProducts :
    CyclicSmallGain (linearGains G) ↔ CycleProductsLtOne G := by
  constructor
  · intro h i l hl
    simpa only [walkGain_linear, mul_one] using h i l hl 1 one_pos
  · intro h i l hl s hs
    rw [walkGain_linear]
    exact mul_lt_of_lt_one_left hs (h i l hl)

/-- The ordinary sum of each row against the positive vector dominates every edge. -/
theorem cycleProducts_of_mulVec_lt (hG : ∀ i j, 0 ≤ G i j) {v : Fin N → ℝ}
    (hv : ∀ i, 0 < v i) (hlt : ∀ i, (G *ᵥ v) i < v i) : CycleProductsLtOne G := by
  apply linear_cyclicSmallGain_iff_cycleProducts.mp
  apply (cyclicSmallGain_iff_exists_omegaPath (linearGains_regular hG)).mpr
  refine ⟨fun i r => v i * r, fun i => isClassKInf_linear (hv i), fun r hr i j => ?_⟩
  have hle : G i j * v j ≤ (G *ᵥ v) i :=
    Finset.single_le_sum (f := fun k => G i k * v k)
      (fun k _ => mul_nonneg (hG i k) (hv k).le) (Finset.mem_univ j)
  rw [linearGains, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (hle.trans_lt (hlt i)) hr

/-- The spectral radius uses the full complex spectrum of the real gain matrix. -/
def gainSpectralRadius (G : Matrix (Fin N) (Fin N) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (G.map Complex.ofRealHom)

theorem gainSpectralRadius_lt_one_iff [NeZero N] :
    gainSpectralRadius G < 1 ↔ ∀ z ∈ spectrum ℂ (G.map Complex.ofRealHom), ‖z‖ < 1 := by
  constructor
  · intro h z hz
    rw [gainSpectralRadius, spectralRadius_eq_of_unital] at h
    have h' : (‖z‖₊ : ℝ≥0∞) < ↑(1 : ℝ≥0) :=
      (le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ (G.map Complex.ofRealHom)) =>
        (‖w‖₊ : ℝ≥0∞)) z hz).trans_lt h
    exact ENNReal.coe_lt_coe.mp h'
  · intro h
    exact spectrum.spectralRadius_lt_of_forall_lt _ (r := 1) fun z hz => h z hz

-- Gelfand's formula supplies a power with operator norm strictly below one.
private theorem exists_power_mulVec_one_lt (h : gainSpectralRadius G < 1) :
    ∃ n : ℕ, ∀ i, (G ^ n *ᵥ (1 : Fin N → ℝ)) i < 1 := by
  let A := G.map Complex.ofRealHom
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const h).exists
  have hnorm : ‖A ^ n‖ < 1 := by
    by_contra! hge
    exact (ENNReal.ofReal_lt_one.mp hn).not_ge (Real.one_le_rpow hge (by positivity))
  let u := Complex.ofRealHom ∘ (1 : Fin N → ℝ)
  have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp [u]
  refine ⟨n, fun i => ?_⟩
  have hlt := (norm_le_pi_norm _ i).trans
    ((linfty_opNorm_mulVec (A ^ n) u).trans (mul_le_of_le_one_right (norm_nonneg _) hu))
  have he := Complex.ofRealHom.map_mulVec (G ^ n) (1 : Fin N → ℝ) i
  rw [Matrix.map_pow] at he
  change ‖(A ^ n *ᵥ u) i‖ ≤ ‖A ^ n‖ at hlt
  rw [← show Complex.ofRealHom ((G ^ n *ᵥ 1) i) = (A ^ n *ᵥ u) i from he,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hlt
  exact (le_abs_self _).trans_lt (hlt.trans_lt hnorm)

private theorem gain_mulVec_nonneg (hG : ∀ i j, 0 ≤ G i j) {v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (i : Fin N) : 0 ≤ (G *ᵥ v) i :=
  Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_nonneg (hG i j) (hv j))

-- Finite geometric sums suffice. The equation is the telescoping identity.
private theorem finite_gain_sum (hG : ∀ i j, 0 ≤ G i j) (n : ℕ) :
    ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧ G *ᵥ v + 1 = v + G ^ n *ᵥ 1 := by
  induction n with
  | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨G *ᵥ v + 1, fun i => add_nonneg (gain_mulVec_nonneg hG hv i) zero_le_one, ?_⟩
    rw [he, mulVec_add, mulVec_mulVec, pow_succ', ← he]
    abel

theorem exists_mulVec_lt_of_gainSpectralRadius_lt_one (hG : ∀ i j, 0 ≤ G i j)
    (h : gainSpectralRadius G < 1) :
    ∃ v : Fin N → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (G *ᵥ v) i < v i := by
  obtain ⟨n, hn⟩ := exists_power_mulVec_one_lt h
  obtain ⟨v, hv, he⟩ := finite_gain_sum hG n
  have hlt (i : Fin N) : (G *ᵥ v) i < v i := by
    have hi := congrFun he i
    simp only [Pi.add_apply, Pi.one_apply] at hi
    linarith only [hi, hn i]
  exact ⟨v, fun i => (gain_mulVec_nonneg hG hv i).trans_lt (hlt i), hlt⟩

/-- The usual spectral-radius condition implies the cyclic small-gain condition. -/
theorem cyclicSmallGain_of_gainSpectralRadius_lt_one (hG : ∀ i j, 0 ≤ G i j)
    (h : gainSpectralRadius G < 1) : CyclicSmallGain (linearGains G) := by
  obtain ⟨_, hv, hlt⟩ := exists_mulVec_lt_of_gainSpectralRadius_lt_one hG h
  exact linear_cyclicSmallGain_iff_cycleProducts.mpr (cycleProducts_of_mulVec_lt hG hv hlt)

private theorem complex_eigenvector {z : ℂ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hz : z ∈ spectrum ℂ A) : ∃ w, w ≠ 0 ∧ A *ᵥ w = z • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at he
  exact ⟨_, hw, he.symm⟩

/-- A positive strict subinvariant vector bounds every complex eigenvalue.
The maximum is taken in the weighted sup norm. -/
theorem gainSpectralRadius_lt_one_of_mulVec_lt [NeZero N] (hG : ∀ i j, 0 ≤ G i j)
    {v : Fin N → ℝ} (hv : ∀ i, 0 < v i) (hlt : ∀ i, (G *ᵥ v) i < v i) :
    gainSpectralRadius G < 1 := by
  apply gainSpectralRadius_lt_one_iff.mpr
  intro z hz
  obtain ⟨w, hw, he⟩ := complex_eigenvector hz
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖w i‖ / v i) Finset.univ_nonempty
  let m := ‖w i‖ / v i
  have hb (j : Fin N) : ‖w j‖ ≤ m * v j := (div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ j))
  have hm : 0 < m := by
    by_contra! hn
    exact hw (funext fun j => norm_le_zero_iff.mp
      ((hb j).trans (mul_nonpos_of_nonpos_of_nonneg hn (hv j).le)))
  have hmi : m * v i = ‖w i‖ := div_mul_cancel₀ _ (hv i).ne'
  have hwi : 0 < ‖w i‖ := hmi ▸ mul_pos hm (hv i)
  have hbound : ‖z‖ * ‖w i‖ < ‖w i‖ := by
    calc
      _ = ‖((G.map Complex.ofRealHom) *ᵥ w) i‖ := by rw [he, Pi.smul_apply, norm_smul]
      _ ≤ ∑ j, ‖Complex.ofRealHom (G i j) * w j‖ :=
        norm_sum_le Finset.univ (fun j => Complex.ofRealHom (G i j) * w j)
      _ ≤ ∑ j, m * (G i j * v j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hG i j), mul_left_comm m]
        exact mul_le_mul_of_nonneg_left (hb j) (hG i j)
      _ = m * (G *ᵥ v) i := (Finset.mul_sum _ _ _).symm
      _ < m * v i := mul_lt_mul_of_pos_left (hlt i) hm
      _ = _ := hmi
  exact (mul_lt_mul_iff_left₀ hwi).mp (by simpa only [one_mul] using hbound)

/-- All four entries, including the two loop gains, are nine tenths. -/
def nineTenthsMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 9 / 10

theorem nineTenths_spectrum :
    spectrum ℂ (nineTenthsMatrix.map Complex.ofRealHom) = {0, 9 / 5} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two,
    Polynomial.IsRoot.def, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hpoly : z ^ 2 - (9 / 10 + 9 / 10) * z = z * (z - 9 / 5) := by ring
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.det_fin_two, nineTenthsMatrix, Matrix.map_apply, Matrix.of_apply,
    map_div₀, map_ofNat, sub_self, add_zero, hpoly, mul_eq_zero, sub_eq_zero]

theorem nineTenths_eigenvector :
    nineTenthsMatrix *ᵥ ![1, 1] = (9 / 5 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;> norm_num [nineTenthsMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- All simple products are below one, whereas the spectral radius is exactly 1.8. -/
theorem cyclicSmallGain_not_spectral_converse :
    (∀ i j, 0 ≤ nineTenthsMatrix i j) ∧ CycleProductsLtOne nineTenthsMatrix ∧
    CyclicSmallGain (linearGains nineTenthsMatrix) ∧
    gainSpectralRadius nineTenthsMatrix = ENNReal.ofReal (9 / 5) ∧
    1 < gainSpectralRadius nineTenthsMatrix := by
  have hG (i j) : 0 ≤ nineTenthsMatrix i j := by norm_num [nineTenthsMatrix]
  have hc : CyclicSmallGain (linearGains nineTenthsMatrix) := by
    apply (cyclicSmallGain_iff_exists_omegaPath (linearGains_regular hG)).mpr
    refine ⟨fun _ r => r, fun _ => classKInf_id, fun _ hr _ _ =>
      mul_lt_of_lt_one_left hr ?_⟩
    norm_num [nineTenthsMatrix]
  have hr : gainSpectralRadius nineTenthsMatrix = ENNReal.ofReal (9 / 5) := by
    rw [gainSpectralRadius, spectralRadius_eq_of_unital, nineTenths_spectrum]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, iSup_or, iSup_sup_eq,
      iSup_iSup_eq_left, nnNorm_zero, ENNReal.coe_zero, zero_sup]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  refine ⟨hG, linear_cyclicSmallGain_iff_cycleProducts.mp hc, hc, hr, ?_⟩
  rw [hr, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

end Linear

section Lyapunov

variable [NeZero N] {γ α : Fin N → ℝ → ℝ}

/-- The maximum of the component energies in common path coordinates. -/
def networkLevel (σ : Fin N → ℝ → ℝ) (w : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => gainInverse (σ i) (w i)

/-- The input threshold in the same coordinates as the composite energy. -/
def networkInputGain (σ γ : Fin N → ℝ → ℝ) (r : ℝ) : ℝ :=
  networkLevel σ fun i => γ i r

private theorem level_leader (σ : Fin N → ℝ → ℝ) (w : Fin N → ℝ) :
    ∃ i, networkLevel σ w = gainInverse (σ i) (w i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => gainInverse (σ i) (w i))
  exact ⟨i, hi⟩

private theorem le_level (σ : Fin N → ℝ → ℝ) (w : Fin N → ℝ) (i : Fin N) :
    gainInverse (σ i) (w i) ≤ networkLevel σ w :=
  Finset.le_sup' (fun j => gainInverse (σ j) (w j)) (Finset.mem_univ i)

private theorem level_nonneg (hσ : IsOmegaPath Γ σ) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ networkLevel σ w :=
  ((gainInverse_classKInf (hσ.classKInf 0)).nonneg (hw 0)).trans (le_level σ w 0)

private theorem le_path_level (hσ : IsOmegaPath Γ σ) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin N) : w i ≤ σ i (networkLevel σ w) :=
  (apply_gainInverse (hσ.classKInf i) (hw i)).ge.trans
    ((hσ.classKInf i).strictMonoOn.monotoneOn
      ((gainInverse_classKInf (hσ.classKInf i)).nonneg (hw i))
      (level_nonneg hσ hw) (le_level σ w i))

private theorem level_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {w : X → Fin N → ℝ} (hσ : IsOmegaPath Γ σ)
    (hc : ∀ i, ContinuousOn (fun t => w t i) s) (hw : ∀ t ∈ s, ∀ i, 0 ≤ w t i) :
    ContinuousOn (fun t => networkLevel σ (w t)) s :=
  ContinuousOn.finset_sup'_apply (f := fun i t => gainInverse (σ i) (w t i))
    Finset.univ_nonempty fun i _ =>
      (gainInverse_classKInf (hσ.classKInf i)).continuousOn.comp' (hc i) fun t ht => hw t ht i

theorem networkInputGain_regular (hσ : IsOmegaPath Γ σ) (hγ : ∀ i, IsNetworkGain (γ i)) :
    IsNetworkGain (networkInputGain σ γ) := by
  have he : networkInputGain σ γ =
      Finset.univ.sup' Finset.univ_nonempty (fun i => gainInverse (σ i) ∘ γ i) := by
    ext r
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact gain_sup _ fun i _ => gain_comp
    (IsNetworkGain.of_classK (gainInverse_classKInf (hσ.classKInf i)).toIsClassK) (hγ i)

theorem networkInputGain_classK (hσ : IsOmegaPath Γ σ) (hγ : ∀ i, IsClassK (γ i)) :
    IsClassK (networkInputGain σ γ) := by
  have hg := networkInputGain_regular hσ (fun i => IsNetworkGain.of_classK (hγ i))
  refine ⟨hg.map_zero, hg.continuousOn, ?_⟩
  intro a ha b hb hab
  obtain ⟨i, hi⟩ := level_leader σ (fun j => γ j a)
  have h := (gainInverse_classKInf (hσ.classKInf i)).toIsClassK.comp (hγ i)
  exact hi.trans_lt ((h.strictMonoOn ha hb hab).trans_le (le_level σ (fun j => γ j b) i))

theorem networkInputGain_classKInf (hσ : IsOmegaPath Γ σ) (hγ : ∀ i, IsClassKInf (γ i)) :
    IsClassKInf (networkInputGain σ γ) :=
  ⟨networkInputGain_classK hσ fun i => (hγ i).toIsClassK,
    tendsto_atTop_mono (fun r => le_level σ (fun j => γ j r) 0)
      ((gainInverse_classKInf (hσ.classKInf 0)).comp (hγ 0)).tendsto_atTop⟩

private theorem classKInf_inf {f : Fin N → ℝ → ℝ} (hf : ∀ i, IsClassKInf (f i)) :
    IsClassKInf (Finset.univ.inf' Finset.univ_nonempty f) := by
  refine ⟨⟨?_, ContinuousOn.finset_inf' Finset.univ_nonempty fun i _ =>
    (hf i).continuousOn, ?_⟩, tendsto_atTop.mpr fun b => ?_⟩
  · rw [Finset.inf'_apply]
    obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f i 0)
    exact he.trans (hf i).zero_eq
  · intro a ha b hb hab
    rw [Finset.inf'_apply, Finset.inf'_apply]
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f i b)
    rw [he]
    exact (Finset.inf'_le (fun j => f j a) hi).trans_lt ((hf i).strictMonoOn ha hb hab)
  · have h : ∀ᶠ r in atTop, ∀ i, b ≤ f i r :=
      eventually_all.mpr fun i => (hf i).tendsto_atTop.eventually_ge_atTop b
    filter_upwards [h] with r hr
    rw [Finset.inf'_apply]
    exact Finset.le_inf' _ _ fun i _ => hr i

section Bounds

variable {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  {V : ∀ i, E i → ℝ} {α₁ α₂ : Fin N → ℝ → ℝ}

/-- The composite Lyapunov function on a product of possibly different state spaces. -/
def networkLyapunov (σ : Fin N → ℝ → ℝ) (V : ∀ i, E i → ℝ) (x : ∀ i, E i) : ℝ :=
  networkLevel σ fun i => V i (x i)

theorem networkLyapunov_continuous (hσ : IsOmegaPath Γ σ)
    (hc : ∀ i, Continuous (V i)) (hn : ∀ i z, 0 ≤ V i z) :
    Continuous (networkLyapunov σ V) := by
  apply continuousOn_univ.mp
  exact level_continuousOn (w := fun (z : ∀ i, E i) i => V i (z i)) hσ
    (fun i => ((hc i).comp (continuous_apply i)).continuousOn) (fun _ _ i => hn i _)

/-- Global comparison functions use the minimum and maximum of the transformed bounds. -/
theorem networkLyapunov_bounds (hσ : IsOmegaPath Γ σ) (h₁ : ∀ i, IsClassKInf (α₁ i))
    (h₂ : ∀ i, IsClassKInf (α₂ i))
    (hb : ∀ i z, α₁ i ‖z‖ ≤ V i z ∧ V i z ≤ α₂ i ‖z‖) :
    ∃ a b, IsClassKInf a ∧ IsClassKInf b ∧
      ∀ x, a ‖x‖ ≤ networkLyapunov σ V x ∧ networkLyapunov σ V x ≤ b ‖x‖ := by
  let f (i : Fin N) := gainInverse (σ i) ∘ α₁ i
  have hf (i) : IsClassKInf (f i) := (gainInverse_classKInf (hσ.classKInf i)).comp (h₁ i)
  refine ⟨_, _, classKInf_inf hf, networkInputGain_classKInf hσ h₂, fun x => ?_⟩
  have hn (i) := ((h₁ i).nonneg (norm_nonneg (x i))).trans (hb i (x i)).1
  constructor
  · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖)
      Finset.univ_nonempty
    have he : ‖x‖ ≤ ‖x i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun j => hm j (Finset.mem_univ j)
    rw [Finset.inf'_apply]
    refine (Finset.inf'_le (fun j => f j ‖x‖) hi).trans
      (((hf i).strictMonoOn.monotoneOn (norm_nonneg _) (norm_nonneg _) he).trans ?_)
    exact ((gainInverse_classKInf (hσ.classKInf i)).strictMonoOn.monotoneOn
      ((h₁ i).nonneg (norm_nonneg _)) (hn i) (hb i _).1).trans
        (le_level σ (fun j => V j (x j)) i)
  · refine Finset.sup'_le Finset.univ_nonempty _ ?_
    intro i _
    have hle := (hb i (x i)).2.trans ((h₂ i).strictMonoOn.monotoneOn
      (norm_nonneg _) (norm_nonneg _) (norm_le_pi_norm x i))
    exact ((gainInverse_classKInf (hσ.classKInf i)).strictMonoOn.monotoneOn
      (hn i) ((h₂ i).nonneg (norm_nonneg _)) hle).trans
        (le_level σ (fun j => α₂ j ‖x‖) i)

end Bounds

-- A negative derivative excludes a maximum, even at the right endpoint.
private theorem no_max_of_negative_deriv {f : ℝ → ℝ} {a b t d : ℝ} (ha : 0 ≤ a)
    (ht : a < t) (hb : t ≤ b) (hd : HasDerivWithinAt f d (Ici 0) t) (hneg : d < 0)
    (hm : ∀ s ∈ Icc a b, f s ≤ f t) : False := by
  have h := hasDerivAt_iff_tendsto_slope.mp (hd.hasDerivAt (Ici_mem_nhds (ha.trans_lt ht)))
  have hs := (h.mono_left (nhdsLT_le_nhdsNE t)).eventually_lt_const hneg
  obtain ⟨s, hsl, hst⟩ := (hs.and (show ∀ᶠ s in 𝓝[<] t, s ∈ Ioo a t from Ioo_mem_nhdsLT ht)).exists
  rw [slope_comm] at hsl
  exact ((slope_neg_iff_of_le hst.2.le).mp hsl).not_ge (hm s ⟨hst.1.le, hst.2.le.trans hb⟩)

-- Above a positive threshold the original component loses energy at a uniform
-- rate. A tilted maximum proves eventual entry without differentiating the path.
private theorem eventually_below_threshold {f α : ℝ → ℝ} {b : ℝ}
    (hc : ContinuousOn f (Ici 0)) (hα : IsClassK α) (hb : 0 < b)
    (hd : ∀ᶠ t in atTop, b ≤ f t →
      ∃ d, HasDerivWithinAt f d (Ici 0) t ∧ d ≤ -α (f t)) :
    ∀ᶠ t in atTop, f t < b := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and hd)
  have ha₀ := (ha a le_rfl).1
  let c := α b / 2
  have hcp : 0 < c := half_pos (hα.pos hb)
  let g (s : ℝ) := f s + c * s
  have hgc : ContinuousOn g (Ici 0) := hc.add (continuousOn_const.mul continuousOn_id)
  have hlim : Tendsto (fun t => c * t) atTop atTop := tendsto_id.const_mul_atTop hcp
  filter_upwards [eventually_ge_atTop a, hlim.eventually_gt_atTop (g a)] with t ht hbig
  by_contra! hge
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (hgc.mono (fun _ hx => ha₀.trans hx.1))
  have hmax := isMaxOn_iff.mp hm
  have hts := hmax t (right_mem_Icc.mpr ht)
  have has : a < s := hs.1.lt_of_ne fun he => by
    rw [← he] at hts
    exact hbig.not_ge ((le_add_of_nonneg_left (hb.le.trans hge)).trans hts)
  have hfs : b ≤ f s := by
    unfold g at hts
    linarith only [hts, hge, mul_le_mul_of_nonneg_left hs.2 hcp.le]
  obtain ⟨d, hder, hle⟩ := (ha s hs.1).2 hfs
  have hder' : HasDerivWithinAt g (d + c) (Ici 0) s := by
    simpa only [mul_one] using! hder.add ((hasDerivWithinAt_id s (Ici 0)).const_mul c)
  have hneg : d + c < 0 := by
    unfold c
    linarith only [hle, hα.pos hb, hα.strictMonoOn.monotoneOn hb.le (hb.le.trans hfs) hfs]
  exact no_max_of_negative_deriv ha₀ has hs.2 hder' hneg hmax

variable {U : Type*} [NormedAddCommGroup U] {u : ℝ → U} {v : ℝ → Fin N → ℝ} {B : ℝ}

/-- Component ISS inequalities along a trajectory. Derivatives are required only
when the internal and external thresholds have been reached. -/
structure NetworkDissipation (Γ : Fin N → Fin N → ℝ → ℝ) (γ α : Fin N → ℝ → ℝ)
    (v : ℝ → Fin N → ℝ) (u : ℝ → U) : Prop where
  nonneg : ∀ t ≥ 0, ∀ i, 0 ≤ v t i
  continuousOn : ∀ i, ContinuousOn (fun t => v t i) (Ici 0)
  decay : ∀ t ≥ 0, ∀ i, max (maxGain Γ (v t) i) (γ i ‖u t‖) ≤ v t i →
    ∃ d, HasDerivWithinAt (fun s => v s i) d (Ici 0) t ∧ d ≤ -α i (v t i)

private theorem internal_threshold_le (hg : ∀ i j, IsNetworkGain (Γ i j))
    (hσ : IsOmegaPath Γ σ) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    maxGain Γ w i ≤ σ i (networkLevel σ w) := by
  have hn := level_nonneg hσ hw
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
  refine ((hg i j).mono (hw j) ((hσ.classKInf j).nonneg hn)
    (le_path_level hσ hw j)).trans ?_
  rcases hn.eq_or_lt with he | hp
  · rw [← he, (hσ.classKInf j).zero_eq, (hg i j).map_zero, (hσ.classKInf i).zero_eq]
  · exact (hσ.edge _ hp i j).le

/-- Every active component satisfies its original dissipation inequality, including at ties. -/
theorem NetworkDissipation.active (hv : NetworkDissipation Γ γ α v u)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : IsOmegaPath Γ σ)
    (hγ : ∀ i, IsNetworkGain (γ i)) {t : ℝ} (ht : 0 ≤ t)
    (hin : networkInputGain σ γ ‖u t‖ ≤ networkLevel σ (v t)) (i : Fin N)
    (hi : gainInverse (σ i) (v t i) = networkLevel σ (v t)) :
    ∃ d, HasDerivWithinAt (fun s => v s i) d (Ici 0) t ∧ d ≤ -α i (v t i) := by
  apply hv.decay t ht i
  have he : σ i (networkLevel σ (v t)) = v t i := by
    rw [← hi, apply_gainInverse (hσ.classKInf i) (hv.nonneg t ht i)]
  refine (max_le (internal_threshold_le hg hσ (hv.nonneg t ht) i) ?_).trans he.le
  have hn (j) := (hγ j).nonneg (norm_nonneg (u t))
  exact (le_path_level hσ hn i).trans ((hσ.classKInf i).strictMonoOn.monotoneOn
    (level_nonneg hσ hn) (level_nonneg hσ (hv.nonneg t ht)) hin)

/-- For a bounded input, the energy truncated from below at the input threshold
is nonincreasing. This also gives forward invariance of every higher sublevel set. -/
theorem NetworkDissipation.antitone (hv : NetworkDissipation Γ γ α v u)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : IsOmegaPath Γ σ)
    (hγ : ∀ i, IsNetworkGain (γ i)) (hα : ∀ i, IsClassK (α i))
    (hu : ∀ t ≥ 0, ‖u t‖ ≤ B) :
    AntitoneOn (fun t => max (networkLevel σ (v t)) (networkInputGain σ γ B)) (Ici 0) := by
  intro a ha b _ hab
  let W (t : ℝ) := networkLevel σ (v t)
  let L := networkInputGain σ γ B
  have hB := (norm_nonneg (u a)).trans (hu a ha)
  have hL := (networkInputGain_regular hσ hγ).nonneg hB
  refine max_le ?_ (le_max_right _ _)
  by_contra! hbig
  have hc : ContinuousOn W (Ici 0) := level_continuousOn hσ hv.continuousOn hv.nonneg
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hc.mono (fun _ hx => le_trans ha hx.1))
  have hmax := isMaxOn_iff.mp hm
  have htop : max (W a) L < W t := hbig.trans_le (hmax b (right_mem_Icc.mpr hab))
  have hat : a < t := ht.1.lt_of_ne fun he =>
    ((le_max_left _ _).trans_lt htop).ne (congrArg W he)
  have ht₀ := le_trans ha ht.1
  have hlt : L < W t := (le_max_right _ _).trans_lt htop
  obtain ⟨i, hi⟩ := level_leader σ (v t)
  have hvi : σ i (W t) = v t i := by
    unfold W
    rw [hi, apply_gainInverse (hσ.classKInf i) (hv.nonneg t ht₀ i)]
  have hp : 0 < v t i := hvi ▸ (hσ.classKInf i).pos (hL.trans_lt hlt)
  have hin := ((networkInputGain_regular hσ hγ).mono (norm_nonneg _) hB (hu t ht₀)).trans hlt.le
  obtain ⟨d, hd, hle⟩ := hv.active hg hσ hγ ht₀ hin i hi.symm
  apply no_max_of_negative_deriv ha hat ht.2 hd (hle.trans_lt (neg_lt_zero.mpr ((hα i).pos hp)))
  intro s hs
  have hs₀ := le_trans ha hs.1
  exact (le_path_level hσ (hv.nonneg s hs₀) i).trans
    (((hσ.classKInf i).strictMonoOn.monotoneOn (level_nonneg hσ (hv.nonneg s hs₀))
      (level_nonneg hσ (hv.nonneg t ht₀)) (hmax s hs)).trans hvi.le)

-- If the limiting level were strictly above the input threshold, strict
-- path separation would force every component eventually below that level.
private theorem eventually_lt_path (hv : NetworkDissipation Γ γ α v u)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : IsOmegaPath Γ σ)
    (hγ : ∀ i, IsNetworkGain (γ i)) (hα : ∀ i, IsClassK (α i))
    (hu : ∀ t ≥ 0, ‖u t‖ ≤ B) {L : ℝ} (hL : networkInputGain σ γ B < L)
    {m : ℝ → ℝ} (hm : Tendsto m atTop (𝓝 L))
    (hbound : ∀ t ≥ 0, networkLevel σ (v t) ≤ m t) (i : Fin N) :
    ∀ᶠ t in atTop, v t i < σ i L := by
  have hB := (norm_nonneg (u 0)).trans (hu 0 le_rfl)
  have hnn (j) := (hγ j).nonneg hB
  have hL₀ := (level_nonneg hσ hnn).trans_lt hL
  have hinput : γ i B < σ i L :=
    (le_path_level hσ hnn i).trans_lt
      ((hσ.classKInf i).strictMonoOn (level_nonneg hσ hnn) hL₀.le hL)
  have hint : maxGain Γ (fun j => σ j L) i < σ i L :=
    (isOmegaPath_iff_maxGain.mp hσ).2 L hL₀ i
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hint hinput)
  have hgb := (le_max_right _ _).trans_lt hb
  have hb₀ := (hnn i).trans_lt hgb
  have hm₀ (t : ℝ) (ht : 0 ≤ t) := (level_nonneg hσ (hv.nonneg t ht)).trans (hbound t ht)
  have hmt : Tendsto m atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm, (eventually_ge_atTop 0).mono hm₀⟩
  have hedges : ∀ᶠ t in atTop, ∀ j, Γ i j (σ j (m t)) < b := by
    apply eventually_all.mpr
    intro j
    have hreg := gain_comp (hg i j) (IsNetworkGain.of_classK (hσ.classKInf j).toIsClassK)
    have hlt : Γ i j (σ j L) < b := (Finset.le_sup' (fun j => Γ i j (σ j L))
      (Finset.mem_univ j)).trans_lt ((le_max_left _ _).trans_lt hb)
    exact ((hreg.continuousOn L hL₀.le).tendsto.comp hmt).eventually_lt_const hlt
  suffices ∀ᶠ t in atTop, v t i < b from this.mono fun _ ht => ht.trans hb'
  apply eventually_below_threshold (hv.continuousOn i) (hα i) hb₀
  filter_upwards [eventually_ge_atTop 0, hedges] with t ht he
  intro hbi
  apply hv.decay t ht i
  refine (max_le ?_ (((hγ i).mono (norm_nonneg _) hB (hu t ht)).trans hgb.le)).trans hbi
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
  have hvj := (le_path_level hσ (hv.nonneg t ht) j).trans
    ((hσ.classKInf j).strictMonoOn.monotoneOn (level_nonneg hσ (hv.nonneg t ht))
      (hm₀ t ht) (hbound t ht))
  exact ((hg i j).mono (hv.nonneg t ht j) ((hσ.classKInf j).nonneg (hm₀ t ht)) hvj).trans
    (he j).le

/-- With a uniform input bound the truncated energy converges to its threshold. -/
theorem NetworkDissipation.tendsto_max (hv : NetworkDissipation Γ γ α v u)
    (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : IsOmegaPath Γ σ)
    (hγ : ∀ i, IsNetworkGain (γ i)) (hα : ∀ i, IsClassK (α i))
    (hu : ∀ t ≥ 0, ‖u t‖ ≤ B) :
    Tendsto (fun t => max (networkLevel σ (v t)) (networkInputGain σ γ B))
      atTop (𝓝 (networkInputGain σ γ B)) := by
  let c := networkInputGain σ γ B
  let m (t : ℝ) := max (networkLevel σ (v (max t 0))) c
  have hanti : Antitone m := fun a b hab => hv.antitone hg hσ hγ hα hu
    (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hlow (t : ℝ) : c ≤ m t := le_max_right _ _
  have hbd : BddBelow (range m) := ⟨c, by rintro _ ⟨t, rfl⟩; exact hlow t⟩
  let L := ⨅ t, m t
  have hm : Tendsto m atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbd
  have hbound (t : ℝ) (ht : 0 ≤ t) : networkLevel σ (v t) ≤ m t := by
    simpa only [m, max_eq_left ht] using le_max_left (networkLevel σ (v t)) c
  have he : L = c := by
    apply le_antisymm _ (le_ciInf hlow)
    by_contra! hlt
    have hev := eventually_all.mpr (eventually_lt_path hv hg hσ hγ hα hu hlt hm hbound)
    obtain ⟨t, ht, hvlt⟩ := ((eventually_ge_atTop 0).and hev).exists
    obtain ⟨i, hi⟩ := level_leader σ (v t)
    have hL₀ := (networkInputGain_regular hσ hγ).nonneg
      ((norm_nonneg (u 0)).trans (hu 0 le_rfl))
    have hpos : 0 < L := hL₀.trans_lt hlt
    have hlt' : networkLevel σ (v t) < L := by
      rw [hi]
      have h := (gainInverse_classKInf (hσ.classKInf i)).strictMonoOn (hv.nonneg t ht i)
        ((hσ.classKInf i).nonneg hpos.le) (hvlt i)
      rwa [gainInverse_apply (hσ.classKInf i) hpos.le] at h
    have hmt : m t < L := by
      unfold m
      rw [max_eq_left ht]
      exact max_lt hlt' hlt
    exact hmt.not_ge (ciInf_le hbd t)
  rw [he] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [m, max_eq_left ht, c]

variable {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {V : ∀ i, E i → ℝ} {α₁ α₂ : Fin N → ℝ → ℝ}
  {F : (∀ i, E i) → U → (∀ i, E i)} {x₀ : ∀ i, E i} {x : ℝ → ∀ i, E i}

/-- Network ISS-Lyapunov construction along any controlled solution. The maximum
is continuous with global class K-infinity bounds. Every active subsystem
dissipates above the input gain. For bounded inputs the truncated maximum is
nonincreasing and every strict enlargement of the input bound holds eventually. -/
theorem network_iss_lyapunov (hg : ∀ i j, IsNetworkGain (Γ i j)) (hσ : IsOmegaPath Γ σ)
    (hγ : ∀ i, IsNetworkGain (γ i)) (hα : ∀ i, IsClassK (α i))
    (h₁ : ∀ i, IsClassKInf (α₁ i)) (h₂ : ∀ i, IsClassKInf (α₂ i))
    (hb : ∀ i z, α₁ i ‖z‖ ≤ V i z ∧ V i z ≤ α₂ i ‖z‖) (hc : ∀ i, Continuous (V i))
    (hx : IsControlledSolutionIci F u x₀ x)
    (hd : ∀ t ≥ 0, ∀ i,
      max (maxGain Γ (fun j => V j (x t j)) i) (γ i ‖u t‖) ≤ V i (x t i) →
      ∃ d, HasDerivWithinAt (fun s => V i (x s i)) d (Ici 0) t ∧ d ≤ -α i (V i (x t i))) :
    Continuous (networkLyapunov σ V) ∧
    (∃ a b, IsClassKInf a ∧ IsClassKInf b ∧
      ∀ z, a ‖z‖ ≤ networkLyapunov σ V z ∧ networkLyapunov σ V z ≤ b ‖z‖) ∧
    (∀ t ≥ 0, networkInputGain σ γ ‖u t‖ ≤ networkLyapunov σ V (x t) →
      ∀ i, gainInverse (σ i) (V i (x t i)) = networkLyapunov σ V (x t) →
      ∃ d, HasDerivWithinAt (fun s => V i (x s i)) d (Ici 0) t ∧ d ≤ -α i (V i (x t i))) ∧
    (∀ B, (∀ t ≥ 0, ‖u t‖ ≤ B) →
      AntitoneOn (fun t => max (networkLyapunov σ V (x t)) (networkInputGain σ γ B)) (Ici 0) ∧
      ∀ ε > 0, ∀ᶠ t in atTop, networkLyapunov σ V (x t) < networkInputGain σ γ B + ε) := by
  have hn (i) (z : E i) : 0 ≤ V i z := ((h₁ i).nonneg (norm_nonneg z)).trans (hb i z).1
  have hvc (i) : Continuous (fun z : ∀ i, E i => V i (z i)) := (hc i).comp (continuous_apply i)
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx.2 t ht).continuousWithinAt
  have hv : NetworkDissipation Γ γ α (fun t i => V i (x t i)) u :=
    ⟨fun _ _ i => hn i _, fun i => (hvc i).comp_continuousOn hxc, hd⟩
  refine ⟨?_, networkLyapunov_bounds hσ h₁ h₂ hb, fun _ ht hin => hv.active hg hσ hγ ht hin,
    fun B hu => ⟨hv.antitone hg hσ hγ hα hu, fun ε hε => ?_⟩⟩
  · exact networkLyapunov_continuous hσ hc hn
  · have hlim := hv.tendsto_max hg hσ hγ hα hu
    exact (hlim.eventually_lt_const (lt_add_of_pos_right _ hε)).mono
      fun _ ht => (le_max_left _ _).trans_lt ht

end Lyapunov

end
end ControlPaperLib.Composition
