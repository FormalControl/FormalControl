import Mathlib
import ControlPaperLib.Foundations.ContinuousDependence
import ControlPaperLib.Foundations.NagumoAndInvariance
import ControlPaperLib.Stability.LyapunovAndISS

/-! # Attraction basins and Zubov's equation

We work with autonomous fields in finite dimension. Existence on the whole
positive half-line is part of basin membership. Finite segments need not
come from a complete flow.
-/

set_option autoImplicit false

namespace ControlPaperLib.Stability

noncomputable section

open ControlPaperLib.Foundations Set Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → E} {a : E} {x y : ℝ → E} {T : ℝ} {D : Set E}

/-- Under local uniqueness a forward trajectory on the whole half-line is maximal. -/
def regionOfAttraction (f : E → E) : Set E :=
  {a | ∃ x, IsForwardSolutionOn f a (Ici 0) x ∧ Tendsto x atTop (𝓝 0)}

/-- Lyapunov stability and attraction of a neighbourhood of the equilibrium. -/
structure AsymptoticallyStableOrigin (f : E → E) : Prop where
  equilibrium : f 0 = 0
  stable : ∀ ε > 0, ∃ δ > 0, ∀ a : E, ‖a‖ < δ →
    ∀ x, IsForwardSolutionOn f a (Ici 0) x → ∀ t ≥ 0, ‖x t‖ < ε
  attracts : regionOfAttraction f ∈ 𝓝 (0 : E)

namespace Zubov

private theorem restrictSol {S U : Set ℝ} (hx : IsForwardSolutionOn f a S x)
    (h : U ⊆ S) : IsForwardSolutionOn f a U x :=
  ⟨hx.1, fun t ht => (hx.2 t (h ht)).mono h⟩

private theorem unique (hf : LocallyLipschitz f)
    (hx : IsForwardSolutionOn f a (Icc 0 T) x)
    (hy : IsForwardSolutionOn f a (Icc 0 T) y) : EqOn x y (Icc 0 T) := by
  have hx' : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).continuousWithinAt
  have hy' : ContinuousOn y (Icc 0 T) := fun t ht => (hy.2 t ht).continuousWithinAt
  obtain ⟨_, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hx').union
      (isCompact_Icc.image_of_continuousOn hy')) hf.locallyLipschitzOn
  exact forward_solution_unique hK hx hy
    (fun _ h => Or.inl (mem_image_of_mem _ h)) (fun _ h => Or.inr (mem_image_of_mem _ h))

private theorem shift {S U : Set ℝ} {b : ℝ}
    (hx : ∀ t ∈ S, HasDerivWithinAt x (f (x t)) S t)
    (hm : ∀ t ∈ U, t + b ∈ S) :
    IsForwardSolutionOn f (x b) U (fun t => x (t + b)) := by
  refine ⟨by simp, fun t ht => ?_⟩
  simpa only [one_smul, Function.comp_def] using
    (hx _ (hm t ht)).scomp t (((hasDerivAt_id' t).add_const b).hasDerivWithinAt) (s := U)
      (fun u hu => hm u hu)

private theorem reverseSol (hx : IsForwardSolutionOn f a (Icc 0 T) x) :
    IsForwardSolutionOn (-f) (x T) (Icc 0 T) (fun t => x (T - t)) := by
  have hm : MapsTo (fun t => T - t) (Icc 0 T) (Icc 0 T) :=
    fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  refine ⟨by simp, fun t ht => ?_⟩
  simpa only [neg_smul, one_smul, Function.comp_def, Pi.neg_apply] using
    (hx.2 _ (hm ht)).scomp t (((hasDerivAt_id' t).const_sub T).hasDerivWithinAt) hm

private theorem joinSol {S : Set ℝ} (ht : 0 ≤ T)
    (hx : IsForwardSolutionOn f a (Icc 0 T) x)
    (hy : y T = x T) (dy : ∀ t ∈ S, HasDerivWithinAt y (f (y t)) S t)
    (hs : S ⊆ Ici T) (hm : T ∈ S) :
    ∃ z, IsForwardSolutionOn f a (Icc 0 T ∪ S) z ∧ EqOn z y S := by
  let z (s : ℝ) := if s ≤ T then x s else y s
  have zx : EqOn z x (Icc 0 T) := fun _ h => ite_eq_left h.2
  have zy : EqOn z y S := by
    intro s h
    rcases (show T ≤ s from hs h).eq_or_lt with h' | h'
    · subst s; simp [z, hy]
    · exact ite_eq_right h'.not_ge
  have d₁ (s) (h : s ∈ Icc 0 T) : HasDerivWithinAt z (f (z s)) (Icc 0 T) s := by
    rw [zx h]
    exact (hx.2 _ h).congr_of_mem (fun _ hu => zx hu) h
  have d₂ (s) (h : s ∈ S) : HasDerivWithinAt z (f (z s)) S s := by
    rw [zy h]
    exact (dy _ h).congr_of_mem (fun _ hu => zy hu) h
  refine ⟨z, ⟨(zx (left_mem_Icc.mpr ht)).trans hx.1, fun s h => ?_⟩, zy⟩
  rcases lt_trichotomy s T with h' | rfl | h'
  · exact (d₁ s (h.resolve_right fun h => h'.not_ge (hs h))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio T, Iio_mem_nhds h', fun _ hu => hu.2.resolve_right fun k =>
          (show _ < T from hu.1).not_ge (hs k)⟩)
  · exact (d₁ s (right_mem_Icc.mpr ht)).union (d₂ s hm)
  · exact (d₂ s (h.resolve_left fun h => h'.not_ge h.2)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi T, Ioi_mem_nhds h', fun _ hu => hu.2.resolve_left fun k =>
          (show T < _ from hu.1).not_ge k.2⟩)

private theorem basinSegment (hf : LocallyLipschitz f) (ht : 0 ≤ T)
    (hx : IsForwardSolutionOn f a (Icc 0 T) x) :
    a ∈ regionOfAttraction f ↔ x T ∈ regionOfAttraction f := by
  constructor
  · rintro ⟨y, hy, lim⟩
    rw [unique hf hx (restrictSol hy Icc_subset_Ici_self) (right_mem_Icc.mpr ht)]
    exact ⟨_, shift hy.2 (fun _ h => add_nonneg h ht),
      lim.comp (tendsto_atTop_add_const_right _ T tendsto_id)⟩
  · rintro ⟨y, hy, lim⟩
    have hy' := shift (U := Ici T) (b := -T) hy.2
      (fun t h => show 0 ≤ t + -T by simpa [← sub_eq_add_neg] using sub_nonneg.mpr (show T ≤ t from h))
    obtain ⟨z, hz, he⟩ := joinSol ht hx (y := fun t => y (t + -T))
      (by simp [hy.1]) hy'.2 Subset.rfl (self_mem_Ici)
    rw [Icc_union_Ici_eq_Ici ht] at hz
    exact ⟨z, hz, (lim.comp (tendsto_atTop_add_const_right _ (-T) tendsto_id)).congr'
      (eventually_ge_atTop T |>.mono fun _ h => (he h).symm)⟩

variable [FiniteDimensional ℝ E]

private theorem complete {L : ℝ≥0} (hg : LipschitzWith L g) (a : E) :
    ∃ x, IsForwardSolutionOn g a (Ici 0) x := by
  let δ := ((L : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have step (t : ℝ) (b : E) : ∃ y : ℝ → E, y t = b ∧
      ∀ s ∈ Icc t (t + δ), HasDerivWithinAt y (g (y s)) (Icc t (t + δ)) s := by
    let t₀ : Icc t (t + δ) := ⟨t, left_mem_Icc.mpr (by linarith)⟩
    have hp : IsPicardLindelof (fun _ => g) t₀ b ‖g b‖₊ 0 ((L + 1) * ‖g b‖₊) L := by
      apply IsPicardLindelof.of_time_independent _ hg.lipschitzOnWith
      · change _ * max (t + δ - t) (t - t) ≤ _
        rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le]
        simp only [NNReal.coe_zero, sub_zero, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
        rw [mul_right_comm, show ((L : ℝ) + 1) * δ = 1 from mul_inv_cancel₀ (by positivity),
          one_mul]
      · intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        calc
          ‖g z‖ ≤ ‖g z - g b‖ + ‖g b‖ := norm_le_norm_sub_add _ _
          _ ≤ L * ‖g b‖ + ‖g b‖ := add_le_add_left
            ((hg.norm_sub_le z b).trans (mul_le_mul_of_nonneg_left hz L.coe_nonneg)) _
          _ = _ := by simp [add_mul]
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have seg (k : ℕ) : ∃ x, IsForwardSolutionOn g a (Icc 0 (k * δ)) x := by
    induction k with
    | zero =>
      obtain ⟨x, hx, dx⟩ := step 0 a
      simp only [Nat.cast_zero, zero_mul]
      exact ⟨x, restrictSol (x := x) ⟨hx, dx⟩ (Icc_subset_Icc le_rfl (by linarith))⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      have ht : 0 ≤ k * δ := by positivity
      have ht' : k * δ ≤ k * δ + δ := by linarith
      obtain ⟨y, hy, dy⟩ := step (k * δ) (x (k * δ))
      obtain ⟨z, hz, _⟩ := joinSol ht hx hy dy Icc_subset_Ici_self (left_mem_Icc.mpr ht')
      rw [Icc_union_Icc_eq_Icc ht ht'] at hz
      exact ⟨z, hz⟩
  choose x hx using seg
  have cover (t : ℝ) : ∃ k : ℕ, t < k * δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
    exact ⟨k, (div_lt_iff₀ hδ).mp hk⟩
  choose k hk using cover
  let y (t : ℝ) := x (k t) t
  have agree (j : ℕ) : EqOn y (x j) (Icc 0 (j * δ)) := by
    intro t ht
    have sub (i : ℕ) (hi : t ≤ i * δ) :=
      restrictSol (hx i) (Icc_subset_Icc (le_refl (0 : ℝ)) hi)
    exact unique hg.locallyLipschitz (sub (k t) (hk t).le) (sub j ht.2)
      (right_mem_Icc.mpr ht.1)
  refine ⟨y, (hx (k 0)).1, fun t ht => ?_⟩
  have mem : t ∈ Icc 0 (k t * δ) := ⟨ht, (hk t).le⟩
  rw [agree _ mem]
  exact (((hx _).2 t mem).congr_of_mem (fun _ hu => agree _ hu) mem).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio _, Iio_mem_nhds (hk t), fun _ hu => ⟨hu.2, le_of_lt hu.1⟩⟩)

/-- Auxiliary complete flow obtained by extending the field from a closed ball. -/
private structure Flow (f : E → E) (R : ℝ) where
  field : E → E
  L : ℝ≥0
  lip : LipschitzWith L field
  agree : ∀ z, ‖z‖ ≤ R → f z = field z
  run : E → ℝ → E
  sol : ∀ z, IsForwardSolutionOn field z (Ici 0) (run z)

private theorem mkFlow (hf : LocallyLipschitz f) (R : ℝ) : Nonempty (Flow f R) := by
  obtain ⟨_, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R) hf.locallyLipschitzOn
  obtain ⟨g, hg, he⟩ := hK.extend_finite_dimension
  choose φ hφ using complete hg
  exact ⟨⟨g, _, hg, fun _ h => he (by rwa [mem_closedBall, dist_zero_right]), φ, hφ⟩⟩

variable {R : ℝ}

section
omit [FiniteDimensional ℝ E]

private theorem Flow.est (p : Flow f R) (a b : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (p.run a t) (p.run b t) ≤ Real.exp (p.L * T) * dist a b := by
  have h := initial_data_estimate (p.lip.lipschitzOnWith (s := univ))
    (restrictSol (p.sol a) (U := Icc 0 T) Icc_subset_Ici_self)
    (restrictSol (p.sol b) Icc_subset_Ici_self) (fun _ _ => trivial) (fun _ _ => trivial) t ht
  rw [(p.sol a).1, (p.sol b).1] at h
  rw [dist_eq_norm, dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 p.L.coe_nonneg)) (norm_nonneg _))

private theorem Flow.matches (p : Flow f R) {S : Set ℝ} (hs : S ⊆ Ici 0)
    (hb : ∀ t ∈ S, ‖p.run a t‖ ≤ R) : IsForwardSolutionOn f a S (p.run a) := by
  refine ⟨(p.sol a).1, fun t ht => ?_⟩
  rw [p.agree _ (hb t ht)]
  exact ((p.sol a).2 t (hs ht)).mono hs

private theorem Flow.eq (p : Flow f R) (hx : IsForwardSolutionOn f a (Icc 0 T) x)
    (hb : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) : EqOn (p.run a) x (Icc 0 T) := by
  apply unique p.lip.locallyLipschitz (restrictSol (p.sol a) Icc_subset_Ici_self)
  exact ⟨hx.1, fun t ht => by rw [← p.agree _ (hb _ ht)]; exact hx.2 t ht⟩

private theorem Flow.add (p : Flow f R) (a : E) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p.run (p.run a s) t = p.run a (t + s) :=
  unique p.lip.locallyLipschitz (restrictSol (p.sol _) Icc_subset_Ici_self)
    (shift (p.sol a).2 (fun _ h => add_nonneg h.1 hs)) (right_mem_Icc.mpr ht)

end

private theorem tube (hf : LocallyLipschitz f) (hx : IsForwardSolutionOn f a (Icc 0 T) x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∃ y, IsForwardSolutionOn f b (Icc 0 T) y ∧
      ∀ t ∈ Icc 0 T, dist (y t) (x t) < ε := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := x) (fun t ht => (hx.2 t ht).continuousWithinAt)
  obtain ⟨p⟩ := mkFlow hf (B + ε)
  have heq := p.eq hx (fun t ht => (hB t ht).trans (le_add_of_nonneg_right he.le))
  filter_upwards [ball_mem_nhds a (div_pos he (Real.exp_pos (p.L * T)))] with b hb
  have hd (t) (ht : t ∈ Icc 0 T) : dist (p.run b t) (x t) < ε := by
    rw [← heq ht]
    exact (p.est b a ht).trans_lt ((lt_div_iff₀' (Real.exp_pos _)).mp hb)
  refine ⟨p.run b, p.matches Icc_subset_Ici_self (fun t ht => ?_), hd⟩
  exact (norm_le_norm_add_const_of_dist_le (hd t ht).le).trans (add_le_add_left (hB t ht) _)

private theorem closureSegment (hf : LocallyLipschitz f) (ht : 0 ≤ T)
    (hx : IsForwardSolutionOn f a (Icc 0 T) x)
    (h : ∀ b y, IsForwardSolutionOn f b (Icc 0 T) y → b ∈ D → y T ∈ D)
    (ha : a ∈ closure D) : x T ∈ closure D := by
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨b, ⟨y, hy, hd⟩, hb⟩ := frequently_iff.mp (mem_closure_iff_frequently.mp ha)
    (tube hf hx he)
  exact ⟨y T, h b y hy hb, by rw [dist_comm]; exact hd T (right_mem_Icc.mpr ht)⟩

private theorem closureBasin (hf : LocallyLipschitz f) (ht : 0 ≤ T)
    (hx : IsForwardSolutionOn f a (Icc 0 T) x) :
    a ∈ closure (regionOfAttraction f) ↔ x T ∈ closure (regionOfAttraction f) := by
  refine ⟨closureSegment hf ht hx (fun _ _ hy => (basinSegment hf ht hy).mp), ?_⟩
  have rev (b : E) (y : ℝ → E) (hy : IsForwardSolutionOn (-f) b (Icc 0 T) y) :
      b ∈ regionOfAttraction f → y T ∈ regionOfAttraction f := by
    have hr := reverseSol hy
    rw [neg_neg] at hr
    simpa [hy.1] using (basinSegment hf ht hr).mpr
  simpa [hx.1] using closureSegment hf.neg ht (reverseSol hx) rev

omit [FiniteDimensional ℝ E] in
private theorem transport {S : Set ℝ} (hs : S.OrdConnected)
    (hx : ∀ t ∈ S, HasDerivWithinAt x (f (x t)) S t)
    (h : ∀ a T y, 0 ≤ T → IsForwardSolutionOn f a (Icc 0 T) y → (a ∈ D ↔ y T ∈ D))
    {s t : ℝ} (hs' : s ∈ S) (ht : t ∈ S) : x s ∈ D ↔ x t ∈ D := by
  have aux (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) : x u ∈ D ↔ x v ∈ D := by
    have hsol := shift (b := u) (U := Icc 0 (v - u)) hx
      (fun r hr => hs.out hu hv ⟨le_add_of_nonneg_left hr.1, add_le_of_le_sub_right hr.2⟩)
    simpa using h _ _ _ (sub_nonneg.mpr huv) hsol
  exact (le_total s t).elim (aux _ _ hs' ht) fun h' => (aux _ _ ht hs' h').symm

end Zubov

open Zubov

/-- Membership is constant over the whole interval of any solution,
including both directions of a maximal trajectory. -/
theorem regionOfAttraction_invariant (hf : LocallyLipschitz f) {S : Set ℝ}
    (hs : S.OrdConnected) (hx : ∀ t ∈ S, HasDerivWithinAt x (f (x t)) S t)
    {s t : ℝ} (hs' : s ∈ S) (ht : t ∈ S) :
    x s ∈ regionOfAttraction f ↔ x t ∈ regionOfAttraction f :=
  transport hs hx (fun _ _ _ hT hy => basinSegment hf hT hy) hs' ht

theorem regionOfAttraction_forwardInvariant (hf : LocallyLipschitz f) :
    IsForwardInvariant f (regionOfAttraction f) := by
  intro a ha x hx t ht
  exact (basinSegment hf ht (restrictSol hx Icc_subset_Ici_self)).mp ha

/-- Points of the basin can be followed for a common finite time into
any prescribed neighbourhood of zero, locally uniformly in the initial state. -/
private theorem localAttraction [FiniteDimensional ℝ E] (hf : LocallyLipschitz f)
    (h : AsymptoticallyStableOrigin f) (ha : a ∈ regionOfAttraction f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∃ B : ℝ, ∀ᶠ b in 𝓝 a, ∃ y, IsForwardSolutionOn f b (Ici 0) y ∧
      Tendsto y atTop (𝓝 0) ∧ (∀ t ≥ 0, ‖y t‖ ≤ B) ∧ ∀ t ≥ T, ‖y t‖ < ε := by
  obtain ⟨δ, hd, hst⟩ := h.stable ε he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h.attracts
  let d := min δ r / 2
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨x, hx, lim⟩ := ha
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim.eventually (ball_mem_nhds _ hd'))).exists
  have seg := restrictSol hx (U := Icc 0 T) Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := x) (fun t ht => (seg.2 t ht).continuousWithinAt)
  refine ⟨T, hT, max (B + d) ε, ?_⟩
  filter_upwards [tube hf seg hd'] with b hb
  obtain ⟨z, hz, close⟩ := hb
  have hsm : dist (z T) 0 < min δ r := by
    apply (dist_triangle _ (x T) _).trans_lt
    rw [← add_halves (min δ r)]
    exact add_lt_add (close _ (right_mem_Icc.mpr hT)) hsmall
  obtain ⟨y, hy, lim'⟩ := (basinSegment hf hT hz).mpr (hball (lt_min_iff.mp hsm).2)
  have eqn := unique hf (restrictSol hy Icc_subset_Ici_self) hz
  have tail (t : ℝ) (ht : T ≤ t) : ‖y t‖ < ε := by
    have ht' : ‖y T‖ < δ := by
      rw [eqn (right_mem_Icc.mpr hT), ← dist_zero_right]
      exact (lt_min_iff.mp hsm).1
    simpa using hst _ ht' _ (shift (b := T) (U := Ici 0) hy.2
      (fun _ h => add_nonneg h hT)) (t - T) (sub_nonneg.mpr ht)
  refine ⟨y, hy, lim', fun t ht => ?_, tail⟩
  rcases le_total t T with hle | hle
  · rw [eqn ⟨ht, hle⟩]
    exact le_max_of_le_left ((norm_le_norm_add_const_of_dist_le (close t ⟨ht, hle⟩).le).trans
      (add_le_add_left (hB t ⟨ht, hle⟩) _))
  · exact le_max_of_le_right (tail t hle).le

variable [FiniteDimensional ℝ E]

theorem isOpen_regionOfAttraction (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f) :
    IsOpen (regionOfAttraction f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨_, _, _, he⟩ := localAttraction hf h ha zero_lt_one
  exact he.mono fun _ ⟨y, hy, lim, _⟩ => ⟨y, hy, lim⟩

/-- The boundary is invariant up to either endpoint of existence. -/
theorem frontier_regionOfAttraction_invariant (hf : LocallyLipschitz f)
    (h : AsymptoticallyStableOrigin f) {S : Set ℝ} (hs : S.OrdConnected)
    (hx : ∀ t ∈ S, HasDerivWithinAt x (f (x t)) S t)
    {s t : ℝ} (hs' : s ∈ S) (ht : t ∈ S) :
    x s ∈ frontier (regionOfAttraction f) ↔ x t ∈ frontier (regionOfAttraction f) := by
  rw [frontier, (isOpen_regionOfAttraction hf h).interior_eq]
  exact and_congr (transport hs hx (fun _ _ _ hT hy => closureBasin hf hT hy) hs' ht)
    (not_congr (regionOfAttraction_invariant hf hs hx hs' ht))

omit [FiniteDimensional ℝ E] in
theorem isConnected_regionOfAttraction (hf : LocallyLipschitz f)
    (h : AsymptoticallyStableOrigin f) : IsConnected (regionOfAttraction f) := by
  have h0 := mem_of_mem_nhds h.attracts
  have arc (a) (ha : a ∈ regionOfAttraction f) :
      ∃ S ⊆ regionOfAttraction f, a ∈ S ∧ (0 : E) ∈ S ∧ IsPreconnected S := by
    obtain ⟨x, hx, lim⟩ := ha
    have hc : ContinuousOn x (Ici 0) := fun _ ht => (hx.2 _ ht).continuousWithinAt
    have hcl : (0 : E) ∈ closure (x '' Ici 0) := mem_closure_of_tendsto lim
      ((eventually_ge_atTop 0).mono fun t ht => mem_image_of_mem _ ht)
    refine ⟨insert 0 (x '' Ici 0), insert_subset h0 ?_,
      Or.inr ⟨0, self_mem_Ici, hx.1⟩, Or.inl rfl,
      (isPreconnected_Ici.image x hc).subset_closure (subset_insert ..)
        (insert_subset hcl subset_closure)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact regionOfAttraction_forwardInvariant hf a ⟨x, hx, lim⟩ x hx t ht
  refine ⟨⟨0, h0⟩, isPreconnected_of_forall_pair ?_⟩
  intro a ha b hb
  obtain ⟨s, hs, ha', hz, hc⟩ := arc _ ha
  obtain ⟨t, ht, hb', hz', hd⟩ := arc _ hb
  exact ⟨s ∪ t, union_subset hs ht, Or.inl ha', Or.inr hb', hc.union 0 hz hz' hd⟩

theorem isPathConnected_regionOfAttraction (hf : LocallyLipschitz f)
    (h : AsymptoticallyStableOrigin f) : IsPathConnected (regionOfAttraction f) :=
  (isOpen_regionOfAttraction hf h).isConnected_iff_isPathConnected.mp
    (isConnected_regionOfAttraction hf h)

section Sublevel
variable {V : E → ℝ} {c : ℝ}

namespace Zubov

omit [FiniteDimensional ℝ E] in
private theorem stays (h0 : f 0 = 0) (hf : LocallyLipschitz f)
    (hD : IsOpen D) (hV : ContDiffOn ℝ 1 V D)
    (hk : IsCompact {z ∈ D | V z ≤ c})
    (hd : ∀ z ∈ D, V z ≤ c → z ≠ 0 → fderiv ℝ V z (f z) < 0) :
    IsForwardInvariantSegment f {z ∈ D | V z ≤ c} := by
  intro a ha T hT x hx
  let K := {z ∈ D | V z ≤ c}
  have hc : ContinuousOn x (Icc 0 T) := fun t ht => (hx.2 t ht).continuousWithinAt
  have hcl : IsClosed ((x ⁻¹' K) ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc hk.isClosed
  have hm : 0 ∈ x ⁻¹' K := by simpa [hx.1, K] using ha
  apply hcl.Icc_subset_of_forall_mem_nhdsWithin hm
  rintro t ⟨hxt, ht⟩
  change x t ∈ K at hxt
  have ht' := Ico_subset_Icc_self ht
  have hr := (hx.2 t ht').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hr' := hr.mono Ioi_subset_Ici_self
  by_cases he : x t = 0
  · have hs := shift (b := t) (U := Icc 0 (T - t)) hx.2
      (fun u hu => ⟨add_nonneg hu.1 ht.1, add_le_of_le_sub_right hu.2⟩)
    have hz : IsForwardSolutionOn f (x t) (Icc 0 (T - t)) (fun _ => 0) :=
      ⟨he.symm, fun s _ => by rw [h0]; exact hasDerivWithinAt_const _ _ _⟩
    filter_upwards [Ioc_mem_nhdsGT ht.2] with s hs'
    have eq := unique hf hs hz (show s - t ∈ Icc 0 (T - t) from
      ⟨sub_nonneg.mpr hs'.1.le, by linarith [hs'.2]⟩)
    change x s ∈ K
    simpa [he, show x s = 0 by simpa using eq] using hxt
  · have dV := ((hV.differentiableOn one_ne_zero _ hxt.1).differentiableAt
      (hD.mem_nhds hxt.1)).hasFDerivAt.comp_hasDerivWithinAt t hr'
    have dec := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp dV
    filter_upwards [dec.eventually_lt_const (hd _ hxt.1 hxt.2 he),
      hr'.continuousWithinAt.tendsto (hD.mem_nhds hxt.1), self_mem_nhdsWithin] with s hsl hm' hs'
    exact ⟨hm', ((slope_neg_iff_of_le (show t < s from hs').le).mp hsl).le.trans hxt.2⟩

omit [FiniteDimensional ℝ E] in
private theorem converges (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hD : IsOpen D)
    (hV : ContDiffOn ℝ 1 V D) (hv0 : V 0 = 0) (hp : ∀ z ∈ D, z ≠ 0 → 0 < V z)
    (hk : IsCompact {z ∈ D | V z ≤ c})
    (hd : ∀ z ∈ D, V z ≤ c → z ≠ 0 → fderiv ℝ V z (f z) < 0)
    (hx : IsForwardSolutionOn f a (Ici 0) x)
    (hm : ∀ t ≥ 0, x t ∈ {z ∈ D | V z ≤ c}) : Tendsto x atTop (𝓝 0) := by
  let K := {z ∈ D | V z ≤ c}
  let d (z : E) := fderiv ℝ V z (f z)
  have sub : K ⊆ D := fun _ h => h.1
  have der (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt (fun s => V (x s)) (d (x t)) (Ici 0) t :=
    ((hV.differentiableOn one_ne_zero _ (hm t ht).1).differentiableAt
      (hD.mem_nhds (hm t ht).1)).hasFDerivAt.comp_hasDerivWithinAt _ (hx.2 _ ht)
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ V (x t) := by
    by_cases h : x t = 0
    · simp [h, hv0]
    · exact (hp _ (hm t ht).1 h).le
  have anti {v d' : ℝ → ℝ} (hder : ∀ t ∈ Ici 0, HasDerivWithinAt v (d' t) (Ici 0) t)
      (hb : ∀ t ≥ 0, d' t ≤ 0) : AntitoneOn v (Ici 0) := by
    intro s hs t _ hst
    have hs' : Icc s t ⊆ Ici 0 := fun r hr => le_trans hs hr.1
    simpa using exp_decay_on_Icc (k := 0)
      (fun r hr => (hder r (hs' hr)).mono hs')
      (fun r hr => by simpa using hb r (hs' hr)) t (right_mem_Icc.mpr hst)
  have ha := anti der (fun t ht => by
    by_cases h : x t = 0
    · simp [d, h, h0]
    · exact (hd _ (hm t ht).1 (hm t ht).2 h).le)
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ t in atTop, V (x t) < r := by
    suffices ∃ s ≥ 0, V (x s) < r by
      obtain ⟨s, hs, h⟩ := this
      exact (eventually_ge_atTop s).mono fun t ht => (ha hs (hs.trans ht) ht).trans_lt h
    by_contra! hstay
    let M := K ∩ V ⁻¹' Ici r
    have hM : IsCompact M := hk.of_isClosed_subset
      ((hV.continuousOn.mono sub).preimage_isClosed_of_isClosed hk.isClosed isClosed_Ici)
      inter_subset_left
    have hmem (t : ℝ) (ht : 0 ≤ t) : x t ∈ M := ⟨hm t ht, hstay t ht⟩
    obtain ⟨z, hz, hzmax⟩ := hM.exists_isMaxOn ⟨x 0, hmem 0 le_rfl⟩
      (((hV.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
        hf.continuous.continuousOn).mono (inter_subset_left.trans sub))
    have hn : d z < 0 := hd z hz.1.1 hz.1.2 (by
      intro he
      have h : r ≤ V z := hz.2
      rw [he, hv0] at h
      exact hr.not_ge h)
    have lin := anti (v := fun t => V (x t) - d z * t)
      (fun t ht => (der t ht).sub ((hasDerivWithinAt_id t (Ici 0)).const_mul (d z)))
      (fun t ht => by
        have h : d (x t) ≤ d z := isMaxOn_iff.mp hzmax _ (hmem t ht)
        simpa using sub_nonpos.mpr h)
    obtain ⟨t, ht⟩ := exists_gt (max 0 (V (x 0) / (-d z)))
    have ht' := (le_max_left _ _).trans ht.le
    have hbig := (div_lt_iff₀ (neg_pos.mpr hn)).mp ((le_max_right _ _).trans_lt ht)
    have hlin := lin (show 0 ∈ Ici (0 : ℝ) from self_mem_Ici) ht' ht'
    linarith only [hlin, hbig, nn _ ht']
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := K ∩ {z | ε ≤ ‖z‖}
  have hM : IsCompact M := hk.inter_right (isClosed_le continuous_const continuous_norm)
  by_cases hne : M.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hM.exists_isMinOn hne
      (hV.continuousOn.mono (inter_subset_left.trans sub))
    have hpz := hp z hz.1.1 (by
      intro heq
      have h : ε ≤ ‖z‖ := hz.2
      simp [heq, he.not_ge] at h)
    filter_upwards [eventually_ge_atTop (0 : ℝ), small _ hpz] with t ht hlt
    rw [dist_zero_right]
    exact lt_of_not_ge fun h => hlt.not_ge (isMinOn_iff.mp hmin _ ⟨hm _ ht, h⟩)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [dist_zero_right]
    exact lt_of_not_ge fun h => hne ⟨x t, hm _ ht, h⟩

end Zubov

/-- Strict descent is needed only on the compact sublevel. The extension
of the vector field used for existence agrees with it on this entire set. -/
theorem compact_sublevel_regionOfAttraction (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hD : IsOpen D) (hz : (0 : E) ∈ D) (hV : ContDiffOn ℝ 1 V D)
    (hv0 : V 0 = 0) (hp : ∀ z ∈ D, z ≠ 0 → 0 < V z)
    (hk : IsCompact {z ∈ D | V z ≤ c})
    (hd : ∀ z ∈ D, V z ≤ c → z ≠ 0 → fderiv ℝ V z (f z) < 0) :
    IsForwardInvariantSegment f {z ∈ D | V z ≤ c} ∧
    IsForwardInvariant f {z ∈ D | V z ≤ c} ∧ {z ∈ D | V z ≤ c} ⊆ regionOfAttraction f := by
  have hi := stays h0 hf hD hV hk hd
  have allTime {g : E → E} (h : IsForwardInvariantSegment g {z ∈ D | V z ≤ c}) :
      IsForwardInvariant g {z ∈ D | V z ≤ c} := by
    intro a ha x hx t ht
    exact h a ha (t + 1) (by linarith) x (restrictSol hx Icc_subset_Ici_self)
      t ⟨ht, by linarith⟩
  refine ⟨hi, allTime hi, fun a ha => ?_⟩
  obtain ⟨R, hR⟩ := hk.isBounded.exists_norm_le
  obtain ⟨p⟩ := mkFlow hf R
  have h0' : p.field 0 = 0 := (p.agree 0 (hR 0 ⟨hz, by
    rw [hv0]
    by_cases he : a = 0
    · have hh := ha.2
      rwa [he, hv0] at hh
    · exact (hp a ha.1 he).le.trans ha.2⟩)).symm.trans h0
  have hstay := allTime (stays h0' p.lip.locallyLipschitz hD hV hk
    (fun z h hz' hn => by rw [← p.agree z (hR _ ⟨h, hz'⟩)]; exact hd z h hz' hn))
    a ha _ (p.sol a)
  have hsol := p.matches (a := a) Subset.rfl (fun t ht => hR _ (hstay t ht))
  exact ⟨_, hsol, converges hf h0 hD hV hv0 hp hk hd hsol hstay⟩

/-- The same estimate for an unrestricted sublevel contained in an open
domain of differentiability. -/
theorem compact_sublevel_subset_regionOfAttraction (hf : LocallyLipschitz f) (h0 : f 0 = 0)
    (hD : IsOpen D) (hz : (0 : E) ∈ D) (hV : ContDiffOn ℝ 1 V D)
    (hv0 : V 0 = 0) (hp : ∀ z ∈ D, z ≠ 0 → 0 < V z)
    (hk : IsCompact {z | V z ≤ c}) (hs : {z | V z ≤ c} ⊆ D)
    (hd : ∀ z, V z ≤ c → z ≠ 0 → fderiv ℝ V z (f z) < 0) :
    IsForwardInvariantSegment f {z | V z ≤ c} ∧ IsForwardInvariant f {z | V z ≤ c} ∧
      {z | V z ≤ c} ⊆ regionOfAttraction f := by
  have he : {z ∈ D | V z ≤ c} = {z | V z ≤ c} :=
    Subset.antisymm (fun _ h => h.2) (fun _ h => ⟨hs h, h⟩)
  have h := compact_sublevel_regionOfAttraction hf h0 hD hz hV hv0 hp
    (show IsCompact {z ∈ D | V z ≤ c} by rwa [he]) (fun z _ => hd z)
  rwa [he] at h

end Sublevel

/-- A classical Zubov certificate. Continuity of the rate on the ambient
space controls its integral up to finite boundary points. The last filter
expresses escape to infinity within the domain. -/
structure IsZubovPair (f : E → E) (D : Set E) (V h : E → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 V D
  zero : V 0 = 0
  values : ∀ z ∈ D, z ≠ 0 → 0 < V z ∧ V z < 1
  rate : Continuous h
  rate_zero : h 0 = 0
  rate_pos : ∀ z ∈ D, z ≠ 0 → 0 < h z
  equation : ∀ z ∈ D, fderiv ℝ V z (f z) = -h z * (1 - V z)
  boundary : ∀ z ∈ frontier D, Tendsto V (𝓝[D] z) (𝓝 1)
  infinity : Tendsto V (cocompact E ⊓ 𝓟 D) (𝓝 1)

namespace IsZubovPair

variable {V h : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Zubov's equation pulled back to a solution, also at one-sided endpoints. -/
theorem alongSolution (p : IsZubovPair f D V h) (hD : IsOpen D)
    {S : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (f (x t)) S t) (ht : x t ∈ D) :
    HasDerivWithinAt (V ∘ x) (-h (x t) * (1 - V (x t))) S t := by
  rw [← p.equation _ ht]
  exact ((p.smooth.differentiableOn one_ne_zero _ ht).differentiableAt
    (hD.mem_nhds ht)).hasFDerivAt.comp_hasDerivWithinAt t hx

omit [FiniteDimensional ℝ E] in
private theorem lt (p : IsZubovPair f D V h) (ha : a ∈ D) : V a < 1 := by
  by_cases e : a = 0
  · simp [e, p.zero]
  · exact (p.values a ha e).2

omit [FiniteDimensional ℝ E] in
theorem compact (p : IsZubovPair f D V h) (hD : IsOpen D) {c : ℝ} (hc : c < 1) :
    IsCompact {z ∈ D | V z ≤ c} := by
  let K := {z ∈ D | V z ≤ c}
  have sub : K ⊆ D := fun _ h => h.1
  have hclosed : IsClosed K := by
    apply isClosed_of_closure_subset
    intro z hz
    have : NeBot (𝓝[K] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hh : ∀ᶠ u in 𝓝[K] z, V u ≤ c := eventually_mem_nhdsWithin.mono fun _ h => h.2
    have le := nhdsWithin_mono z sub
    by_cases hd : z ∈ D
    · exact ⟨hd, le_of_tendsto ((p.smooth.continuousOn z hd).tendsto.mono_left le) hh⟩
    · have hfr : z ∈ frontier D := by
        rw [frontier, hD.interior_eq]
        exact ⟨closure_mono sub hz, hd⟩
      exact (hc.not_ge (le_of_tendsto ((p.boundary z hfr).mono_left le) hh)).elim
  obtain ⟨L, hL, hs⟩ := mem_cocompact.mp
    (eventually_inf_principal.mp (p.infinity.eventually_const_lt hc))
  exact hL.of_isClosed_subset hclosed (fun z hz => by
    by_contra hn
    exact (hs hn hz.1).not_ge hz.2)

omit [FiniteDimensional ℝ E] in
private theorem backward (p : IsZubovPair f D V h) (hD : IsOpen D) (ht : 0 ≤ T)
    (hx : IsForwardSolutionOn (-f) a (Icc 0 T) x) (ha : a ∈ D) : x T ∈ D := by
  have hc : ContinuousOn x (Icc 0 T) := fun _ ht => (hx.2 _ ht).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (p.rate.comp_continuousOn hc)
  let B := max M 0 + 1
  have hB : 0 < B := by unfold B; positivity
  let c := 1 - Real.exp (-B * (T + 1)) * (1 - V a)
  have gap := sub_pos.mpr (p.lt ha)
  have hlt : c < 1 := sub_lt_self _ (mul_pos (Real.exp_pos _) gap)
  let K := {z ∈ D | V z ≤ c}
  have hcl : IsClosed ((x ⁻¹' K) ∩ Icc 0 T) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc (p.compact hD hlt).isClosed
  have lower (t : ℝ) (h : t ≤ T) :
      1 - c < Real.exp (-B * (t - 0)) * (1 - V a) := by
    unfold c
    rw [sub_sub_cancel]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left (by linarith) (neg_lt_zero.mpr hB))) gap
  have hstart : 0 ∈ x ⁻¹' K := by
    have h := lower 0 ht
    simp only [sub_zero, mul_zero, Real.exp_zero, one_mul] at h
    rw [mem_preimage, hx.1]
    exact ⟨ha, by linarith⟩
  suffices Icc 0 T ⊆ x ⁻¹' K from (this (right_mem_Icc.mpr ht)).1
  apply hcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hstart
  intro t htime hstay
  have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) htime.2.le
  have der (s) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun u => 1 - V (x u)) (-h (x s) * (1 - V (x s))) (Icc 0 t) s := by
    have hm := (hstay hs).1
    have hv := ((p.smooth.differentiableOn one_ne_zero _ hm).differentiableAt
      (hD.mem_nhds hm)).hasFDerivAt.comp_hasDerivWithinAt s ((hx.2 s (hsub hs)).mono hsub)
    simpa only [Function.comp_def, Pi.neg_apply, map_neg, neg_neg, p.equation _ hm] using
      hv.const_sub 1
  have hg := exp_lower_bound_on_Icc (γ := B) der (fun s hs => by
    have hb : h (x s) ≤ B := (le_abs_self _).trans ((hM s (hsub hs)).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb)
      (sub_nonneg.mpr (p.lt (hstay hs).1).le)) t (right_mem_Icc.mpr htime.1)
  rw [hx.1] at hg
  have hstrict : V (x t) < c := by linarith [lower t htime.2.le]
  have htD : x t ∈ D := (hstay (right_mem_Icc.mpr htime.1)).1
  have lim := ((hx.2 t (Ico_subset_Icc_self htime)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem htime)).continuousWithinAt.tendsto
  have limV := (p.smooth.continuousOn.continuousAt (hD.mem_nhds htD)).tendsto.comp lim
  exact nhdsWithin_mono _ Ioi_subset_Ici_self
    ((lim.eventually (hD.mem_nhds htD)).and (limV.eventually_lt_const hstrict) |>.mono
      (fun _ h => ⟨h.1, h.2.le⟩))

/-- The boundary limit and the equation exclude finite entry from the exterior. -/
theorem eq_regionOfAttraction (p : IsZubovPair f D V h)
    (hf : LocallyLipschitz f) (h0 : f 0 = 0) (hD : IsOpen D) (hz : (0 : E) ∈ D) :
    D = regionOfAttraction f := by
  apply Subset.antisymm
  · intro a ha
    refine (compact_sublevel_regionOfAttraction hf h0 hD hz p.smooth p.zero
      (fun z h hn => (p.values z h hn).1) (p.compact hD (p.lt ha)) ?_).2.2 ⟨ha, le_rfl⟩
    intro z hz _ hn
    rw [p.equation z hz]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (p.rate_pos z hz hn)) (sub_pos.mpr (p.lt hz))
  · rintro a ⟨x, hx, lim⟩
    obtain ⟨T, ht, hm⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (lim.eventually (hD.mem_nhds hz))).exists
    simpa [hx.1] using p.backward hD ht (reverseSol (restrictSol hx Icc_subset_Ici_self)) hm

end IsZubovPair

namespace Zubov

/-! ### Finite-horizon envelopes

For a complete extension of the field, maximize
`exp(t) * max (‖φ(t,x)‖ - ε) 0` on a finite interval. Below the chosen
cap the terminal part of the trajectory is in the small stable ball.
Time translation thus decreases the envelope exponentially. Equality holds
locally when the maximum cannot be attained at the initial time. -/

private theorem uniformAttraction (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ regionOfAttraction f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ a ∈ K, ∃ x,
      IsForwardSolutionOn f a (Ici 0) x ∧ (∀ t ≥ 0, ‖x t‖ ≤ B) ∧ ∀ t ≥ T, ‖x t‖ < ε := by
  refine hk.induction_on (p := fun S => ∃ T ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ a ∈ S, ∃ x,
    IsForwardSolutionOn f a (Ici 0) x ∧ (∀ t ≥ 0, ‖x t‖ ≤ B) ∧ ∀ t ≥ T, ‖x t‖ < ε)
      ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, 0, le_rfl, by simp⟩
  · rintro s t hst ⟨T, ht, B, hb, H⟩
    exact ⟨T, ht, B, hb, fun a ha => H a (hst ha)⟩
  · rintro s t ⟨T, ht, B, hb, H⟩ ⟨U, hu, C, hc, G⟩
    refine ⟨max T U, le_max_of_le_left ht, max B C, le_max_of_le_left hb, fun a ha => ?_⟩
    rcases ha with ha | ha
    · obtain ⟨x, hx, bd, tail⟩ := H a ha
      exact ⟨x, hx, fun _ ht => le_max_of_le_left (bd _ ht),
        fun _ ht => tail _ (le_of_max_le_left ht)⟩
    · obtain ⟨x, hx, bd, tail⟩ := G a ha
      exact ⟨x, hx, fun _ ht => le_max_of_le_right (bd _ ht),
        fun _ ht => tail _ (le_of_max_le_right ht)⟩
  · intro a ha
    obtain ⟨T, ht, B, hB⟩ := localAttraction hf h (hs ha) he
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hB, T, ht, max B 0, le_max_right _ _, ?_⟩
    rintro b ⟨y, hy, _, bd, tail⟩
    exact ⟨y, hy, fun _ ht => le_max_of_le_left (bd _ ht), tail⟩

section
omit [FiniteDimensional ℝ E]
variable {R ε C : ℝ}

private def cost (ε : ℝ) (x : E) : ℝ := max (‖x‖ - ε) 0

omit [NormedSpace ℝ E] in
private theorem cost_le (he : 0 < ε) (z : E) : cost ε z ≤ ‖z‖ :=
  max_le (sub_le_self _ he.le) (norm_nonneg _)

omit [NormedSpace ℝ E] in
private theorem cost_lip (ε : ℝ) : LipschitzWith 1 (cost (E := E) ε) := by
  have hd : LipschitzWith 1 (fun x : E => ‖x‖ - ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  unfold cost
  exact (hd.max (LipschitzWith.const (α := E) (0 : ℝ))).weaken (by simp)

private structure Envelope (p : Flow f R) (ε T : ℝ) where
  Q : E → ℝ
  bound : ∀ z t, t ∈ Icc 0 T → Real.exp t * cost ε (p.run z t) ≤ Q z
  attain : ∀ z, ∃ t ∈ Icc 0 T, Q z = Real.exp t * cost ε (p.run z t)
  time : 0 ≤ T

private theorem mkEnvelope (p : Flow f R) (ε : ℝ) (ht : 0 ≤ T) :
    Nonempty (Envelope p ε T) := by
  let u (z : E) (t : ℝ) := Real.exp t * cost ε (p.run z t)
  have best (z : E) : ∃ t ∈ Icc 0 T, IsMaxOn (u z) (Icc 0 T) t := by
    have hc : ContinuousOn (p.run z) (Icc 0 T) :=
      fun _ h => ((p.sol z).2 _ h.1).continuousWithinAt.mono Icc_subset_Ici_self
    exact isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht⟩
      (Real.continuous_exp.continuousOn.mul
        ((cost_lip ε).continuous.comp_continuousOn hc))
  choose τ hτ hm using best
  exact ⟨⟨fun z => u z (τ z), fun z t h => isMaxOn_iff.mp (hm z) _ h,
    fun z => ⟨τ z, hτ z, rfl⟩, ht⟩⟩

variable {p : Flow f R}

private theorem Envelope.start (q : Envelope p ε T) (z : E) : cost ε z ≤ q.Q z := by
  simpa [(p.sol z).1] using q.bound z 0 (left_mem_Icc.mpr q.time)

private theorem Envelope.nn (q : Envelope p ε T) (z : E) : 0 ≤ q.Q z :=
  (le_max_right _ _).trans (q.start z)

private theorem Envelope.lip (q : Envelope p ε T) :
    ∃ L : ℝ≥0, LipschitzWith L q.Q := by
  let B := Real.exp T * Real.exp (p.L * T)
  have hb : 0 < B := by unfold B; positivity
  have aux (x y : E) : q.Q x - q.Q y ≤ B * dist x y := by
    obtain ⟨t, ht, eqn⟩ := q.attain x
    have h := (cost_lip ε).dist_le_mul (p.run x t) (p.run y t)
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    calc
      q.Q x - q.Q y ≤ Real.exp t * cost ε (p.run x t) -
          Real.exp t * cost ε (p.run y t) := by rw [eqn]; exact sub_le_sub_left (q.bound y t ht) _
      _ ≤ Real.exp t * (Real.exp (p.L * T) * dist x y) := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.trans (p.est x y ht)))
          (Real.exp_pos _).le
      _ ≤ B * dist x y := by
        unfold B
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (by positivity)
  refine ⟨⟨B, hb.le⟩, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux x y, by rw [dist_comm]; exact aux y x⟩

private theorem Envelope.norm_le (q : Envelope p ε T) {z : E} (hz : q.Q z ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖p.run z t‖ ≤ C + ε := by
  have h : cost ε (p.run z t) ≤ C :=
    (le_mul_of_one_le_left (le_max_right _ _) (Real.one_le_exp_iff.mpr ht.1)).trans
      ((q.bound z t ht).trans hz)
  exact sub_le_iff_le_add.mp ((le_max_left _ _).trans h)

private theorem Envelope.upper (q : Envelope p ε T) {z : E}
    {s : ℝ} (hs : 0 ≤ s)
    (tail : ∀ t ≥ T, ‖p.run z t‖ ≤ ε) :
    q.Q (p.run z s) ≤ Real.exp (-s) * q.Q z := by
  obtain ⟨t, ht, eqn⟩ := q.attain (p.run z s)
  rw [eqn, p.add _ ht.1 hs]
  rcases le_total (t + s) T with h | h
  · have hd := mul_le_mul_of_nonneg_left (q.bound z (t + s) ⟨add_nonneg ht.1 hs, h⟩)
      (Real.exp_pos (-s)).le
    rwa [← mul_assoc, ← Real.exp_add, show -s + (t + s) = t by ring] at hd
  · rw [cost, max_eq_right (sub_nonpos.mpr (tail _ h)), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (q.nn _)

private theorem Envelope.lower (q : Envelope p ε T) (he : 0 < ε) {z : E}
    {s : ℝ} (hs : 0 ≤ s) (small : ∀ t ∈ Icc 0 s, Real.exp t * ‖p.run z t‖ < q.Q z) :
    Real.exp (-s) * q.Q z ≤ q.Q (p.run z s) := by
  obtain ⟨t, ht, eqn⟩ := q.attain z
  have hts : s ≤ t := by
    by_contra! h
    exact (small t ⟨ht.1, h.le⟩).not_ge (eqn.le.trans
      (mul_le_mul_of_nonneg_left (cost_le he _) (Real.exp_pos _).le))
  have h := q.bound (p.run z s) (t - s)
    ⟨sub_nonneg.mpr hts, (sub_le_self t hs).trans ht.2⟩
  rw [p.add _ (sub_nonneg.mpr hts) hs, sub_add_cancel] at h
  rw [eqn, ← mul_assoc, ← Real.exp_add, neg_add_eq_sub]
  exact h
end

/-- The lower cap can be chosen on an arbitrary compact part of the
basin before the upper cap and the time horizon are specified. -/
private theorem envelopes (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ regionOfAttraction f)
    {ε : ℝ} (he : 0 < ε) (hb : closedBall (0 : E) (2 * ε) ⊆ regionOfAttraction f) :
    ∃ A ≥ (0 : ℝ), ∀ C ≥ A, ∃ R T : ℝ, ∃ p : Flow f R, ∃ q : Envelope p ε T,
      q.Q 0 = 0 ∧ (∀ z ∈ K, q.Q z ≤ A) ∧
      ∀ z, q.Q z ≤ C → z ∈ regionOfAttraction f ∧ f z = p.field z ∧
        ∀ t ≥ T, ‖p.run z t‖ ≤ ε := by
  obtain ⟨U, hu, B, hB, localK⟩ := uniformAttraction hf h hk hs he
  obtain ⟨V, hv, M, _, localB⟩ := uniformAttraction hf h (isCompact_closedBall _ _) hb he
  let A := Real.exp U * B
  refine ⟨A, mul_nonneg (Real.exp_pos _).le hB, fun C _ => ?_⟩
  obtain ⟨s, hs0, hs⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (C / ε)))).exists
  let R := max (max B M) (C + ε)
  have bR : B ≤ R := (le_max_left B M).trans (le_max_left ..)
  have mR : M ≤ R := (le_max_right B M).trans (le_max_left ..)
  obtain ⟨p⟩ := mkFlow hf R
  obtain ⟨q⟩ := mkEnvelope p ε (add_nonneg hs0 hv)
  have eqn {z : E} {x : ℝ → E} (hx : IsForwardSolutionOn f z (Ici 0) x)
      (bd : ∀ t ≥ 0, ‖x t‖ ≤ R) (t : ℝ) (ht : 0 ≤ t) : p.run z t = x t :=
    p.eq (restrictSol hx Icc_subset_Ici_self) (fun u hu => bd u hu.1) (right_mem_Icc.mpr ht)
  refine ⟨R, s + V, p, q, ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨t, ht, hm⟩ := q.attain 0
    have hx : IsForwardSolutionOn f 0 (Ici 0) (fun _ => 0) :=
      ⟨rfl, fun _ _ => by rw [h.equilibrium]; exact hasDerivWithinAt_const _ _ _⟩
    rw [hm, eqn hx (fun _ _ => by simpa using hB.trans bR) t ht.1]
    simp [cost, he.le]
  · intro z hz
    obtain ⟨x, hx, bd, tail⟩ := localK z hz
    obtain ⟨t, ht, hm⟩ := q.attain z
    rw [hm, eqn hx (fun u hu => (bd u hu).trans bR) t ht.1]
    rcases le_total t U with hle | hle
    · exact mul_le_mul (Real.exp_le_exp.mpr hle) ((cost_le he _).trans (bd t ht.1))
        (le_max_right ..) (Real.exp_pos _).le
    · rw [cost, max_eq_right (sub_nonpos.mpr (tail t hle).le), mul_zero]
      exact mul_nonneg (Real.exp_pos _).le hB
  · have hst : s ∈ Icc 0 (s + V) := ⟨hs0, le_add_of_nonneg_right hv⟩
    have bd (t) (ht : t ∈ Icc 0 (s + V)) : ‖p.run z t‖ ≤ R :=
      (q.norm_le hz ht).trans (le_max_right ..)
    have near : p.run z s ∈ closedBall (0 : E) (2 * ε) := by
      have hcost := (mul_lt_mul_iff_right₀ (Real.exp_pos s)).mp
        ((q.bound z s hst).trans_lt (hz.trans_lt ((div_lt_iff₀ he).mp hs)))
      have hlt := (le_max_left (‖p.run z s‖ - ε) 0).trans_lt hcost
      rw [mem_closedBall, dist_zero_right]
      linarith
    have seg := p.matches (a := z) (S := Icc 0 s) Icc_subset_Ici_self
      (fun t ht => bd t ⟨ht.1, ht.2.trans hst.2⟩)
    have hR := bd 0 (left_mem_Icc.mpr q.time)
    rw [(p.sol z).1] at hR
    refine ⟨(basinSegment hf hs0 seg).mpr (hb near), p.agree _ hR, fun t ht => ?_⟩
    obtain ⟨x, hx, hbd, htail⟩ := localB _ near
    have hts : V ≤ t - s := by linarith
    have eq := eqn hx (fun u hu => (hbd u hu).trans mR) (t - s) (hv.trans hts)
    rw [p.add _ (hv.trans hts) hs0, sub_add_cancel] at eq
    rw [eq]
    exact (htail _ hts).le

open MeasureTheory
open scoped Convolution

/-- A single mollification respects every affine comparison that holds
throughout its support, including comparisons of translates. -/
private theorem average {Q : E → ℝ} (hc : Continuous Q) {r : ℝ} (hr : 0 < r) :
    ∃ H : E → ℝ, ContDiff ℝ 1 H ∧
      ∀ x v : E, ∀ a b c : ℝ,
        (∀ y ∈ ball x r, a * Q (y + v) ≤ b * Q y + c) →
          a * H (x + v) ≤ b * H x + c := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let w := φ.normed μ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let H := w ⋆[L, μ] Q
  have hi (x : E) : Integrable (fun u => w u * Q (x - u)) μ :=
    (φ.hasCompactSupport_normed.convolutionExists_left L φ.continuous_normed
      (hc.locallyIntegrable (μ := μ)) x).integrable
  have hw : Integrable w μ := φ.integrable_normed
  have hw1 : ∫ u, w u ∂μ = 1 := φ.integral_normed
  have hrep (x : E) : H x = ∫ u, w u * Q (x - u) ∂μ := rfl
  refine ⟨H, φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
    (hc.locallyIntegrable (μ := μ)), fun x v a b c h => ?_⟩
  have cmp := integral_mono ((hi (x + v)).const_mul a) (((hi x).const_mul b).add (hw.mul_const c))
    (fun u => by
      change a * (w u * Q (x + v - u)) ≤ b * (w u * Q (x - u)) + w u * c
      by_cases hu : w u = 0
      · simp [hu]
      have hs : u ∈ Function.support (φ.normed μ) := hu
      rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hs
      have hball : x - u ∈ ball x r := by
        rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
        exact hs
      rw [add_sub_right_comm, mul_left_comm a, mul_left_comm b, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h _ hball) (φ.nonneg_normed _))
  simp only [Pi.add_apply] at cmp
  rw [integral_add ((hi x).const_mul b) (hw.mul_const c), integral_const_mul,
    integral_const_mul, integral_mul_const, hw1, one_mul, ← hrep, ← hrep] at cmp
  exact cmp

section
omit [FiniteDimensional ℝ E]

private theorem slopeComparison {u v : ℝ → ℝ} {a b : ℝ} (du : HasDerivAt u a 0)
    (dv : HasDerivAt v b 0) (he : u 0 = v 0) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ≤ v t) :
    a ≤ b := by
  have lim {w : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt w d 0) :
      Tendsto (slope w 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hd.hasDerivWithinAt
  apply le_of_tendsto_of_tendsto (lim du) (lim dv)
  filter_upwards [h, self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field, slope_def_field, he]
  exact div_le_div_of_nonneg_right (by linarith only [ht])
    (sub_nonneg.mpr (show 0 < t from hp).le)

variable {R ε C : ℝ} {p : Flow f R}

/-- Straight-line displacement and displacement by the flow differ by
at most an arbitrarily small multiple of time on a sufficiently small ball. -/
private theorem straight (p : Flow f R) {d : ℝ} (hd : 0 < d) :
    ∃ r > 0, ∀ x : E, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x r,
      dist (y + t • p.field x) (p.run y t) ≤ d * t ∧
      ∀ s ∈ Icc 0 t, Real.exp s * ‖p.run y s‖ < ‖x‖ + 2 := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp p.lip.uniformContinuous d hd
  let e := min δ 1
  have he : 0 < e := by unfold e; positivity
  refine ⟨(e/2) / Real.exp (p.L * 1), by positivity, fun x => ?_⟩
  have hlim := ((p.sol x).2 0 self_mem_Ici).continuousWithinAt.tendsto
  rw [(p.sol x).1] at hlim
  have hsmall : ∀ᶠ s in 𝓝[≥] (0 : ℝ), dist (p.run x s) x < e/2 ∧
      Real.exp s * (‖x‖ + 1) < ‖x‖ + 2 ∧ s ≤ 1 := by
    have hlim' : ContinuousAt (fun s => Real.exp s * (‖x‖ + 1)) 0 := by fun_prop
    exact (hlim.eventually (ball_mem_nhds _ (half_pos he))).and
      (((hlim'.tendsto.eventually_lt_const (by simp)).filter_mono
        nhdsWithin_le_nhds).and (eventually_mem_set.mpr (Icc_mem_nhdsGE zero_lt_one)
          |>.mono fun _ h => h.2))
  obtain ⟨b, hb, hseg⟩ := nhdsGE_basis_Icc.eventually_iff.mp hsmall
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  intro y hy
  have near (s : ℝ) (hs : s ∈ Icc 0 t) : dist (p.run y s) x < e := by
    obtain ⟨hc, _, h1⟩ := hseg ⟨hs.1, hs.2.trans ht.2⟩
    apply (dist_triangle _ (p.run x s) _).trans_lt
    have h' := (p.est y x ⟨hs.1, h1⟩).trans_lt ((lt_div_iff₀' (Real.exp_pos _)).mp hy)
    exact (add_lt_add h' hc).trans_eq (add_halves e)
  constructor
  · have der (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivWithinAt (fun u => p.run y u - u • p.field x)
          (p.field (p.run y s) - p.field x) (Icc 0 t) s := by
      simpa using! (((p.sol y).2 _ hs.1).mono Icc_subset_Ici_self).fun_sub
        (((hasDerivAt_id' s).smul_const (p.field x)).hasDerivWithinAt)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' der (C := d) (fun s hs => by
      rw [← dist_eq_norm]
      exact (hu ((near s (Ico_subset_Icc_self hs)).trans_le (min_le_left ..))).le)
      t (right_mem_Icc.mpr ht.1.le)
    rw [dist_comm, dist_eq_norm, add_comm y, ← sub_sub]
    simpa [(p.sol y).1] using h
  · intro s hs
    exact (mul_le_mul_of_nonneg_left (norm_le_norm_add_const_of_dist_le
      ((near s hs).le.trans (min_le_right ..))) (Real.exp_pos s).le).trans_lt
      (hseg ⟨hs.1, hs.2.trans ht.2⟩).2.1

end

private theorem smoothEnvelope {R ε C η : ℝ} {p : Flow f R}
    (q : Envelope p ε T) (he : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1)
    (tail : ∀ z, q.Q z ≤ C → ∀ t ≥ T, ‖p.run z t‖ ≤ ε) :
    ∃ H : E → ℝ, ContDiff ℝ 1 H ∧ (∀ x, 0 ≤ H x ∧
      q.Q x - η ≤ H x ∧ H x ≤ q.Q x + η) ∧
      ∀ x, H x + 2 ≤ C →
        fderiv ℝ H x (p.field x) ≤ -H x + η ∧
        (‖x‖ + 5 ≤ H x → -H x - η ≤ fderiv ℝ H x (p.field x)) := by
  obtain ⟨L, hl⟩ := q.lip
  let d := η / (L + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r, hr, hstraight⟩ := straight p hd
  obtain ⟨s, hs, hu⟩ := Metric.uniformContinuous_iff.mp hl.uniformContinuous η hη
  obtain ⟨H, hH, cmp⟩ := average hl.continuous (lt_min hr hs)
  have close (x) : 0 ≤ H x ∧ q.Q x - η ≤ H x ∧ H x ≤ q.Q x + η := by
    have h (y) (hy : y ∈ ball x (min r s)) : |q.Q y - q.Q x| < η :=
      by rw [← Real.dist_eq]; exact hu (lt_min_iff.mp (mem_ball.mp hy)).2
    refine ⟨?_, ?_, ?_⟩
    · simpa using cmp x 0 0 1 0 (fun y _ => by simpa using q.nn y)
    · have h' := cmp x 0 0 1 (-(q.Q x - η)) (fun y hy => by
        linarith [(abs_lt.mp (h y hy)).1])
      linarith only [h']
    · simpa using cmp x 0 1 0 (q.Q x + η) (fun y hy => by
        simp only [add_zero]
        linarith [(abs_lt.mp (h y hy)).2])
  refine ⟨H, hH, close, fun x hx => ?_⟩
  let u (t : ℝ) := H (x + t • p.field x)
  let v (t : ℝ) := Real.exp (-t) * H x
  have du : HasDerivAt u (fderiv ℝ H x (p.field x)) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).smul_const (p.field x)).const_add x)
    simpa [u, Function.comp_def] using
      ((hH.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 h)
  have dv : HasDerivAt v (-H x) 0 := by
    simpa [v] using (((hasDerivAt_id' (0 : ℝ)).neg.exp).mul_const (H x))
  have dη := (hasDerivAt_id' (0 : ℝ)).const_mul η
  have est : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x (min r s),
      q.Q (y + t • p.field x) ≤ Real.exp (-t) * q.Q y + η * t ∧
      (‖x‖ + 5 ≤ H x → Real.exp (-t) * q.Q y ≤ q.Q (y + t • p.field x) + η * t) := by
    filter_upwards [hstraight x, self_mem_nhdsWithin] with t ht ht0
    intro y hy
    have ht' : 0 ≤ t := (show 0 < t from ht0).le
    obtain ⟨hdist, hsmall⟩ := ht y (mem_ball.mpr (lt_min_iff.mp (mem_ball.mp hy)).1)
    have hdiff : |q.Q y - q.Q x| < η := by
      rw [← Real.dist_eq]
      exact hu (lt_min_iff.mp (mem_ball.mp hy)).2
    have hq : q.Q y ≤ C := by linarith [(abs_lt.mp hdiff).2, (close x).2.1]
    have e : |q.Q (y + t • p.field x) - q.Q (p.run y t)| ≤ η * t := by
      rw [← Real.dist_eq]
      apply (hl.dist_le_mul _ _).trans
      apply (mul_le_mul_of_nonneg_left hdist L.coe_nonneg).trans
      rw [← mul_assoc]
      have heq : ((L : ℝ) + 1) * d = η := mul_div_cancel₀ _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq heq) ht'
    constructor
    · linarith only [(abs_le.mp e).2, q.upper ht' (tail y hq)]
    · intro hlarge
      have low : ‖x‖ + 2 ≤ q.Q y := by linarith [(close x).2.2, (abs_lt.mp hdiff).1]
      have h := q.lower he ht' (z := y) (fun u hu => (hsmall u hu).trans_le low)
      linarith only [(abs_le.mp e).1, h]
  constructor
  · apply slopeComparison du (by simpa only [mul_one] using! dv.fun_add dη :
      HasDerivAt (fun t => v t + η * t) (-H x + η) 0) (by simp [u, v])
    filter_upwards [est] with t ht
    simpa [u, v] using cmp x (t • p.field x) 1 (Real.exp (-t)) (η*t)
      (fun y hy => by simpa using (ht y hy).1)
  · intro hlarge
    apply slopeComparison (by simpa only [mul_one] using! dv.fun_sub dη :
      HasDerivAt (fun t => v t - η * t) (-H x - η) 0) du (by simp [u, v])
    filter_upwards [est] with t ht
    have h := cmp x (t • p.field x) (-1) (-Real.exp (-t)) (η*t)
      (fun y hy => by linarith only [(ht y hy).2 hlarge])
    unfold u v
    linarith only [h]

/-! ### Smooth steps
The primitive of a triangular pulse has derivative in `[0,1]`, positive
precisely on the open transition interval. -/

private def pulse (t : ℝ) := max 0 (min t (1 - t))
private def step (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, pulse s

private theorem step_der (t : ℝ) : HasDerivAt step (pulse t) t := by
  have hc : Continuous pulse := by unfold pulse; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem step_smooth : ContDiff ℝ 1 step := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (step_der t).differentiableAt, ?_⟩
  rw [show deriv step = pulse from funext fun t => (step_der t).deriv]
  unfold pulse
  fun_prop

private theorem pulse_pos {t : ℝ} : 0 < pulse t ↔ 0 < t ∧ t < 1 := by
  simp [pulse, lt_min_iff]

private theorem step_zero {t : ℝ} (ht : t ≤ 0) : step t = 0 := by
  have hz : step 0 = 0 := by simp [step]
  rcases ht.eq_or_lt with rfl | he
  · exact hz
  obtain ⟨u, hu, hm⟩ := exists_deriv_eq_slope step he step_smooth.continuous.continuousOn
    (step_smooth.differentiable one_ne_zero).differentiableOn
  rw [(step_der _).deriv, pulse, max_eq_left ((min_le_left _ _).trans hu.2.le), hz] at hm
  exact by linarith [(div_eq_iff (sub_ne_zero.mpr he.ne')).mp hm.symm]

private theorem step_one {t : ℝ} (ht : 1 ≤ t) : step t = step 1 := by
  rcases ht.eq_or_lt with rfl | he
  · rfl
  obtain ⟨u, hu, hm⟩ := exists_deriv_eq_slope step he step_smooth.continuous.continuousOn
    (step_smooth.differentiable one_ne_zero).differentiableOn
  rw [(step_der _).deriv, pulse, max_eq_left ((min_le_right _ _).trans
    (sub_nonpos.mpr hu.1.le))] at hm
  linarith [(div_eq_iff (sub_ne_zero.mpr he.ne')).mp hm.symm]

private theorem step_mono : Monotone step :=
  monotone_of_deriv_nonneg (step_smooth.differentiable one_ne_zero)
    (fun t => by rw [(step_der t).deriv]; exact le_max_left ..)

private theorem step_nn (t : ℝ) : 0 ≤ step t := by
  rcases le_total t 0 with ht | ht
  · exact (step_zero ht).ge
  · exact (step_zero le_rfl).ge.trans (step_mono ht)

private theorem step_pos : 0 < step 1 := by
  obtain ⟨u, hu, hm⟩ := exists_deriv_eq_slope step zero_lt_one step_smooth.continuous.continuousOn
    (step_smooth.differentiable one_ne_zero).differentiableOn
  simpa [(step_der u).deriv, step_zero le_rfl] using
    ((pulse_pos.mpr hu).trans_eq ((step_der u).deriv.symm.trans hm))

section
omit [FiniteDimensional ℝ E]

private def ramp (H : E → ℝ) (a w : ℝ) (x : E) :=
  step (w * (Real.log (1 + H x) - a))

private theorem ramp_smooth {H : E → ℝ} (hc : ContDiff ℝ 1 H)
    (hn : ∀ x, 0 ≤ H x) (a w : ℝ) : ContDiff ℝ 1 (ramp H a w) := by
  exact step_smooth.comp (contDiff_const.mul
    (((contDiff_const.add hc).log (fun x => (add_pos_of_pos_of_nonneg zero_lt_one
      (hn x)).ne')).sub contDiff_const))

private theorem ramp_der {H : E → ℝ} (hc : ContDiff ℝ 1 H)
    (hn : ∀ x, 0 ≤ H x) (a w : ℝ) (x v : E) :
    fderiv ℝ (ramp H a w) x v =
      pulse (w * (Real.log (1 + H x) - a)) * (w * (fderiv ℝ H x v / (1 + H x))) := by
  have d := (((hc.differentiable one_ne_zero x).hasFDerivAt.const_add (1 : ℝ)).log
    (show 1 + H x ≠ 0 from (add_pos_of_pos_of_nonneg zero_lt_one (hn x)).ne'))
  have hd := (d.sub_const a).const_smul w
  have eqn : fderiv ℝ (ramp H a w) x = _ := ((step_der _).comp_hasFDerivAt x hd).fderiv
  rw [eqn]
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end

/-- Inner steps supply strict descent on prescribed compact annuli. Outer
steps supply properness and have a small Lie derivative even close to the
finite boundary. Both are cut from the same smoothed envelope. -/
private theorem twoSteps (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ regionOfAttraction f)
    (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ P U : E → ℝ, ContDiff ℝ 1 P ∧ ContDiff ℝ 1 U ∧ P 0 = 0 ∧ U 0 = 0 ∧
      (∀ x, 0 ≤ P x ∧ 0 ≤ U x ∧ fderiv ℝ P x (f x) ≤ 0 ∧ fderiv ℝ U x (f x) ≤ 0) ∧
      (∀ x ∈ K, w ≤ ‖x‖ → fderiv ℝ P x (f x) < 0) ∧
      (∀ x ∈ K, U x = 0 ∧ fderiv ℝ U x = 0) ∧
      (∀ x, ‖x‖ ≤ n → -w ≤ fderiv ℝ U x (f x)) ∧
      ∃ M, IsCompact M ∧ M ⊆ regionOfAttraction f ∧ ∀ x ∉ M, U x = step 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h.attracts
  let η := min (min r w) 1 / 8
  have hη : 0 < η := by unfold η; positivity
  have hm : 8 * η ≤ min (min r w) 1 := by unfold η; linarith
  have hη' : η ≤ 1 := by linarith [hm.trans (min_le_right ..)]
  have hηw : 8 * η ≤ w := hm.trans ((min_le_left ..).trans (min_le_right ..))
  have hsub : closedBall (0 : E) (2 * η) ⊆ regionOfAttraction f := by
    apply Subset.trans (closedBall_subset_ball ?_) hball
    linarith [hm.trans ((min_le_left ..).trans (min_le_left ..))]
  obtain ⟨A, hA, make⟩ := envelopes hf h hk hs hη hsub
  let a := Real.log (1 + η)
  let b := A + n + 10
  let B := b + 1 + w⁻¹
  let C := Real.exp B + 2
  have hb : 0 < b := by unfold b; positivity
  have hn : (n : ℝ) + 6 ≤ b := by unfold b; linarith
  have hab : A + 1 < b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hab' : a ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + η by positivity)
    unfold a
    linarith
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  have hbB : b + 1 ≤ B := le_add_of_nonneg_right (inv_nonneg.mpr hw.le)
  have hC : A ≤ C := by unfold C; linarith [Real.add_one_le_exp B]
  obtain ⟨R, T, p, q, q0, qK, good⟩ := make C hC
  obtain ⟨H, hc, hclose, hd⟩ := smoothEnvelope q hη hη hη'
    (fun x hx => (good x hx).2.2)
  let u (x : E) := Real.log (1 + H x)
  have nn (x : E) := (hclose x).1
  have hp (x : E) : 0 < 1 + H x := by linarith [nn x]
  have hsmall (x) (hx : x ∈ K) : u x < b := by
    have l := Real.log_le_sub_one_of_pos (hp x)
    unfold u
    linarith [(hclose x).2.2, qK x hx]
  have hstart : u 0 ≤ a := Real.log_le_log (hp 0) (by linarith [(hclose 0).2.2])
  have active (x) (hax : a < u x) (hbx : u x ≤ B) :
      fderiv ℝ H x (f x) < 0 ∧
      (‖x‖ + 5 ≤ H x → -1 ≤ fderiv ℝ H x (f x) / (1 + H x)) := by
    have hh : 1 + η < 1 + H x :=
      (Real.log_lt_log_iff (by positivity) (hp x)).mp hax
    have hm : 1 + H x ≤ Real.exp B := (Real.log_le_iff_le_exp (hp x)).mp hbx
    have hq : q.Q x ≤ C := by unfold C; linarith [(hclose x).2.1]
    have hg := hd x (by unfold C; linarith)
    rw [(good x hq).2.1]
    exact ⟨by linarith [hg.1], fun hlarge =>
      (le_div_iff₀ (hp x)).mpr (by linarith [hg.2 hlarge])⟩
  let P := ramp H a b⁻¹
  let U := ramp H b w
  have hP := ramp_smooth hc nn a b⁻¹
  have hU := ramp_smooth hc nn b w
  have pin (x) (ht : 0 < pulse (b⁻¹ * (u x - a))) : a < u x ∧ u x ≤ B := by
    obtain ⟨h1, h2⟩ := pulse_pos.mp ht
    rw [inv_mul_lt_iff₀ hb, mul_one] at h2
    exact ⟨sub_pos.mp (pos_of_mul_pos_right h1 (inv_nonneg.mpr hb.le)), by linarith⟩
  have pout (x) (ht : 0 < pulse (w * (u x - b))) : b < u x ∧ u x ≤ B := by
    obtain ⟨h1, h2⟩ := pulse_pos.mp ht
    have h' := (lt_div_iff₀' hw).mpr h2
    rw [one_div] at h'
    exact ⟨sub_pos.mp (pos_of_mul_pos_right h1 hw.le), by unfold B; linarith⟩
  have ho (x) (ht : 0 < pulse (w * (u x - b))) :
      fderiv ℝ H x (f x) < 0 ∧ (‖x‖ + 5 ≤ H x → -1 ≤ fderiv ℝ H x (f x) / (1 + H x)) := by
    obtain ⟨h1, h2⟩ := pout x ht
    exact active x (by linarith) h2
  have zeroU (x) (hux : u x < b) : U x = 0 ∧ fderiv ℝ U x = 0 := by
    have ev : U =ᶠ[𝓝 x] fun _ => 0 := by
      have hco : Continuous u := (continuous_const.add hc.continuous).log (fun x => (hp x).ne')
      filter_upwards [hco.continuousAt.eventually_lt_const hux] with y hy
      exact step_zero (mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr hy.le))
    exact ⟨ev.eq_of_nhds, by rw [ev.fderiv_eq]; simp⟩
  refine ⟨P, U, hP, hU, step_zero (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hb.le) (sub_nonpos.mpr hstart)), (zeroU 0 (by linarith)).1,
    fun x => ⟨step_nn _, step_nn _, ?_, ?_⟩, ?_, fun x hx => zeroU x (hsmall x hx), ?_, ?_⟩
  · rw [show P = ramp H a b⁻¹ from rfl, ramp_der hc nn]
    rcases (show 0 ≤ pulse (b⁻¹ * (u x - a)) from le_max_left ..).eq_or_lt with e | e
    · rw [← e, zero_mul]
    · have hn := (active x (pin x e).1 (pin x e).2).1
      exact (mul_neg_of_pos_of_neg e (mul_neg_of_pos_of_neg (inv_pos.mpr hb)
        (div_neg_of_neg_of_pos hn (hp x)))).le
  · rw [show U = ramp H b w from rfl, ramp_der hc nn]
    rcases (show 0 ≤ pulse (w * (u x - b)) from le_max_left ..).eq_or_lt with e | e
    · rw [← e, zero_mul]
    · exact (mul_neg_of_pos_of_neg e (mul_neg_of_pos_of_neg hw
        (div_neg_of_neg_of_pos (ho x e).1 (hp x)))).le
  · intro x hx hl
    have hax : a < u x := by
      apply Real.log_lt_log (by positivity)
      have hq : ‖x‖ - η ≤ q.Q x := (le_max_left ..).trans (q.start x)
      linarith [(hclose x).2.1]
    have hpos : 0 < pulse (b⁻¹ * (u x - a)) := by
      rw [pulse_pos, inv_mul_lt_iff₀ hb, mul_one]
      exact ⟨mul_pos (inv_pos.mpr hb) (sub_pos.mpr hax), by linarith [hsmall x hx]⟩
    rw [show P = ramp H a b⁻¹ from rfl, ramp_der hc nn]
    exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg (inv_pos.mpr hb)
      (div_neg_of_neg_of_pos (active x hax (by linarith [hsmall x hx])).1 (hp x)))
  · intro x hx
    rw [show U = ramp H b w from rfl, ramp_der hc nn]
    rcases (show 0 ≤ pulse (w * (u x - b)) from le_max_left ..).eq_or_lt with e | e
    · rw [← e, zero_mul]; exact neg_nonpos.mpr hw.le
    · have hlarge : ‖x‖ + 5 ≤ H x := by
        have h := Real.log_le_sub_one_of_pos (hp x)
        change u x ≤ _ at h
        linarith [(pout x e).1]
      have hle : pulse (w * (u x - b)) ≤ 1 :=
        max_le zero_le_one ((min_le_left ..).trans (pulse_pos.mp e).2.le)
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((ho x e).2 hlarge) hw.le) e.le
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hle hw.le]) hh
  · let M := {x | H x ≤ Real.exp B}
    have hq (x) (hx : x ∈ M) : q.Q x ≤ C := by
      change H x ≤ Real.exp B at hx
      unfold C
      linarith [(hclose x).2.1]
    have hmk : IsCompact M := isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_le hc.continuous continuous_const, isBounded_iff_forall_norm_le.mpr
        ⟨C + η, fun x hx => sub_le_iff_le_add.mp
          ((le_max_left ..).trans ((q.start x).trans (hq x hx)))⟩⟩
    refine ⟨M, hmk, fun x hx => (good x (hq x hx)).1, fun x hx => step_one ?_⟩
    have hh : Real.exp B < H x := lt_of_not_ge hx
    have hux : B < u x := (Real.lt_log_iff_exp_lt (hp x)).mpr (by linarith)
    rw [← div_le_iff₀' hw, one_div]
    unfold B at hux
    linarith

/-! ### A proper series

On successively larger compact subsets the outer step is flat. Scale the
inner step to make both its value and its full differential summably small
there. On ambient balls we need only a summable bound for the Lie derivative.
-/

private def weight (n : ℕ) : ℝ := (1/2 : ℝ) ^ n
private theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
private theorem weight_sum : Summable weight :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private structure Layer (f : E → E) (K : Set E) (n : ℕ) (W : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 W
  zero : W 0 = 0
  nn : ∀ x, 0 ≤ W x
  dec : ∀ x, fderiv ℝ W x (f x) ≤ 0
  strict : ∀ x ∈ K, weight n ≤ ‖x‖ → fderiv ℝ W x (f x) < 0
  small : ∀ x ∈ K, ‖W x‖ ≤ weight n ∧ ‖fderiv ℝ W x‖ ≤ weight n
  rate : ∀ x, ‖x‖ ≤ n → ‖fderiv ℝ W x (f x)‖ ≤ weight n + weight n
  outside : ∃ M, IsCompact M ∧ M ⊆ regionOfAttraction f ∧ ∀ x ∉ M, step 1 ≤ W x

private theorem layer (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ regionOfAttraction f)
    (n : ℕ) : ∃ W, Layer f K n W := by
  obtain ⟨P, U, hP, hU, p0, u0, prop, hstrict, hflat, hrate, M, hM, hsub, hout⟩ :=
    twoSteps hf h hk hs n (weight_pos n)
  have cd := hP.continuous_fderiv one_ne_zero
  obtain ⟨B, hb⟩ := (hk.union (isCompact_closedBall (0 : E) n)).exists_bound_of_continuousOn
    ((hP.continuous.norm.add cd.norm).add (cd.clm_apply hf.continuous).norm).continuousOn
  let α := weight n / (|B| + 1)
  have ha : 0 < α := div_pos (weight_pos _) (by positivity)
  have small (x) (hx : x ∈ K ∪ closedBall (0 : E) n) :
      α * ‖P x‖ ≤ weight n ∧ α * ‖fderiv ℝ P x‖ ≤ weight n ∧
      α * ‖fderiv ℝ P x (f x)‖ ≤ weight n := by
    have bd : ‖P x‖ + ‖fderiv ℝ P x‖ + ‖fderiv ℝ P x (f x)‖ ≤ |B| :=
      (le_abs_self _).trans ((hb x hx).trans (le_abs_self _))
    have hα : α * (|B| + 1) = weight n := div_mul_cancel₀ _ (by positivity)
    have aux {s : ℝ} (h : s ≤ |B| + 1) := (mul_le_mul_of_nonneg_left h ha.le).trans_eq hα
    have h1 := norm_nonneg (P x)
    have h2 := norm_nonneg (fderiv ℝ P x)
    have h3 := norm_nonneg (fderiv ℝ P x (f x))
    exact ⟨aux (by linarith), aux (by linarith), aux (by linarith)⟩
  let W (x : E) := α • P x + U x
  have d (x) : fderiv ℝ W x = α • fderiv ℝ P x + fderiv ℝ U x :=
    (((hP.differentiable one_ne_zero x).hasFDerivAt.const_smul α).fun_add
      (hU.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have d' (x) : fderiv ℝ W x (f x) = α * fderiv ℝ P x (f x) + fderiv ℝ U x (f x) := by
    rw [d]; rfl
  have dec (x) : fderiv ℝ W x (f x) ≤ 0 := by
    rw [d']
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (prop x).2.2.1) (prop x).2.2.2
  refine ⟨W, (hP.const_smul α).add hU, by simp [W, p0, u0],
    fun x => add_nonneg (mul_nonneg ha.le (prop x).1) (prop x).2.1, dec,
    fun x hx hx' => ?_, fun x hx => ?_, fun x hx => ?_, M, hM, hsub, fun x hx => ?_⟩
  · rw [d']
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha (hstrict x hx hx')) (prop x).2.2.2
  · have h := small x (Or.inl hx)
    simp only [W, d x, (hflat x hx).1, (hflat x hx).2, add_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    exact ⟨h.1, h.2.1⟩
  · have h := (small x (Or.inr (by rwa [mem_closedBall, dist_zero_right]))).2.2
    rw [Real.norm_eq_abs, abs_of_nonpos (prop x).2.2.1] at h
    rw [Real.norm_eq_abs, abs_of_nonpos (dec x), d']
    linarith only [h, hrate x hx]
  · unfold W
    rw [hout x hx]
    exact le_add_of_nonneg_left (mul_nonneg ha.le (prop x).1)

private theorem exhaustion (hD : IsOpen D) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ D) ∧
      Monotone K ∧ ∀ x ∈ D, ∃ n, K n ∈ 𝓝 x := by
  let _ := hD.locallyCompactSpace
  let L := CompactExhaustion.choice D
  refine ⟨fun n => Subtype.val '' L n,
    fun n => (L.isCompact n).image continuous_subtype_val,
    fun n _ ⟨x, _, he⟩ => he ▸ x.property, fun _ _ h => image_mono (L.subset h),
    fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := L.exists_mem_nhds ⟨x, hx⟩
  exact ⟨n, hD.isOpenMap_subtype_val.image_mem_nhds hn⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem majorant {F : Type*} [NormedAddCommGroup F] {g : ℕ → E → F} {u : ℕ → ℝ}
    (hc : ∀ n, Continuous (g n)) (hk : IsCompact D) (hu : Summable u)
    (h : ∀ᶠ n in atTop, ∀ x ∈ D, ‖g n x‖ ≤ u n) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n, ∀ x ∈ D, ‖g n x‖ ≤ b n := by
  obtain ⟨k, hk'⟩ := eventually_atTop.1 h
  choose B hb using fun n => hk.exists_bound_of_continuousOn (hc n).continuousOn
  refine ⟨fun n => if k ≤ n then u n else B n, hu.congr_atTop ?_, fun n x hx => ?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact (ite_eq_left hn).symm
  · change ‖g n x‖ ≤ if k ≤ n then u n else B n
    split
    · exact hk' _ ‹_› _ hx
    · exact hb _ _ hx

section Series

variable {K : ℕ → Set E} {W : ℕ → E → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem sum_deriv (hc : ∀ n, IsCompact (K n)) (hm : Monotone K)
    (l : ∀ n, Layer f (K n) n (W n)) {x : E} {k : ℕ} (hx : K k ∈ 𝓝 x) :
    Summable (fun n => W n x) ∧ Summable (fun n => fderiv ℝ (W n) x) ∧
    HasFDerivAt (fun y => ∑' n, W n y) (∑' n, fderiv ℝ (W n) x) x ∧
    ContinuousAt (fun y => ∑' n, fderiv ℝ (W n) y) x := by
  obtain ⟨b, hb, hbd⟩ := majorant (fun n => (l n).smooth.continuous_fderiv one_ne_zero)
    (hc k) weight_sum ((eventually_ge_atTop k).mono fun n hn y hy =>
      ((l n).small y (hm hn hy)).2)
  obtain ⟨c, hc', hcd⟩ := majorant (fun n => (l n).smooth.continuous)
    (hc k) weight_sum ((eventually_ge_atTop k).mono fun n hn y hy =>
      ((l n).small y (hm hn hy)).1)
  have val : Summable (fun n => W n x) :=
    hc'.of_norm_bounded (fun n => hcd n _ (mem_of_mem_nhds hx))
  refine ⟨val, hb.of_norm_bounded (fun n => hbd n _ (mem_of_mem_nhds hx)), ?_,
    (continuousOn_tsum (fun n => ((l n).smooth.continuous_fderiv one_ne_zero).continuousOn)
      hb hbd).continuousAt hx⟩
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hx
  exact hasFDerivAt_tsum_of_isPreconnected hb isOpen_ball (convex_ball x r).isPreconnected
    (fun n y _ => ((l n).smooth.differentiable one_ne_zero y).hasFDerivAt)
    (fun n y hy => hbd n y (hs hy)) (mem_ball_self hr) val (mem_ball_self hr)

private theorem rate_series (hf : LocallyLipschitz f)
    (l : ∀ n, Layer f (K n) n (W n)) :
    Continuous (fun x => ∑' n, fderiv ℝ (W n) x (f x)) ∧
    ∀ x, Summable (fun n => fderiv ℝ (W n) x (f x)) := by
  have hcd (n : ℕ) := ((l n).smooth.continuous_fderiv one_ne_zero).clm_apply hf.continuous
  have both (x : E) :
      ContinuousAt (fun y => ∑' n, fderiv ℝ (W n) y (f y)) x ∧
      Summable (fun n => fderiv ℝ (W n) x (f x)) := by
    let R := ‖x‖ + 1
    have hn : closedBall (0 : E) R ∈ 𝓝 x :=
      closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_zero_right]; unfold R; linarith)
    obtain ⟨b, hb, hbd⟩ := majorant hcd (isCompact_closedBall (0 : E) R)
      (weight_sum.add weight_sum) ((tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop R)).mono fun n hn y hy => (l n).rate y (by
          rw [mem_closedBall, dist_zero_right] at hy
          exact hy.trans hn))
    exact ⟨(continuousOn_tsum (fun n => (hcd n).continuousOn) hb hbd).continuousAt hn,
      hb.of_norm_bounded (fun n => hbd n _ (mem_of_mem_nhds hn))⟩
  exact ⟨continuous_iff_continuousAt.mpr (fun x => (both x).1), fun x => (both x).2⟩

omit [FiniteDimensional ℝ E] in
private theorem proper_series (l : ∀ n, Layer f (K n) n (W n))
    {F : Filter E} (ha : ∀ᶠ x in F, Summable (fun n => W n x))
    (hesc : ∀ M, IsCompact M → M ⊆ regionOfAttraction f → ∀ᶠ x in F, x ∉ M) :
    Tendsto (fun x => ∑' n, W n x) F atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  obtain ⟨m, hm⟩ := exists_nat_gt (r / step 1)
  have hfar : ∀ᶠ x in F, ∀ n ∈ Finset.range m, step 1 ≤ W n x := by
    apply (eventually_all_finset _).mpr
    intro n _
    obtain ⟨M, hM, hs, h⟩ := (l n).outside
    exact (hesc M hM hs).mono h
  filter_upwards [ha, hfar] with x hx h
  calc
    r ≤ m * step 1 := ((div_lt_iff₀ step_pos).mp hm).le
    _ = ∑ _i ∈ Finset.range m, step 1 := by simp
    _ ≤ ∑ i ∈ Finset.range m, W i x := Finset.sum_le_sum h
    _ ≤ ∑' i, W i x := hx.sum_le_tsum _ (fun i _ => (l i).nn x)

end Series

end Zubov

/-- A proper strict converse Lyapunov function. Its Lie derivative on the
basin has a continuous extension to the whole space. -/
theorem exists_proper_strict_lyapunov (hf : LocallyLipschitz f)
    (h : AsymptoticallyStableOrigin f) :
    ∃ W d : E → ℝ, ContDiffOn ℝ 1 W (regionOfAttraction f) ∧ W 0 = 0 ∧
      Continuous d ∧ d 0 = 0 ∧
      (∀ x ∈ regionOfAttraction f, fderiv ℝ W x (f x) = d x) ∧
      (∀ x ∈ regionOfAttraction f, x ≠ 0 → 0 < W x ∧ d x < 0) ∧
      (∀ y ∈ frontier (regionOfAttraction f),
        Tendsto W (𝓝[regionOfAttraction f] y) atTop) ∧
      Tendsto W (cocompact E ⊓ 𝓟 (regionOfAttraction f)) atTop := by
  have ho := isOpen_regionOfAttraction hf h
  obtain ⟨K, hc, hs, hm, cover⟩ := exhaustion ho
  choose g hg using fun n => layer hf h (hc n) (hs n) n
  let W (x : E) := ∑' n, g n x
  let D (x : E) := ∑' n, fderiv ℝ (g n) x
  let d (x : E) := ∑' n, fderiv ℝ (g n) x (f x)
  have reg (x) (hx : x ∈ regionOfAttraction f) :
      Summable (fun n => g n x) ∧ Summable (fun n => fderiv ℝ (g n) x) ∧
      HasFDerivAt W (D x) x ∧ ContinuousAt D x := by
    obtain ⟨k, hk⟩ := cover x hx
    exact sum_deriv hc hm hg hk
  have smooth : ContDiffOn ℝ 1 W (regionOfAttraction f) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (reg x hx).2.2.1.differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    exact (show ContinuousOn D (regionOfAttraction f) from fun x hx =>
      (reg x hx).2.2.2.continuousWithinAt).congr (fun x hx => (reg x hx).2.2.1.fderiv)
  have eqn (x) (hx : x ∈ regionOfAttraction f) : fderiv ℝ W x (f x) = d x := by
    rw [(reg x hx).2.2.1.fderiv]
    exact (ContinuousLinearMap.apply ℝ ℝ (f x)).map_tsum (reg x hx).2.1
  obtain ⟨hd, hsum⟩ := rate_series hf hg
  refine ⟨W, d, smooth, by simp [W, fun n => (hg n).zero], hd, by simp [d, h.equilibrium],
    eqn, fun x hx hn => ?_, fun y hy => ?_, ?_⟩
  · have hneg : d x < 0 := by
      obtain ⟨k, hk⟩ := cover x hx
      have hw : Tendsto weight atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨n, hnk, hnw⟩ := ((eventually_ge_atTop k).and
        (hw.eventually_lt_const (norm_pos_iff.mpr hn))).exists
      have hlt := (hg n).strict x (hm hnk (mem_of_mem_nhds hk)) hnw.le
      have hle : (fun i => fderiv ℝ (g i) x (f x)) ≤ (fun _ => (0 : ℝ)) :=
        fun i => (hg i).dec x
      simpa [d] using (hsum x).tsum_lt_tsum hle hlt (summable_zero)
    refine ⟨lt_of_not_ge fun hx' => ?_, hneg⟩
    have hmin : IsLocalMin W x := Eventually.of_forall fun y =>
      hx'.trans (tsum_nonneg fun i => (hg i).nn y)
    rw [← eqn x hx, hmin.fderiv_eq_zero] at hneg
    exact (lt_irrefl 0) hneg
  · apply proper_series hg (eventually_mem_nhdsWithin.mono fun x hx => (reg x hx).1)
    intro M hM hsub
    have hn : y ∉ M := fun h' => hy.2 (ho.interior_eq.symm ▸ hsub h')
    exact mem_nhdsWithin_of_mem_nhds (hM.isClosed.isOpen_compl.mem_nhds hn)
  · apply proper_series hg (eventually_inf_principal.mpr (Eventually.of_forall
      (fun x hx => (reg x hx).1)))
    exact fun _ hM _ => mem_inf_of_left hM.compl_mem_cocompact

/-- The proper converse function gives a classical solution of Zubov's
equation by the change of variable `V = 1 - exp (-W)`. -/
theorem exists_zubovPair (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f) :
    ∃ V g : E → ℝ, IsZubovPair f (regionOfAttraction f) V g := by
  obtain ⟨W, d, hW, hw, hd, hd0, eqn, pos, bd, inf⟩ := exists_proper_strict_lyapunov hf h
  let V (x : E) := 1 - Real.exp (-W x)
  have lim {F : Filter E} (ht : Tendsto W F atTop) : Tendsto V F (𝓝 1) := by
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    simpa [V, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  refine ⟨V, -d, contDiffOn_const.sub hW.neg.exp, by simp [V, hw], fun x hx hn => ?_,
    hd.neg, by simp [hd0], fun x hx hn => neg_pos.mpr (pos x hx hn).2,
    fun x hx => ?_, fun y hy => lim (bd y hy), lim inf⟩
  · exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pos x hx hn).1)),
      sub_lt_self _ (Real.exp_pos _)⟩
  · have hw' := ((hW.differentiableOn one_ne_zero x hx).differentiableAt
      ((isOpen_regionOfAttraction hf h).mem_nhds hx)).hasFDerivAt
    have hv : fderiv ℝ V x = _ := (hw'.neg.exp.const_sub 1).fderiv
    rw [hv]
    simp only [V, Pi.neg_apply, neg_neg, sub_sub_cancel, smul_apply, smul_eq_mul,
      neg_apply, eqn x hx]
    ring

/-- **Zubov's theorem** for a locally Lipschitz autonomous vector field.
No differentiability of the field or completeness outside the basin is required. -/
theorem zubov_iff (hf : LocallyLipschitz f) (h : AsymptoticallyStableOrigin f)
    (hD : IsOpen D) (hz : (0 : E) ∈ D) :
    D = regionOfAttraction f ↔ ∃ V g : E → ℝ, IsZubovPair f D V g := by
  constructor
  · rintro rfl
    exact exists_zubovPair hf h
  · rintro ⟨V, g, p⟩
    exact p.eq_regionOfAttraction hf h.equilibrium hD hz

end

end ControlPaperLib.Stability
