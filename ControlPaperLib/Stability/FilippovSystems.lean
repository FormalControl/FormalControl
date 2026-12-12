import Mathlib
import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Stability.LyapunovAndISS

/-!
# Filippov solutions and nonsmooth Lyapunov stability

Following J. Cortés, *Discontinuous dynamical systems* (2008). We use the null-set
definition of the Filippov map. For local existence, finite Euler grids impose
closed constraints on secants. Compactness in the product topology gives a curve
satisfying these constraints at all times, and Rademacher's theorem gives the inclusion.
-/

set_option autoImplicit false

namespace ControlPaperLib.Stability

open Set Filter MeasureTheory Metric
open scoped Topology NNReal RealInnerProductSpace

noncomputable section

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- A uniform bound off a null set, on some ball about each point. -/
def IsLocallyEssentiallyBounded (f : E → E) : Prop :=
  ∀ x, ∃ r > 0, ∃ M > (0 : ℝ), ∃ N : Set E, volume N = 0 ∧
    ∀ y ∈ ball x r \ N, ‖f y‖ ≤ M

/-- The exceptional set can be any volume-null set, independently at each radius. -/
def filippovMap (f : E → E) (x : E) : Set E :=
  ⋂ δ > (0 : ℝ), ⋂ (N : Set E) (_ : volume N = 0),
    closure (convexHull ℝ (f '' (ball x δ \ N)))

/-- A forward solution on a compact time interval, with the ordinary derivative a.e. -/
def IsFilippovSolutionOn (f : E → E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (deriv x t) t ∧ deriv x t ∈ filippovMap f (x t)

/-- Local absolute continuity and the differential inclusion on the whole forward ray. -/
def IsGlobalFilippovSolution (f : E → E) (x₀ : E) (x : ℝ → E) : Prop :=
  ∀ T ≥ 0, IsFilippovSolutionOn f x₀ T x

variable {f : E → E} {x y : E} {r M : ℝ} {N : Set E}

private def hullAt (f : E → E) (x : E) (r : ℝ) (N : Set E) : Set E :=
  closure (convexHull ℝ (f '' (ball x r \ N)))

theorem mem_filippovMap_iff {v : E} :
    v ∈ filippovMap f x ↔ ∀ δ > (0 : ℝ), ∀ N : Set E, volume N = 0 →
      v ∈ closure (convexHull ℝ (f '' (ball x δ \ N))) := by
  simp only [filippovMap, mem_iInter]

omit [MeasureSpace E] in
private theorem hullAt_mono {s : ℝ} {P : Set E} (h : ball y s ⊆ ball x r) (hn : N ⊆ P) :
    hullAt f y s P ⊆ hullAt f x r N :=
  closure_mono (convexHull_mono (image_mono (sdiff_subset_sdiff h hn)))

private theorem subset_hullAt (hy : y ∈ ball x r) (hn : volume N = 0) :
    filippovMap f y ⊆ hullAt f x r N := by
  obtain ⟨s, hs, hsub⟩ := exists_ball_subset_ball hy
  exact fun _ hv => hullAt_mono hsub (Subset.refl N) (mem_filippovMap_iff.mp hv s hs N hn)

omit [MeasureSpace E] in
private theorem hullAt_bound (hb : ∀ z ∈ ball x r \ N, ‖f z‖ ≤ M) :
    hullAt f x r N ⊆ closedBall 0 M := by
  apply closure_minimal _ isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨z, hz, rfl⟩
  simpa only [mem_closedBall, dist_zero_right] using hb z hz

theorem filippovMap_convex (f : E → E) (x : E) : Convex ℝ (filippovMap f x) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_iInter fun _ =>
    convex_iInter fun _ => (convex_convexHull ℝ _).closure

variable [FiniteDimensional ℝ E]

/-- A cofinal system of compact hulls. The radii shrink countably, while the
exceptional sets still range over *all* null sets and always contain the original one. -/
private theorem compact_hulls (hb : IsLocallyEssentiallyBounded f) (x : E) :
    ∃ H : ℕ × {N : Set E // volume N = 0} → Set E,
      Directed (· ⊇ ·) H ∧ (∀ i, IsCompact (H i)) ∧
      (∀ i, ∃ r > 0, ∃ N : Set E, volume N = 0 ∧ H i = hullAt f x r N) ∧
      filippovMap f x = ⋂ i, H i := by
  obtain ⟨r, hr, M, _, N, hn, hM⟩ := hb x
  let ρ (n : ℕ) := min r (1 / ((n : ℝ) + 1))
  have hp (n : ℕ) : 0 < ρ n := lt_min hr (by positivity)
  have ha : Antitone ρ := by
    intro i j hij
    exact min_le_min_left _ (one_div_le_one_div_of_le (by positivity) (by gcongr))
  let H := fun i : ℕ × {P : Set E // volume P = 0} => hullAt f x (ρ i.1) (N ∪ i.2.val)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨(max i.1 j.1, ⟨i.2.val ∪ j.2.val, measure_union_null i.2.prop j.2.prop⟩),
      hullAt_mono (ball_subset_ball (ha (le_max_left _ _))) ?_,
      hullAt_mono (ball_subset_ball (ha (le_max_right _ _))) ?_⟩
    · exact union_subset_union (Subset.refl _) subset_union_left
    · exact union_subset_union (Subset.refl _) subset_union_right
  · intro i
    exact (isCompact_closedBall (0 : E) M).of_isClosed_subset isClosed_closure
      ((hullAt_mono (ball_subset_ball (min_le_left _ _)) subset_union_left).trans
        (hullAt_bound hM))
  · exact fun i => ⟨_, hp i.1, _, measure_union_null hn i.2.prop, rfl⟩
  · ext v
    refine ⟨fun hv => mem_iInter.mpr fun i =>
      mem_filippovMap_iff.mp hv _ (hp i.1) _ (measure_union_null hn i.2.prop), fun hv => ?_⟩
    apply mem_filippovMap_iff.mpr
    intro δ hδ P hP
    obtain ⟨n, h⟩ := exists_nat_one_div_lt hδ
    exact hullAt_mono (ball_subset_ball ((min_le_right r _).trans h.le)) subset_union_right
      (mem_iInter.mp hv (n, ⟨P, hP⟩))

theorem filippovMap_compact (hb : IsLocallyEssentiallyBounded f) (x : E) :
    IsCompact (filippovMap f x) := by
  obtain ⟨H, _, hc, _, he⟩ := compact_hulls hb x
  rw [he]
  let i : ℕ × {P : Set E // volume P = 0} := (0, ⟨∅, measure_empty⟩)
  exact (hc i).of_isClosed_subset (isClosed_iInter fun j => (hc j).isClosed) (iInter_subset H i)

/-- Upper semicontinuity in the open-neighborhood formulation. -/
theorem filippovMap_upperSemicontinuous (hb : IsLocallyEssentiallyBounded f)
    (x : E) {U : Set E} (ho : IsOpen U) (hu : filippovMap f x ⊆ U) :
    ∃ δ > 0, ∀ y ∈ ball x δ, filippovMap f y ⊆ U := by
  obtain ⟨H, hd, hc, he, hF⟩ := compact_hulls hb x
  let i : ℕ × {P : Set E // volume P = 0} := (0, ⟨∅, measure_empty⟩)
  let : Nonempty (ℕ × {P : Set E // volume P = 0}) := ⟨i⟩
  have hdis : Disjoint (H i ∩ Uᶜ) (⋂ j, H j) := by
    rw [← hF]
    exact disjoint_left.mpr fun _ hv hw => hv.2 (hu hw)
  obtain ⟨j, hj⟩ := ((hc i).inter_right ho.isClosed_compl).elim_directed_family_closed
    H (fun k => (hc k).isClosed) hdis hd
  obtain ⟨k, hki, hkj⟩ := hd i j
  obtain ⟨δ, hδ, P, hP, hk⟩ := he k
  refine ⟨δ, hδ, fun y hy v hv => ?_⟩
  have hvk : v ∈ H k := hk.symm ▸ subset_hullAt hy hP hv
  exact by_contra fun h => disjoint_left.mp hj ⟨hki hvk, h⟩ (hkj hvk)

variable [Measure.IsOpenPosMeasure (volume : Measure E)]

theorem filippovMap_nonempty (hb : IsLocallyEssentiallyBounded f) (x : E) :
    (filippovMap f x).Nonempty := by
  obtain ⟨H, hd, hc, he, hF⟩ := compact_hulls hb x
  let : Nonempty (ℕ × {P : Set E // volume P = 0}) := ⟨(0, ⟨∅, measure_empty⟩)⟩
  rw [hF]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed H hd ?_
    hc (fun i => (hc i).isClosed)
  intro i
  obtain ⟨δ, hδ, P, hP, hi⟩ := he i
  rw [hi]
  have h : ¬ball x δ ⊆ P := fun hs =>
    (measure_ball_pos volume x hδ).ne' (measure_mono_null hs hP)
  obtain ⟨y, hy, hyP⟩ := not_subset.mp h
  exact ⟨f y, subset_closure (subset_convexHull ℝ _ ⟨y, ⟨hy, hyP⟩, rfl⟩)⟩

end Map

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  {f : E → E} {x : ℝ → E} {M s a b T : ℝ}

/-- If the speed bound keeps the segment in an open ball, its slope must be in
each corresponding closed hull. The strict radius test makes the condition closed. -/
private def Secant (f : E → E) (M : ℝ) (x : ℝ → E) (s t : ℝ) : Prop :=
  dist (x t) (x s) ≤ M * (t - s) ∧
  ∀ (c : E) (r : ℝ) (N : Set E), volume N = 0 →
    dist (x s) c + M * (t - s) < r → slope x s t ∈ hullAt f c r N

private theorem secant_closed (f : E → E) (M s t : ℝ) :
    IsClosed {x : ℝ → E | Secant f M x s t} := by
  unfold Secant
  rw [ofPred_and]
  refine (isClosed_le ((continuous_apply t).dist (continuous_apply s)) continuous_const).inter ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun c => isClosed_iInter fun r => isClosed_iInter fun N =>
    isClosed_iInter fun _ => isClosed_imp (isOpen_lt ?_ continuous_const) ?_
  · exact ((continuous_apply s).dist continuous_const).add continuous_const
  · exact (show IsClosed (hullAt f c r N) from isClosed_closure).preimage
      (show Continuous fun x : ℝ → E => slope x s t by
        simp only [slope_def_module]
        fun_prop)

private theorem secant_join (hM : 0 < M) (hsa : s < a) (hab : a < b)
    (h₁ : Secant f M x s a) (h₂ : Secant f M x a b) : Secant f M x s b := by
  have hsb := hsa.trans hab
  constructor
  · exact (dist_triangle _ (x a) _).trans ((add_le_add h₂.1 h₁.1).trans (by linarith))
  intro c r N hn hr
  have h₃ := h₁.2 c r N hn (by nlinarith)
  have h₄ := h₂.2 c r N hn (by linarith [dist_triangle (x a) (x s) c, h₁.1])
  rw [← sub_div_sub_smul_slope_add_sub_div_sub_smul_slope x s a b]
  exact (convex_convexHull ℝ _).closure h₃ h₄
    (div_nonneg (sub_nonneg.mpr hsa.le) (sub_nonneg.mpr hsb.le))
    (div_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hsb.le))
    (by rw [← add_div, sub_add_sub_cancel', div_self (sub_pos.mpr hsb).ne'])

private theorem secant_step (hM : 0 < M) (hab : a < b) {v : E}
    (hv : v ∈ filippovMap f (x a)) (hn : ‖v‖ ≤ M)
    (he : x b = x a + (b - a) • v) : Secant f M x a b := by
  have h := sub_pos.mpr hab
  constructor
  · rw [dist_eq_norm, he, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hn h.le
  intro c r N hN hr
  rw [slope_def_module, he, add_sub_cancel_left, inv_smul_smul₀ h.ne']
  exact subset_hullAt (mem_ball.mpr (by nlinarith)) hN hv

/-- Construct an Euler trajectory on any prescribed finite grid, inserting the
rightmost time last. Secants over several steps are convex combinations. -/
private theorem finite_grid (x₀ : E) (hM : 0 < M) (hT : 0 < T)
    (hvel : ∀ y ∈ closedBall x₀ (M * T), ∃ v ∈ filippovMap f y, ‖v‖ ≤ M)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Ioc 0 T) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ (∀ t, x t ∈ closedBall x₀ (M * T)) ∧
      ∀ s ∈ insert 0 S, ∀ t ∈ insert 0 S, s < t → Secant f M x s t := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => x₀, rfl, fun _ => mem_closedBall_self (by positivity), ?_⟩
    simp
  | insert b S hmax ih =>
    have hb := hS b (Finset.mem_insert_self _ _)
    obtain ⟨x, hx, hball, hgrid⟩ := ih fun t ht => hS t (Finset.mem_insert_of_mem ht)
    let A := insert (0 : ℝ) S
    have hz : (0 : ℝ) ∈ A := Finset.mem_insert_self _ _
    have hlt : ∀ t ∈ A, t < b := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hb.1
      · exact hmax t ht
    let a := A.max' ⟨0, hz⟩
    have ha : a ∈ A := A.max'_mem _
    have hab := hlt a ha
    obtain ⟨v, hv, hn⟩ := hvel _ (hball a)
    let y := Function.update x b (x a + (b - a) • v)
    have hy (t) (ht : t ∈ A) : y t = x t := Function.update_of_ne (hlt t ht).ne _ _
    have hstep : Secant f M y a b := by
      apply secant_step hM hab (v := v) (by rwa [hy a ha]) hn
      rw [hy a ha]
      exact Function.update_self _ _ _
    have hold (s) (hs : s ∈ A) (t) (ht : t ∈ A) (hst : s < t) : Secant f M y s t := by
      simpa only [Secant, slope_def_module, hy s hs, hy t ht] using hgrid s hs t ht hst
    have hnew (s) (hs : s ∈ A) : Secant f M y s b := by
      rcases (show s ≤ a from A.le_max' s hs).eq_or_lt with rfl | h
      · exact hstep
      · exact secant_join hM h hab (hold s hs a ha h) hstep
    have hy₀ := (hy 0 hz).trans hx
    refine ⟨y, hy₀, ?_, ?_⟩
    · intro t
      by_cases ht : t = b
      · subst t
        have h := (hnew 0 hz).1
        rw [hy₀, sub_zero] at h
        exact mem_closedBall.mpr (h.trans (mul_le_mul_of_nonneg_left hb.2 hM.le))
      · rw [show y t = x t from Function.update_of_ne ht _ _]
        exact hball t
    · rw [Finset.insert_comm]
      intro s hs t ht hst
      rcases Finset.mem_insert.mp hs with rfl | hsA
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (lt_irrefl _ hst).elim
        · exact (hlt t ht).not_ge hst.le |>.elim
      · rcases Finset.mem_insert.mp ht with htb | htA
        · subst t
          exact hnew s hsA
        · exact hold s hsA t htA hst

variable [FiniteDimensional ℝ E]

/-- Compactness enforces all pairs of time constraints at once. The pair constraints
already imply continuity, so pointwise compactness suffices. -/
private theorem all_secants (x₀ : E) (hM : 0 < M) (hT : 0 < T)
    (hvel : ∀ y ∈ closedBall x₀ (M * T), ∃ v ∈ filippovMap f y, ‖v‖ ≤ M) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → Secant f M x s t := by
  let K : Set (ℝ → E) := (univ.pi fun _ => closedBall x₀ (M * T)) ∩ {x | x 0 = x₀}
  have hc : IsCompact K := (isCompact_univ_pi fun _ => isCompact_closedBall x₀ (M * T)).inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)
  let C (p : ℝ × ℝ) := {x : ℝ → E | p.1 ∈ Icc 0 T → p.2 ∈ Icc 0 T → p.1 < p.2 →
    Secant f M x p.1 p.2}
  have hC (p) : IsClosed (C p) := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => secant_closed f M _ _
  have hfin (P : Finset (ℝ × ℝ)) : (K ∩ ⋂ p ∈ P, C p).Nonempty := by
    let A := P.image Prod.fst ∪ P.image Prod.snd
    let S := A.filter (· ∈ Ioc 0 T)
    obtain ⟨x, hx, hball, hgrid⟩ := finite_grid x₀ hM hT hvel S
      (fun _ h => (Finset.mem_filter.mp h).2)
    have hmem (t) (ht : t ∈ A) (h : t ∈ Icc 0 T) : t ∈ insert 0 S := by
      rcases h.1.eq_or_lt with h₀ | h₀
      · exact Finset.mem_insert.mpr (.inl h₀.symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, h₀, h.2⟩)
    refine ⟨x, ⟨fun t _ => hball t, hx⟩, mem_iInter₂.mpr ?_⟩
    intro p hp hs ht hst
    exact hgrid _ (hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) hs)
      _ (hmem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)) ht) hst
  obtain ⟨x, hx, hall⟩ := hc.inter_iInter_nonempty C hC hfin
  exact ⟨x, hx.2, fun s hs t ht => mem_iInter.mp hall (s, t) hs ht⟩

private theorem solution_of_secants {x₀ : E} (hM : 0 < M) (hT : 0 < T) (hx : x 0 = x₀)
    (h : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → Secant f M x s t) :
    LipschitzOnWith ⟨M, hM.le⟩ x (Icc 0 T) ∧ IsFilippovSolutionOn f x₀ T x := by
  have hl : LipschitzOnWith ⟨M, hM.le⟩ x (Icc 0 T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    change dist (x u) (x v) ≤ M * dist u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [dist_comm, dist_comm u, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
      exact (h u hu v hv huv).1
    · simp
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvu)]
      exact (h v hv u hu hvu).1
  refine ⟨hl, hx, LipschitzOnWith.absolutelyContinuousOnInterval
    (by rwa [uIcc_of_le hT.le] : LipschitzOnWith ⟨M, hM.le⟩ x (uIcc 0 T)), ?_⟩
  have hi : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi, hl.ae_differentiableWithinAt measurableSet_Icc] with t ht hd
  have ht' := Icc_mem_nhds ht.1 ht.2
  have hd' := (hd.differentiableAt ht').hasDerivAt
  refine ⟨hd', mem_filippovMap_iff.mpr ?_⟩
  intro r hr N hn
  apply isClosed_closure.mem_of_tendsto (hd'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
  have hsmall : ∀ᶠ u in 𝓝 t, dist (x t) (x t) + M * (u - t) < r :=
    (show Continuous (fun u => dist (x t) (x t) + M * (u - t)) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht', self_mem_nhdsWithin,
    hsmall.filter_mono nhdsWithin_le_nhds] with u hu htu hlt
  exact (h t (Ioo_subset_Icc_self ht) u hu htu).2 (x t) r N hn hlt

/-- Local existence for a measurable locally essentially bounded vector field.
In fact only the essential bounds and positivity of the measure of balls enter the proof. -/
theorem exists_local_filippovSolution [Measure.IsOpenPosMeasure (volume : Measure E)]
    (_hf : Measurable f) (hb : IsLocallyEssentiallyBounded f) (x₀ : E) :
    ∃ T > 0, ∃ (x : ℝ → E) (K : ℝ≥0), LipschitzOnWith K x (Icc 0 T) ∧
      IsFilippovSolutionOn f x₀ T x := by
  obtain ⟨r, hr, M, hM, N, hn, hbound⟩ := hb x₀
  let T := (r / 2) / M
  have hT : 0 < T := by unfold T; positivity
  have hsmall : M * T < r := by
    unfold T
    rw [mul_div_cancel₀ _ hM.ne']
    linarith
  have hvel (y : E) (hy : y ∈ closedBall x₀ (M * T)) :
      ∃ v ∈ filippovMap f y, ‖v‖ ≤ M := by
    obtain ⟨v, hv⟩ := filippovMap_nonempty hb y
    have hy' : y ∈ ball x₀ r := mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hsmall)
    have h := hullAt_bound hbound (subset_hullAt hy' hn hv)
    exact ⟨v, hv, by simpa only [mem_closedBall, dist_zero_right] using h⟩
  obtain ⟨x, hx, h⟩ := all_secants x₀ hM hT hvel
  exact ⟨T, hT, x, _, solution_of_secants hM hT hx h⟩

end Existence

section Clarke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clarke's upper directional derivative, with independent base point and step. -/
def clarkeDeriv (V : E → ℝ) (z v : E) : ℝ :=
  limsup (fun p : E × ℝ => (V (p.1 + p.2 • v) - V p.1) / p.2)
    (𝓝 z ×ˢ 𝓝[>] (0 : ℝ))

/-- The Clarke generalized gradient in the real inner product representation. -/
def clarkeGrad (V : E → ℝ) (z : E) : Set E :=
  {ζ | ∀ v, ⟪ζ, v⟫ ≤ clarkeDeriv V z v}

/-- All one-sided directional derivatives exist and agree with the Clarke derivatives. -/
def IsClarkeRegular (V : E → ℝ) : Prop :=
  ∀ z v, Tendsto (fun h : ℝ => (V (z + h • v) - V z) / h)
    (𝓝[>] 0) (𝓝 (clarkeDeriv V z v))

/-- A single feasible velocity must realize the same rate for every generalized gradient. -/
def setValuedLieDeriv (F : E → Set E) (V : E → ℝ) (z : E) : Set ℝ :=
  {a | ∃ v ∈ F z, ∀ ζ ∈ clarkeGrad V z, ⟪ζ, v⟫ = a}

variable {V : E → ℝ} {z v : E} {d t : ℝ} {x : ℝ → E}

/-- A first-order perturbation of the ray gives the same derivative, by the local
Lipschitz estimate on the two difference quotients. -/
private theorem clarke_along (hV : LocallyLipschitz V) (hr : IsClarkeRegular V)
    (y : ℝ → E) (hy : Tendsto y (𝓝[>] 0) (𝓝 z))
    (hv : Tendsto (fun h : ℝ => h⁻¹ • (y h - z)) (𝓝[>] 0) (𝓝 v))
    (hd : Tendsto (fun h : ℝ => h⁻¹ • (V (y h) - V z)) (𝓝[>] 0) (𝓝 d)) :
    clarkeDeriv V z v = d := by
  obtain ⟨K, U, hu, hl⟩ := hV z
  have hline : Tendsto (fun h : ℝ => z + h • v) (𝓝[>] 0) (𝓝 z) := by
    have h : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds (x := z) |>.add (h.smul_const v)
  apply tendsto_nhds_unique (hr z v)
  apply hd.congr_dist
  have hlim : Tendsto (fun h : ℝ => (K : ℝ) * dist (h⁻¹ • (y h - z)) v) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hv).const_mul (K : ℝ)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hy hu, hline hu, self_mem_nhdsWithin] with h h₁ h₂ hp
  have hne : h ≠ 0 := (show (0 : ℝ) < h from hp).ne'
  have he : dist (h⁻¹ • (y h - z)) v = ‖h⁻¹‖ * dist (y h) (z + h • v) := by
    rw [← dist_sub_right (y h) (z + h • v) z, add_sub_cancel_left, ← dist_smul₀,
      inv_smul_smul₀ hne]
  rw [he, div_eq_inv_mul, ← smul_eq_mul, dist_smul₀, dist_sub_right, mul_left_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left (hl.dist_le_mul _ h₁ _ h₂) (norm_nonneg _)

private theorem backward_quotient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {w : F} (hg : HasDerivAt g w t) :
    Tendsto (fun h : ℝ => h⁻¹ • (g (t + -h) - g t)) (𝓝[>] 0) (𝓝 (-w)) := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ht.neg
    · filter_upwards [self_mem_nhdsWithin] with h hp
      exact neg_ne_zero.mpr (show (0 : ℝ) < h from hp).ne'
  simpa only [Function.comp_def, inv_neg, neg_smul, neg_neg] using
    (hg.tendsto_slope_zero.comp hn).neg

/-- At a common differentiability point, the two directions give opposite bounds
on the pairing with *every* Clarke gradient. -/
private theorem clarke_pairing (hV : LocallyLipschitz V) (hr : IsClarkeRegular V)
    (hx : HasDerivAt x v t) (hd : HasDerivAt (V ∘ x) d t)
    {ζ : E} (hζ : ζ ∈ clarkeGrad V (x t)) : ⟪ζ, v⟫ = d := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by simpa using ht.const_add t
  have hm : Tendsto (fun h : ℝ => t + -h) (𝓝[>] 0) (𝓝 t) := by simpa using ht.neg.const_add t
  apply le_antisymm
  · exact (hζ v).trans_eq (clarke_along hV hr _ (hx.continuousAt.tendsto.comp hp)
      (hx.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _))
      (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)))
  · have h := (hζ (-v)).trans_eq (clarke_along hV hr _ (hx.continuousAt.tendsto.comp hm)
      (backward_quotient hx) (backward_quotient hd))
    rwa [inner_neg_right, neg_le_neg_iff] at h

variable [MeasureSpace E] {f : E → E} {x₀ : E} {T : ℝ}

private theorem energy_ac (hV : LocallyLipschitz V) (hx : IsFilippovSolutionOn f x₀ T x) :
    AbsolutelyContinuousOnInterval (V ∘ x) 0 T := by
  have hc := isCompact_uIcc.image_of_continuousOn hx.2.1.continuousOn
  obtain ⟨_, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hV.locallyLipschitzOn
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx.2.1

/-- Nonsmooth chain rule for absolutely continuous Filippov solutions
(Cortés, Proposition 10). -/
theorem filippov_chain_rule (hV : LocallyLipschitz V) (hr : IsClarkeRegular V)
    (hx : IsFilippovSolutionOn f x₀ T x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (V ∘ x) (deriv (V ∘ x) t) t ∧
      deriv (V ∘ x) t ∈ setValuedLieDeriv (filippovMap f) V (x t) := by
  filter_upwards [hx.2.2, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (energy_ac hV hx).ae_differentiableAt] with t h ht hd
  have hd' := (hd (Icc_subset_uIcc ht)).hasDerivAt
  exact ⟨hd', deriv x t, h.2, fun _ hζ => clarke_pairing hV hr h.1 hd' hζ⟩

end Clarke

private theorem ac_le_initial {g : ℝ → ℝ} {T t : ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hd : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv g s ≤ 0) (ht : t ∈ Icc 0 T) :
    g t ≤ g 0 := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have ha : AbsolutelyContinuousOnInterval g 0 t :=
    hg.mono (by rwa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)])
  rw [← sub_nonpos, ← ha.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1]
  exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hs) hd)

section Stability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
  {f : E → E} {V : E → ℝ}

/-- Stability for every solution on every compact forward interval of existence. -/
def IsFilippovStable (f : E → E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (x₀ : E) (T : ℝ) (x : ℝ → E), ‖x₀‖ < δ →
    IsFilippovSolutionOn f x₀ T x → ∀ t ∈ Icc 0 T, ‖x t‖ < ε

/-- The Lie derivative condition implies an energy bound along any solution. -/
theorem filippov_energy_le_initial (hV : LocallyLipschitz V) (hr : IsClarkeRegular V)
    (hdec : ∀ z, ∀ a ∈ setValuedLieDeriv (filippovMap f) V z, a ≤ 0)
    {x₀ : E} {T : ℝ} {x : ℝ → E} (hx : IsFilippovSolutionOn f x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : V (x t) ≤ V x₀ := by
  have hd := (filippov_chain_rule hV hr hx).mono fun s h => hdec (x s) _ h.2
  simpa only [Function.comp_apply, hx.1] using ac_le_initial (energy_ac hV hx) hd ht

/-- Nonsmooth Lyapunov stability (Cortés, Theorem 2). Positive definiteness gives
a positive barrier on each compact sphere, without a global properness assumption. -/
theorem filippov_lyapunov_stability [FiniteDimensional ℝ E]
    (hV : LocallyLipschitz V) (hr : IsClarkeRegular V) (h₀ : V 0 = 0)
    (hpos : ∀ z ≠ 0, 0 < V z)
    (hdec : ∀ z, ∀ a ∈ setValuedLieDeriv (filippovMap f) V z, a ≤ 0) :
    IsFilippovStable f := by
  intro ε hε
  have hbar : ∃ c > 0, ∀ z ∈ sphere (0 : E) ε, c ≤ V z := by
    by_cases hne : (sphere (0 : E) ε).Nonempty
    · obtain ⟨z, hz, hm⟩ := (isCompact_sphere _ _).exists_isMinOn hne hV.continuous.continuousOn
      refine ⟨V z, hpos z ?_, isMinOn_iff.mp hm⟩
      rintro rfl
      exact hε.ne (by simpa using mem_sphere.mp hz)
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨c, hc, hbar⟩ := hbar
  have hU : {z | V z < c} ∈ 𝓝 (0 : E) :=
    (isOpen_lt hV.continuous continuous_const).mem_nhds (show V 0 < c by rwa [h₀])
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min δ ε, lt_min hδ hε, fun x₀ T x hinit hx t ht => ?_⟩
  obtain ⟨hd, he⟩ := lt_min_iff.mp hinit
  have hv : V x₀ < c := hsmall (mem_ball.mpr (by rwa [dist_zero_right]))
  have hsub : Icc 0 t ⊆ uIcc 0 T := (Icc_subset_Icc_right ht.2).trans Icc_subset_uIcc
  by_contra! hbad
  obtain ⟨s, hs, hnorm⟩ := intermediate_value_Icc ht.1 (hx.2.1.continuousOn.norm.mono hsub)
    (show ε ∈ Icc ‖x 0‖ ‖x t‖ from ⟨by rw [hx.1]; exact he.le, hbad⟩)
  have hs' : x s ∈ sphere (0 : E) ε := mem_sphere.mpr (by rwa [dist_zero_right])
  exact hv.not_ge ((hbar _ hs').trans (filippov_energy_le_initial hV hr hdec hx
    ⟨hs.1, hs.2.trans ht.2⟩))

end Stability

section NegativeSign

private theorem neg_sign_bound (x : ℝ) : ‖-Real.sign x‖ ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx]

private theorem neg_sign_interval (x : ℝ) :
    filippovMap (fun z => -Real.sign z) x ⊆ Icc (-1) 1 := by
  intro v hv
  have h := hullAt_bound (x := x) (r := 1) (N := ∅) (fun z _ => neg_sign_bound z)
    (mem_filippovMap_iff.mp hv 1 zero_lt_one ∅ measure_empty)
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h
  exact h

private theorem neg_sign_constant {x r d : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ ball x r, -Real.sign y = d) :
    filippovMap (fun z => -Real.sign z) x = {d} := by
  have hb : IsLocallyEssentiallyBounded (fun z => -Real.sign z) :=
    fun _ => ⟨1, zero_lt_one, 1, zero_lt_one, ∅, measure_empty, fun z _ => neg_sign_bound z⟩
  apply (filippovMap_nonempty hb x).subset_singleton_iff.mp
  refine (subset_hullAt (mem_ball_self hr) (measure_empty (μ := (volume : Measure ℝ)))).trans ?_
  apply closure_minimal _ isClosed_singleton
  apply convexHull_min _ (convex_singleton _)
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy.1

/-- The Filippov velocity on the positive half-line. -/
theorem filippovMap_neg_sign_pos {x : ℝ} (hx : 0 < x) :
    filippovMap (fun z => -Real.sign z) x = {-1} := by
  apply neg_sign_constant hx
  intro y hy
  rw [mem_ball, Real.dist_eq, abs_lt] at hy
  rw [Real.sign_of_pos (by linarith : 0 < y)]

/-- The Filippov velocity on the negative half-line. -/
theorem filippovMap_neg_sign_neg {x : ℝ} (hx : x < 0) :
    filippovMap (fun z => -Real.sign z) x = {1} := by
  apply neg_sign_constant (neg_pos.mpr hx)
  intro y hy
  rw [mem_ball, Real.dist_eq, abs_lt] at hy
  rw [Real.sign_of_neg (by linarith : y < 0), neg_neg]

private theorem interval_witness {a b : ℝ} (hab : a < b) {N : Set ℝ} (hn : volume N = 0) :
    ∃ y ∈ Ioo a b, y ∉ N :=
  not_subset.mp fun h => (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
    (measure_mono_null h hn)

/-- Every punctured ball about zero retains points of both signs after removing
an arbitrary null set. Convexity fills the interval between their velocities. -/
theorem filippovMap_neg_sign_zero :
    filippovMap (fun z => -Real.sign z) 0 = Icc (-1) 1 := by
  refine Subset.antisymm (neg_sign_interval 0) ?_
  apply (filippovMap_convex _ _).ordConnected.out
  · apply mem_filippovMap_iff.mpr
    intro δ hδ N hn
    obtain ⟨y, hy, hny⟩ := interval_witness hδ hn
    apply subset_closure
    apply subset_convexHull
    refine ⟨y, ⟨?_, hny⟩, by simp [Real.sign_of_pos hy.1]⟩
    simpa [mem_ball, Real.dist_eq, abs_of_pos hy.1] using hy.2
  · apply mem_filippovMap_iff.mpr
    intro δ hδ N hn
    obtain ⟨y, hy, hny⟩ := interval_witness (neg_lt_zero.mpr hδ) hn
    apply subset_closure
    apply subset_convexHull
    refine ⟨y, ⟨?_, hny⟩, by simp [Real.sign_of_neg hy.2]⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg hy.2]
    linarith [hy.1]

/-- The scalar trajectory moving towards zero with unit speed until it stops. -/
def negSignTrajectory (x₀ t : ℝ) : ℝ := max 0 (|x₀| - t) * Real.sign x₀

theorem negSignTrajectory_eq_zero {x₀ t : ℝ} (ht : |x₀| ≤ t) :
    negSignTrajectory x₀ t = 0 := by
  simp [negSignTrajectory, max_eq_left (sub_nonpos.mpr ht)]

private theorem negSignTrajectory_before {x₀ t : ℝ} (ht : t < |x₀|) :
    negSignTrajectory x₀ t = (|x₀| - t) * Real.sign x₀ := by
  rw [negSignTrajectory, max_eq_right (sub_pos.mpr ht).le]

private theorem negSignTrajectory_deriv {x₀ t : ℝ} (ht : t ≠ |x₀|) :
    ∃ d ∈ filippovMap (fun z => -Real.sign z) (negSignTrajectory x₀ t),
      HasDerivAt (negSignTrajectory x₀) d t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨-1 * Real.sign x₀, ?_, ?_⟩
    · rw [negSignTrajectory_before h]
      have hp := sub_pos.mpr h
      rcases lt_trichotomy x₀ 0 with hx | rfl | hx
      · rw [Real.sign_of_neg hx, filippovMap_neg_sign_neg
          (mul_neg_of_pos_of_neg hp (by norm_num))]
        simp
      · simp [filippovMap_neg_sign_zero]
      · rw [Real.sign_of_pos hx, filippovMap_neg_sign_pos (mul_pos hp zero_lt_one)]
        simp
    · apply (((hasDerivAt_id' t).const_sub |x₀|).mul_const (Real.sign x₀)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with u hu
      exact negSignTrajectory_before hu
  · refine ⟨0, ?_, (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_⟩
    · rw [negSignTrajectory_eq_zero h.le, filippovMap_neg_sign_zero]
      norm_num
    · filter_upwards [lt_mem_nhds h] with u hu
      exact negSignTrajectory_eq_zero hu.le

/-- The formula is an absolutely continuous Filippov solution on every finite interval. -/
theorem negSignTrajectory_solution (x₀ : ℝ) :
    IsGlobalFilippovSolution (fun z => -Real.sign z) x₀ (negSignTrajectory x₀) := by
  intro T _
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_trichotomy x₀ 0 with hx | rfl | hx
    · simp [negSignTrajectory, Real.sign_of_neg hx, abs_of_neg hx,
        neg_nonneg.mpr hx.le]
    · simp [negSignTrajectory]
    · simp [negSignTrajectory, Real.sign_of_pos hx, abs_of_pos hx, hx.le]
  · have hl := ((LipschitzWith.const |x₀|).sub (LipschitzWith.id (α := ℝ))).const_max 0
    have ha : AbsolutelyContinuousOnInterval (fun t => max 0 (|x₀| - t)) 0 T :=
      hl.lipschitzOnWith.absolutelyContinuousOnInterval
    unfold negSignTrajectory
    simpa only [mul_comm (Real.sign x₀)] using! ha.const_mul (Real.sign x₀)
  · have he : ∀ᵐ t : ℝ, t ≠ |x₀| := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae he] with t ht
    obtain ⟨d, hd, hder⟩ := negSignTrajectory_deriv ht
    rw [hder.deriv]
    exact ⟨hder, hd⟩

private theorem neg_sign_order {x y u v : ℝ} (h : x < y)
    (hu : u ∈ filippovMap (fun z => -Real.sign z) x)
    (hv : v ∈ filippovMap (fun z => -Real.sign z) y) : v ≤ u := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [filippovMap_neg_sign_neg hx, mem_singleton_iff] at hu
    exact (neg_sign_interval y hv).2.trans_eq hu.symm
  · rw [filippovMap_neg_sign_pos (hx.trans_lt h), mem_singleton_iff] at hv
    exact hv.trans_le (neg_sign_interval x hu).1

private theorem neg_sign_dissipative {x y u v : ℝ}
    (hu : u ∈ filippovMap (fun z => -Real.sign z) x)
    (hv : v ∈ filippovMap (fun z => -Real.sign z) y) :
    (x - y) * (u - v) ≤ 0 := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
      (sub_nonneg.mpr (neg_sign_order h hu hv))
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
      (sub_nonpos.mpr (neg_sign_order h hv hu))

/-- Uniqueness on common finite intervals, including trajectories that pass through
zero. The squared distance is absolutely continuous with nonpositive derivative a.e. -/
theorem negSignTrajectory_unique_on {x₀ T : ℝ} {x : ℝ → ℝ}
    (hx : IsFilippovSolutionOn (fun z => -Real.sign z) x₀ T x) :
    EqOn x (negSignTrajectory x₀) (Icc 0 T) := by
  intro t ht
  have hy := negSignTrajectory_solution x₀ T (ht.1.trans ht.2)
  let g := x - negSignTrajectory x₀
  have hg : AbsolutelyContinuousOnInterval g 0 T := hx.2.1.sub hy.2.1
  have hd : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv (g * g) s ≤ 0 := by
    filter_upwards [hx.2.2, hy.2.2] with s hs hs'
    have h : HasDerivAt g (deriv x s - deriv (negSignTrajectory x₀) s) s := hs.1.sub hs'.1
    rw [(h.mul h).deriv, mul_comm _ (g s)]
    exact add_nonpos (neg_sign_dissipative hs.2 hs'.2) (neg_sign_dissipative hs.2 hs'.2)
  have h := ac_le_initial (hg.mul hg) hd ht
  have hz : g 0 = 0 := by simp [g, hx.1, hy.1]
  rw [Pi.mul_apply, Pi.mul_apply, hz, zero_mul, ← sq] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- Every global solution agrees with the explicit formula on the forward ray. -/
theorem negSignTrajectory_unique {x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsGlobalFilippovSolution (fun z => -Real.sign z) x₀ x) :
    EqOn x (negSignTrajectory x₀) (Ici 0) :=
  fun t ht => negSignTrajectory_unique_on (hx t ht) (right_mem_Icc.mpr ht)

/-- The first hitting time is exactly the initial distance to zero, and the solution
remains there at all later times. -/
theorem negSignTrajectory_hitting_time {x₀ t : ℝ} {x : ℝ → ℝ}
    (hx : IsGlobalFilippovSolution (fun z => -Real.sign z) x₀ x) (ht : 0 ≤ t) :
    x t = 0 ↔ |x₀| ≤ t := by
  rw [negSignTrajectory_unique hx ht]
  refine ⟨fun he => ?_, negSignTrajectory_eq_zero⟩
  by_contra! h
  rw [negSignTrajectory_before h] at he
  have h₀ := Real.sign_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (sub_pos.mpr h).ne')
  simpa [h₀] using ht.trans_lt h

end NegativeSign

end

end ControlPaperLib.Stability
