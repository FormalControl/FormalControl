import Papers.CompositionalStability.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace Papers.CompositionalStability

open Set Filter ControlPaperLib.Foundations Matrix
open scoped Topology Matrix

private theorem skew_power {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (h : IsSkewSymm A) (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) = 0 := by
  have he := dotProduct_transpose_mulVec A v v
  rw [show Aᵀ = -A from h, neg_mulVec, dotProduct_neg] at he
  linarith

private theorem storage_antitone {E : ℝ → ℝ}
    (hd : ∀ t ≥ 0, DifferentiableWithinAt ℝ E (Ici 0) t)
    (hn : ∀ t ≥ 0, derivWithin E (Ici 0) t ≤ 0) : AntitoneOn E (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => ((hd t (interior_subset ht)).hasDerivWithinAt).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

theorem portHamiltonian_passivity_inequality_proved : portHamiltonian_passivity_inequality := by
  intro n m S x u hx
  dsimp only
  have balance (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (S.H ∘ x)
      (S.output (x t) ⬝ᵥ u t - S.loss (x t)) (Ici 0) t := by
    obtain ⟨L, hL, hgrad⟩ := S.gradient (x t)
    have h := hL.comp_hasDerivWithinAt t (hx.2 t ht)
    rw [hgrad, PortHamiltonianSystem.dynamics, dotProduct_add, sub_mulVec, dotProduct_sub,
      skew_power (S.skew _), ← dotProduct_transpose_mulVec (S.G (x t)), dotProduct_comm (u t)] at h
    simpa only [zero_sub, neg_add_eq_sub, PortHamiltonianSystem.output,
      PortHamiltonianSystem.loss] using h
  have power (t : ℝ) (ht : 0 ≤ t) :
      derivWithin (S.H ∘ x) (Ici 0) t ≤ S.output (x t) ⬝ᵥ u t := by
    rw [(balance t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact sub_le_self _ (S.dissipation _ _)
  refine ⟨fun t ht => ⟨balance t ht, power t ht⟩, fun hu => ?_⟩
  apply storage_antitone (fun t ht => (balance t ht).differentiableWithinAt)
  intro t ht
  simpa [hu t ht] using power t ht

theorem portHamiltonian_skew_interconnection_passive_proved :
    portHamiltonian_skew_interconnection_passive := by
  intro n₁ n₂ m S₁ S₂ F x₁ x₂ u₁ u₂ ext hF hx₁ hx₂ y E hports
  have balance (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E
      (y t ⬝ᵥ ext t - S₁.loss (x₁ t) - S₂.loss (x₂ t)) (Ici 0) t := by
    have d₁ := ((portHamiltonian_passivity_inequality_proved _ _ _ _ _ hx₁).1 t ht).1
    have d₂ := ((portHamiltonian_passivity_inequality_proved _ _ _ _ _ hx₂).1 t ht).1
    have hp := congrArg (dotProduct (y t)) (hports t ht)
    rw [dotProduct_add, skew_power hF, zero_add] at hp
    change Sum.elim _ _ ⬝ᵥ Sum.elim _ _ = _ at hp
    rw [sumElim_dotProduct_sumElim] at hp
    rw [← hp]
    convert d₁.add d₂ using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  have power (t : ℝ) (ht : 0 ≤ t) : derivWithin E (Ici 0) t ≤ y t ⬝ᵥ ext t := by
    rw [(balance t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact (sub_le_self _ (S₂.dissipation _ _)).trans (sub_le_self _ (S₁.dissipation _ _))
  refine ⟨fun t ht => ⟨balance t ht, power t ht⟩, fun hext => ?_⟩
  apply storage_antitone (fun t ht => (balance t ht).differentiableWithinAt)
  intro t ht
  simpa [hext t ht] using power t ht

private theorem feedback_power {n₁ n₂ m : ℕ} {V₁ : Vec n₁ → ℝ} {V₂ : Vec n₂ → ℝ}
    {δ₁ δ₂ : ℝ} {x₁ : ℝ → Vec n₁} {x₂ : ℝ → Vec n₂} {r₁ r₂ y₁ y₂ : ℝ → Vec m}
    (hrun : NegativeFeedbackRun V₁ V₂ δ₁ δ₂ x₁ x₂ r₁ r₂ y₁ y₂) (t : ℝ) (ht : 0 ≤ t) :
    let V := (V₁ ∘ x₁) + (V₂ ∘ x₂)
    DifferentiableWithinAt ℝ V (Ici 0) t ∧ derivWithin V (Ici 0) t ≤
      r₁ t ⬝ᵥ y₁ t + r₂ t ⬝ᵥ y₂ t - δ₁ * (y₁ t ⬝ᵥ y₁ t) - δ₂ * (y₂ t ⬝ᵥ y₂ t) := by
  obtain ⟨hd₁, h₁⟩ := hrun.1 t ht
  obtain ⟨hd₂, h₂⟩ := hrun.2 t ht
  refine ⟨hd₁.add hd₂, ?_⟩
  rw [derivWithin_add hd₁ hd₂]
  rw [dotProduct_sub, dotProduct_comm (y₁ t) (r₁ t)] at h₁
  rw [dotProduct_add, dotProduct_comm (y₂ t) (r₂ t), dotProduct_comm (y₂ t) (y₁ t)] at h₂
  linarith

theorem negative_feedback_passivity_stability_proved : negative_feedback_passivity_stability := by
  intro n₁ n₂ m V₁ V₂ δ₁ δ₂ hV₁ hV₂ hδ₁ hδ₂
  refine ⟨fun _ _ _ _ _ _ h t ht => feedback_power h t ht, ?_⟩
  intro α₁ α₂ αup hα₁ hα₂ hup hlo₁ hlo₂ hupper ε hε
  have hpos := lt_min (hα₁.pos hε) (hα₂.pos hε)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp (hup.continuousOn 0 (show (0 : ℝ) ≤ 0 from le_rfl))
    _ hpos
  refine ⟨δ, hδ, ?_⟩
  intro x₁ x₂ y₁ y₂ hrun hinit t ht
  let V := (V₁ ∘ x₁) + (V₂ ∘ x₂)
  have hmono : AntitoneOn V (Ici 0) := by
    apply storage_antitone (fun s hs => (feedback_power hrun s hs).1)
    intro s hs
    have h := (feedback_power hrun s hs).2
    simp only [Pi.zero_apply, zero_dotProduct, zero_add] at h
    have sq (v : Vec m) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    exact h.trans (by linarith [mul_nonneg hδ₁ (sq (y₁ s)), mul_nonneg hδ₂ (sq (y₂ s))])
  have hinit0 : 0 ≤ max ‖x₁ 0‖ ‖x₂ 0‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hαinit := hsmall hinit0 (by simpa [Real.dist_eq, abs_of_nonneg hinit0] using hinit)
  rw [hup.zero_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hup.nonneg hinit0)] at hαinit
  have hV : V t < min (α₁ ε) (α₂ ε) :=
    (hmono (show (0 : ℝ) ≤ 0 from le_rfl) ht ht).trans_lt ((hupper _ _).trans_lt hαinit)
  change V₁ (x₁ t) + V₂ (x₂ t) < _ at hV
  apply max_lt
  · apply (hα₁.strictMonoOn.lt_iff_lt (norm_nonneg _) hε.le).mp
    linarith [(lt_min_iff.mp hV).1, hlo₁ (x₁ t), hV₂ (x₂ t)]
  · apply (hα₂.strictMonoOn.lt_iff_lt (norm_nonneg _) hε.le).mp
    linarith [(lt_min_iff.mp hV).2, hlo₂ (x₂ t), hV₁ (x₁ t)]


/-- Eliminate the two coupled gain terms, retaining the individual external bounds. -/
private theorem small_gain_bounds {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂)
    (hgain : ∀ r > 0, γ₁ (γ₂ r) < r) {a b c₁ c₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁)
    (hA : a ≤ max c₁ (γ₁ b)) (hB : b ≤ max c₂ (γ₂ a)) :
    a ≤ max c₁ (γ₁ c₂) ∧ b ≤ max c₂ (γ₂ c₁) := by
  rcases le_max_iff.mp hA with h | h
  · refine ⟨le_max_of_le_left h, ?_⟩
    exact hB.trans (max_le_max_left _ (h₂.strictMonoOn.monotoneOn ha (ha.trans h) h))
  rcases le_max_iff.mp hB with k | k
  · exact ⟨le_max_of_le_right (h.trans (h₁.strictMonoOn.monotoneOn hb (hb.trans k) k)),
      le_max_of_le_left k⟩
  · have cycle := h.trans (h₁.strictMonoOn.monotoneOn hb (hb.trans k) k)
    have hzero : a ≤ 0 := le_of_not_gt fun hp => (hgain a hp).not_ge cycle
    have hac := hzero.trans hc₁
    exact ⟨le_max_of_le_left hac,
      le_max_of_le_right (k.trans (h₂.strictMonoOn.monotoneOn ha hc₁ hac))⟩

private theorem interval_peak_bound {z w : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {γ γu : ℝ → ℝ}
    {U T M : ℝ} (hest : IntervalISSEstimate z w β γ γu U) (hβ : IsClassKL β)
    (hz : 0 ≤ z 0) (hM : ∀ τ ∈ Icc 0 T, w τ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    z t ≤ max (max (β (z 0 + 1) 0) (γu U)) (γ M) := by
  have h := hest 0 le_rfl t ht.1 M fun τ hτ => hM τ (Icc_subset_Icc_right ht.2 hτ)
  rw [sub_zero] at h
  have hr : 0 < z 0 + 1 := by linarith
  have decay := (hβ.classK t ht.1).strictMonoOn.monotoneOn hz hr.le (by linarith : z 0 ≤ z 0 + 1)
  have htime := hβ.antitoneOn _ hr (show (0 : ℝ) ≤ 0 from le_rfl) ht.1 ht.1
  exact h.trans (max_le ((decay.trans htime).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))))

/-- Restart the interval estimate after the other signal stays below M, then take
the time limit followed by the right limit in M. -/
private theorem interval_limsup_bound {z w : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {γ γu : ℝ → ℝ}
    {U : ℝ} (hest : IntervalISSEstimate z w β γ γu U) (hβ : IsClassKL β)
    (hγ : IsClassK γ) (hu : 0 ≤ γu U) (hz : ∀ t ≥ 0, 0 ≤ z t)
    (hwb : IsBoundedUnder (· ≤ ·) atTop w) (hwlim : 0 ≤ limsup w atTop) :
    limsup z atTop ≤ max (γu U) (γ (limsup w atTop)) := by
  let L := limsup w atTop
  have upper (M : ℝ) (hM : L < M) : limsup z atTop ≤ max (γu U) (γ M) := by
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hM hwb)
    let s := max 0 s₀
    have hs : 0 ≤ s := le_max_left _ _
    have hr : 0 < z s + 1 := by linarith [hz s hs]
    let c := max (γu U) (γ M)
    have htend : Tendsto (fun t => β (z s + 1) (t - s)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_eq_add_neg, id_eq] using
        (hβ.tendsto_zero _ hr).comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
    have hlim := htend.max (tendsto_const_nhds (x := c))
    have hle : ∀ᶠ t in atTop, z t ≤ max (β (z s + 1) (t - s)) c := by
      filter_upwards [eventually_ge_atTop s] with t ht
      have he := hest s hs t ht M fun τ hτ =>
        (hs₀ τ ((le_max_right 0 s₀).trans hτ.1)).le
      exact he.trans (max_le_max
        ((hβ.classK _ (sub_nonneg.mpr ht)).strictMonoOn.monotoneOn (hz s hs) hr.le (by linarith))
        (le_of_eq (max_comm _ _)))
    have hz₀ := isBoundedUnder_of_eventually_ge ((eventually_ge_atTop 0).mono fun t ht => hz t ht)
    have h := limsup_le_limsup hle hz₀.isCoboundedUnder_le hlim.isBoundedUnder_le
    rwa [hlim.limsup_eq, max_eq_right (hu.trans (le_max_left _ _))] at h
  have hcont := (hγ.continuousOn L hwlim).mono (show Ioi L ⊆ Ici 0 from fun _ h => hwlim.trans h.le)
  apply ge_of_tendsto (tendsto_const_nhds.max hcont)
  exact eventually_mem_nhdsWithin.mono fun M hM => upper M hM


theorem nonlinear_iss_small_gain_theorem_proved : nonlinear_iss_small_gain_theorem := by
  intro z₁ z₂ β₁ β₂ γ₁ γ₂ γ₁u γ₂u U hU hz hcont₁ hcont₂ hβ₁ hβ₂ hγ₁ hγ₂ hu₁ hu₂
    hgain hest₁ hest₂
  let c₁ := max (β₁ (z₁ 0 + 1) 0) (γ₁u U)
  let c₂ := max (β₂ (z₂ 0 + 1) 0) (γ₂u U)
  let B := max (max c₁ (γ₁ c₂)) (max c₂ (γ₂ c₁))
  have bound (T : ℝ) (hT : 0 ≤ T) : z₁ T ≤ B ∧ z₂ T ≤ B := by
    have memT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    obtain ⟨p, hp, hmax₁⟩ := isCompact_Icc.exists_isMaxOn ⟨T, memT⟩
      (hcont₁.mono Icc_subset_Ici_self)
    obtain ⟨q, hq, hmax₂⟩ := isCompact_Icc.exists_isMaxOn ⟨T, memT⟩
      (hcont₂.mono Icc_subset_Ici_self)
    have hA := interval_peak_bound hest₁ hβ₁ (hz 0 le_rfl).1 (isMaxOn_iff.mp hmax₂) hp
    have hB := interval_peak_bound hest₂ hβ₂ (hz 0 le_rfl).2 (isMaxOn_iff.mp hmax₁) hq
    obtain ⟨h₁, h₂⟩ := small_gain_bounds hγ₁.toIsClassK hγ₂.toIsClassK hgain
      (hz p hp.1).1 (hz q hq.1).2 ((hu₁.nonneg hU).trans (le_max_right _ _)) hA hB
    exact ⟨(isMaxOn_iff.mp hmax₁ T memT).trans (h₁.trans (le_max_left _ _)),
      (isMaxOn_iff.mp hmax₂ T memT).trans (h₂.trans (le_max_right _ _))⟩
  refine ⟨⟨B, bound⟩, ?_⟩
  have hb₁ := isBoundedUnder_of_eventually_le
    ((eventually_ge_atTop 0).mono fun t ht => (bound t ht).1)
  have hb₂ := isBoundedUnder_of_eventually_le
    ((eventually_ge_atTop 0).mono fun t ht => (bound t ht).2)
  have hn₁ := (eventually_ge_atTop 0).mono fun t ht => (hz t ht).1
  have hn₂ := (eventually_ge_atTop 0).mono fun t ht => (hz t ht).2
  have hl₁ := le_limsup_of_frequently_le hn₁.frequently hb₁
  have hl₂ := le_limsup_of_frequently_le hn₂.frequently hb₂
  have ha := interval_limsup_bound hest₁ hβ₁ hγ₁.toIsClassK (hu₁.nonneg hU)
    (fun t ht => (hz t ht).1) hb₂ hl₂
  have hb := interval_limsup_bound hest₂ hβ₂ hγ₂.toIsClassK (hu₂.nonneg hU)
    (fun t ht => (hz t ht).2) hb₁ hl₁
  obtain ⟨hg₁, hg₂⟩ := small_gain_bounds hγ₁.toIsClassK hγ₂.toIsClassK hgain
    hl₁ hl₂ (hu₁.nonneg hU) ha hb
  constructor
  · intro hzero
    simp only [hzero, hu₁.zero_eq, hu₂.zero_eq, hγ₁.zero_eq, hγ₂.zero_eq, max_self] at hg₁ hg₂
    exact ⟨tendsto_order.mpr ⟨fun _ h => hn₁.mono fun _ hn => h.trans_le hn,
      fun _ h => eventually_lt_of_limsup_lt (hg₁.trans_lt h) hb₁⟩,
      tendsto_order.mpr ⟨fun _ h => hn₂.mono fun _ hn => h.trans_le hn,
      fun _ h => eventually_lt_of_limsup_lt (hg₂.trans_lt h) hb₂⟩⟩
  · intro G₁ G₂ ε hε
    have he₁ := eventually_lt_of_limsup_lt (hg₁.trans_lt (lt_add_of_pos_right G₁ hε)) hb₁
    have he₂ := eventually_lt_of_limsup_lt (hg₂.trans_lt (lt_add_of_pos_right G₂ hε)) hb₂
    obtain ⟨T, hT⟩ := eventually_atTop.mp (he₁.and he₂)
    exact ⟨max 0 T, le_max_left _ _, fun t ht =>
      let h := hT t ((le_max_right _ _).trans ht)
      ⟨h.1.le, h.2.le⟩⟩

end Papers.CompositionalStability
