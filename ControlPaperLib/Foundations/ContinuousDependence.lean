import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Foundations.GronwallAndComparison
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Dependence of forward solutions and finite escape time

The comparison estimates hold in any real normed space. For finite escape we use
compactness of closed balls to obtain a uniform local existence time on each ball.
-/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Set Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {x y : ℝ → E} {x₀ y₀ : E} {T : ℝ} {S : Set E} {L : ℝ≥0}

private theorem continuous_of_solution {s : Set ℝ} (hx : IsForwardSolutionOn f x₀ s x) :
    ContinuousOn x s :=
  fun t ht => (hx.2 t ht).continuousWithinAt

private theorem comparison_on_Icc {a b ε : ℝ} {g : E → E}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (f (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (g (y t)) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, ‖f (x t) - g (y t)‖ ≤ L * ‖x t - y t‖ + ε) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound ‖x a - y a‖ L ε (t - a) := by
  have hd := fun t ht => (hx t ht).fun_sub (hy t ht)
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hd t ht).continuousWithinAt) _ le_rfl
  · exact fun t ht => hbound t (Ico_subset_Icc_self ht)
  · exact fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

/-- Lipschitz dependence on initial data for two trajectories in the same set. -/
theorem initial_data_estimate (hf : LipschitzOnWith L f S)
    (hx : IsForwardSolutionOn f x₀ (Icc 0 T) x) (hy : IsForwardSolutionOn f y₀ (Icc 0 T) y)
    (hxs : MapsTo x (Icc 0 T) S) (hys : MapsTo y (Icc 0 T) S) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ Real.exp (L * t) * ‖x 0 - y 0‖ := by
  intro t ht
  have h := comparison_on_Icc (L := L) (ε := 0) hx.2 hy.2
    (fun _ hs => by rw [add_zero]; exact hf.norm_sub_le (hxs hs) (hys hs)) t ht
  simpa only [sub_zero, gronwallBound_ε0, mul_comm ‖x 0 - y 0‖] using h

/-- Solutions in a common Lipschitz region with the same initial data agree. -/
theorem forward_solution_unique (hf : LipschitzOnWith L f S)
    (hx : IsForwardSolutionOn f x₀ (Icc 0 T) x) (hy : IsForwardSolutionOn f x₀ (Icc 0 T) y)
    (hxs : MapsTo x (Icc 0 T) S) (hys : MapsTo y (Icc 0 T) S) : EqOn x y (Icc 0 T) := by
  intro t ht
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [hx.1, hy.1, sub_self, norm_zero, mul_zero] using
    initial_data_estimate hf hx hy hxs hys t ht

section Parameters

variable {P : Type*} [NormedAddCommGroup P] {F : E → P → E} {p q : P} {c : ℝ}

private theorem integral_exp_mul {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (k * s)) = (Real.exp (k * t) - 1) / k := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (k * u) / k) (Real.exp (k * s)) s := by
    simpa only [id, mul_one, mul_div_cancel_right₀ _ hk] using
      (((hasDerivAt_id s).const_mul k).exp.div_const k)
  have hc : Continuous (fun s : ℝ => Real.exp (k * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t), mul_zero, Real.exp_zero, sub_div]

/-- The parameter error needs to be controlled only along the first trajectory.
The integral formula also applies when the state Lipschitz constant vanishes. -/
theorem parameter_estimate_integral (hf : LipschitzOnWith L (fun z => F z q) S)
    (hx : IsForwardSolutionOn (fun z => F z p) x₀ (Icc 0 T) x)
    (hy : IsForwardSolutionOn (fun z => F z q) x₀ (Icc 0 T) y)
    (hxs : MapsTo x (Icc 0 T) S) (hys : MapsTo y (Icc 0 T) S)
    (hp : ∀ t ∈ Icc 0 T, ‖F (x t) p - F (x t) q‖ ≤ c * ‖p - q‖) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ c * (∫ s in (0 : ℝ)..t, Real.exp (L * s)) * ‖p - q‖ := by
  intro t ht
  have h := comparison_on_Icc (f := fun z => F z p) (g := fun z => F z q)
    (x := x) (y := y) (L := L) (ε := c * ‖p - q‖) hx.2 hy.2
    (fun s hs => (norm_sub_le_norm_sub_add_norm_sub _ (F (x s) q) _).trans
      ((add_le_add (hp s hs) (hf.norm_sub_le (hxs hs) (hys hs))).trans_eq (add_comm _ _))) t ht
  rw [hx.1, hy.1, sub_self, norm_zero, sub_zero] at h
  apply h.trans_eq
  by_cases hL : (L : ℝ) = 0
  · simp [hL, gronwallBound_K0, intervalIntegral.integral_const]
    ring
  · rw [gronwallBound_of_K_ne_0 hL, integral_exp_mul hL]
    ring

/-- The sharp parameter estimate for a positive state Lipschitz constant. -/
theorem parameter_estimate (hL : 0 < L) (hf : LipschitzOnWith L (fun z => F z q) S)
    (hx : IsForwardSolutionOn (fun z => F z p) x₀ (Icc 0 T) x)
    (hy : IsForwardSolutionOn (fun z => F z q) x₀ (Icc 0 T) y)
    (hxs : MapsTo x (Icc 0 T) S) (hys : MapsTo y (Icc 0 T) S)
    (hp : ∀ t ∈ Icc 0 T, ‖F (x t) p - F (x t) q‖ ≤ c * ‖p - q‖) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ c / L * (Real.exp (L * t) - 1) * ‖p - q‖ := by
  intro t ht
  apply (parameter_estimate_integral hf hx hy hxs hys hp t ht).trans_eq
  rw [integral_exp_mul (NNReal.coe_pos.mpr hL).ne']
  ring

/-- A zero state Lipschitz constant gives linear growth of the parameter error. -/
theorem parameter_estimate_zero (hf : LipschitzOnWith 0 (fun z => F z q) S)
    (hx : IsForwardSolutionOn (fun z => F z p) x₀ (Icc 0 T) x)
    (hy : IsForwardSolutionOn (fun z => F z q) x₀ (Icc 0 T) y)
    (hxs : MapsTo x (Icc 0 T) S) (hys : MapsTo y (Icc 0 T) S)
    (hp : ∀ t ∈ Icc 0 T, ‖F (x t) p - F (x t) q‖ ≤ c * ‖p - q‖) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ c * t * ‖p - q‖ := by
  intro t ht
  simpa [intervalIntegral.integral_const] using parameter_estimate_integral hf hx hy hxs hys hp t ht

end Parameters

section Continuation

/-- Maximality among forward solutions with the same past, on a finite half-open interval. -/
def IsMaximalForwardSolution (f : E → E) (x₀ : E) (T : ℝ) (x : ℝ → E) : Prop :=
  0 < T ∧ IsForwardSolutionOn f x₀ (Ico 0 T) x ∧
    ¬ ∃ U > T, ∃ y, IsForwardSolutionOn f x₀ (Ico 0 U) y ∧ EqOn y x (Ico 0 T)

private theorem unique_on_segment {a b : ℝ} (hf : LocallyLipschitz f)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (f (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (f (y t)) (Icc a b) t)
    (h : x a = y a) : EqOn x y (Icc a b) := by
  have cx : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn cx).union
    (isCompact_Icc.image_of_continuousOn cy)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitzOn
  intro t ht
  have he := comparison_on_Icc (L := K) (ε := 0) hx hy (fun s hs => by
    rw [add_zero]
    exact hK.norm_sub_le (Or.inl (mem_image_of_mem x hs)) (Or.inr (mem_image_of_mem y hs))) t ht
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [h, sub_self, norm_zero, gronwallBound_ε0_δ0] using he

private theorem extend_on_overlap {a U : ℝ} (hf : LocallyLipschitz f)
    (hx : IsForwardSolutionOn f x₀ (Ico 0 T) x) (ha : a ∈ Ico 0 T)
    (hya : y a = x a)
    (hy : ∀ t ∈ Icc a U, HasDerivWithinAt y (f (y t)) (Icc a U) t) :
    ∃ z, IsForwardSolutionOn f x₀ (Icc 0 U) z ∧ EqOn z x (Ico 0 T) := by
  let z := fun t => if t < T then x t else y t
  have hzx : EqOn z x (Ico 0 T) := fun _ ht => ite_eq_left ht.2
  have hzy : EqOn z y (Icc a U) := by
    intro t ht
    by_cases htT : t < T
    · have hsub : Icc a t ⊆ Ico 0 T := fun _ hs => ⟨ha.1.trans hs.1, hs.2.trans_lt htT⟩
      rw [hzx (hsub (right_mem_Icc.mpr ht.1))]
      exact unique_on_segment (a := a) (b := t) (x := x) (y := y) hf
        (fun s hs => (hx.2 s (hsub hs)).mono hsub)
        (fun s hs => (hy s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc le_rfl ht.2))
        hya.symm (right_mem_Icc.mpr ht.1)
    · exact ite_eq_right htT
  refine ⟨z, ⟨(hzx (left_mem_Ico.mpr (ha.1.trans_lt ha.2))).trans hx.1, ?_⟩, hzx⟩
  intro t ht
  rcases lt_or_ge t T with h | h
  · have hmem : t ∈ Ico 0 T := ⟨ht.1, h⟩
    rw [hzx hmem]
    apply ((hx.2 t hmem).congr_of_mem (fun _ hs => hzx hs) hmem).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T, Iio_mem_nhds h, fun _ hs => ⟨hs.2.1, hs.1⟩⟩
  · have hat := ha.2.trans_le h
    have hmem : t ∈ Icc a U := ⟨hat.le, ht.2⟩
    rw [hzy hmem]
    apply ((hy t hmem).congr_of_mem (fun _ hs => hzy hs) hmem).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi a, Ioi_mem_nhds hat, fun _ hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩

variable [ProperSpace E]

/-- Returning to a fixed ball arbitrarily close to the endpoint suffices for continuation.
Picard–Lindelöf on a larger ball gives the same lifespan for every such return. -/
theorem exists_extension_of_frequently_bounded (hf : LocallyLipschitz f) (hT : 0 < T)
    (hx : IsForwardSolutionOn f x₀ (Ico 0 T) x) {R : ℝ}
    (hb : ∃ᶠ t in 𝓝[<] T, ‖x t‖ ≤ R) :
    ∃ U > T, ∃ y, IsForwardSolutionOn f x₀ (Icc 0 U) y ∧ EqOn y x (Ico 0 T) := by
  let r := R.toNNReal
  have hc := isCompact_closedBall (0 : E) ((r + 1 : ℝ≥0) : ℝ)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitzOn
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let B := C.toNNReal + 1
  have hB : 0 < (B : ℝ) := by positivity
  let δ := (B : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hB
  obtain ⟨a, ⟨ha, haδ⟩, hxa⟩ := frequently_iff.mp hb
    (inter_mem (Ico_mem_nhdsLT hT) (Ioo_mem_nhdsLT (sub_lt_self T hδ)))
  have hU : T < a + δ := sub_lt_iff_lt_add.mp haδ.1
  let t₀ : Icc a (a + δ) := ⟨a, left_mem_Icc.mpr (le_add_of_nonneg_right hδ.le)⟩
  have hpic : IsPicardLindelof (fun _ => f) t₀ 0 (r + 1) r B K := by
    apply IsPicardLindelof.of_time_independent _ hK
    · change (B : ℝ) * max (a + δ - a) (a - a) ≤ _
      rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le,
        show (B : ℝ) * δ = 1 from mul_inv_cancel₀ hB.ne', NNReal.coe_add, NNReal.coe_one,
        add_sub_cancel_left]
    · intro z hz
      exact (hC z hz).trans ((Real.le_coe_toNNReal C).trans
        (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)))
  have hball : x a ∈ closedBall (0 : E) (r : ℝ) := by
    rw [mem_closedBall, dist_zero_right]
    exact hxa.trans (Real.le_coe_toNNReal R)
  obtain ⟨y, hya, hy⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt hball
  exact ⟨a + δ, hU, extend_on_overlap hf hx ha hya hy⟩

/-- A bounded solution is uniformly continuous and extends to its left limit at the
endpoint, where the differential equation still holds with a left derivative. -/
theorem bounded_solution_endpoint (hf : LocallyLipschitz f) (hT : 0 < T)
    (hx : IsForwardSolutionOn f x₀ (Ico 0 T) x) {R : ℝ} (hb : ∀ t ∈ Ico 0 T, ‖x t‖ ≤ R) :
    UniformContinuousOn x (Ico 0 T) ∧ ∃ y, IsForwardSolutionOn f x₀ (Icc 0 T) y ∧
      EqOn y x (Ico 0 T) ∧ Tendsto x (𝓝[<] T) (𝓝 (y T)) ∧
      HasDerivWithinAt y (f (y T)) (Iic T) T := by
  have hfreq : ∃ᶠ t in 𝓝[<] T, ‖x t‖ ≤ R :=
    (eventually_of_mem (Ico_mem_nhdsLT hT) hb).frequently
  obtain ⟨U, hU, y, hy, heq⟩ := exists_extension_of_frequently_bounded hf hT hx hfreq
  have hsub : Icc 0 T ⊆ Icc 0 U := Icc_subset_Icc le_rfl hU.le
  have hyT : IsForwardSolutionOn f x₀ (Icc 0 T) y :=
    ⟨hy.1, fun t ht => (hy.2 t (hsub ht)).mono hsub⟩
  have hleft := (hyT.2 T (right_mem_Icc.mpr hT.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (continuous_of_solution hyT)
  refine ⟨(huc.mono Ico_subset_Icc_self).congr heq, y, hyT, heq, ?_, hleft⟩
  exact (hleft.continuousWithinAt.mono Iio_subset_Iic_self).tendsto.congr'
    (eventually_of_mem (Ico_mem_nhdsLT hT) (fun _ ht => heq ht))

/-- At a finite maximal forward time the trajectory eventually leaves every closed ball. -/
theorem IsMaximalForwardSolution.tendsto_norm_atTop (hx : IsMaximalForwardSolution f x₀ T x)
    (hf : LocallyLipschitz f) : Tendsto (fun t => ‖x t‖) (𝓝[<] T) atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  by_contra h
  have hfreq : ∃ᶠ t in 𝓝[<] T, ‖x t‖ ≤ R :=
    (show ∃ᶠ t in 𝓝[<] T, ¬ R ≤ ‖x t‖ from not_eventually.mp h).mono (fun _ ht => (not_le.mp ht).le)
  obtain ⟨U, hU, y, hy, heq⟩ := exists_extension_of_frequently_bounded hf hx.1 hx.2.1 hfreq
  exact hx.2.2 ⟨U, hU, y, ⟨hy.1, fun t ht =>
    (hy.2 t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩, heq⟩

/-- A solution that cannot be continued past a finite time is unbounded. -/
theorem IsMaximalForwardSolution.unbounded (hx : IsMaximalForwardSolution f x₀ T x)
    (hf : LocallyLipschitz f) : ∀ M : ℝ, ∃ t ∈ Ico 0 T, M < ‖x t‖ := by
  intro M
  exact ((eventually_mem_set.mpr (Ico_mem_nhdsLT hx.1)).and
    ((hx.tendsto_norm_atTop hf).eventually (eventually_gt_atTop M))).exists

end Continuation

section QuadraticEscape

/-- The trajectory of the scalar equation `x' = x²` with initial state one, used for `t < 1`. -/
noncomputable def quadraticEscape (t : ℝ) : ℝ := 1 / (1 - t)

/-- The explicit quadratic trajectory solves the initial value problem up to time one. -/
theorem quadraticEscape_solution :
    IsForwardSolutionOn (fun z : ℝ => z ^ 2) 1 (Ico 0 1) quadraticEscape := by
  refine ⟨by simp [quadraticEscape], fun t ht => ?_⟩
  have hd := ((hasDerivAt_id' t).const_sub 1).inv (sub_pos.mpr ht.2).ne'
  unfold quadraticEscape
  simpa only [one_div, inv_pow, Pi.inv_def, neg_neg] using
    hd.hasDerivWithinAt (s := Ico 0 1)

/-- The norm diverges as time approaches one from below. -/
theorem quadraticEscape_tendsto :
    Tendsto (fun t => |quadraticEscape t|) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin (fun t ht => sub_pos.mpr (show t < 1 from ht))⟩
    have hc : Continuous (fun t : ℝ => 1 - t) := by fun_prop
    simpa only [sub_self] using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  have ht : Tendsto quadraticEscape (𝓝[<] 1) atTop := by
    unfold quadraticEscape
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h
  exact tendsto_atTop_mono' _ (Eventually.of_forall fun _ => le_abs_self _) ht

/-- No choice of a value at time one makes the explicit trajectory continuous there. -/
theorem quadraticEscape_no_continuous_extension :
    ¬ ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 1) ∧ EqOn y quadraticEscape (Ico 0 1) := by
  rintro ⟨y, hy, heq⟩
  have h : Tendsto quadraticEscape (𝓝[<] 1) (𝓝 (y 1)) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT zero_lt_one]
    exact ((hy 1 (right_mem_Icc.mpr zero_le_one)).mono Ico_subset_Icc_self).tendsto.congr'
      (eventually_of_mem self_mem_nhdsWithin (fun _ ht => heq ht))
  exact not_tendsto_nhds_of_tendsto_atTop quadraticEscape_tendsto _ h.abs

/-- Uniqueness before the singularity rules out every solution on the closed interval. -/
theorem quadraticEscape_no_solution :
    ¬ ∃ y, IsForwardSolutionOn (fun z : ℝ => z ^ 2) 1 (Icc 0 1) y := by
  rintro ⟨y, hy⟩
  refine quadraticEscape_no_continuous_extension ⟨y, continuous_of_solution hy, ?_⟩
  intro t ht
  have hf : LocallyLipschitz (fun z : ℝ => z ^ 2) :=
    (show ContDiff ℝ 1 (fun z : ℝ => z ^ 2) from contDiff_id.pow 2).locallyLipschitz
  have hsub : Icc 0 t ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right ht.2
  have hsub' := hsub.trans Ico_subset_Icc_self
  exact unique_on_segment (x := y) (y := quadraticEscape) (a := 0) (b := t) hf
    (fun s hs => (hy.2 s (hsub' hs)).mono hsub')
    (fun s hs => (quadraticEscape_solution.2 s (hsub hs)).mono hsub)
    (hy.1.trans quadraticEscape_solution.1.symm) (right_mem_Icc.mpr ht.1)

/-- The maximal forward interval for the quadratic initial value problem is exactly `[0,1)`. -/
theorem quadraticEscape_maximal :
    IsMaximalForwardSolution (fun z : ℝ => z ^ 2) 1 1 quadraticEscape := by
  refine ⟨zero_lt_one, quadraticEscape_solution, ?_⟩
  rintro ⟨U, hU, y, hy, _⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ Ico 0 U := Icc_subset_Ico_right hU
  exact quadraticEscape_no_solution ⟨y, hy.1, fun t ht => (hy.2 t (hsub ht)).mono hsub⟩

end QuadraticEscape

end ControlPaperLib.Foundations
