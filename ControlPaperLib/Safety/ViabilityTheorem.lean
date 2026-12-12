import Mathlib
import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Foundations.NagumoAndInvariance
import ControlPaperLib.Foundations.ContinuousDependence

/-! # Contingent cones and viability

The cone uses positive time steps. Nagumo's criterion concerns solutions on their
interval of existence. For inclusions we work with global trajectories on the
positive half-line and impose the differential inclusion almost everywhere.

For Haddad’s theorem, the approximations satisfy estimates on all secants.
An affine continuation at a contact point preserves these estimates. Compactness
first gives a maximal continuation time and then a global limiting path. Separation
by continuous linear functionals identifies the derivative at its points of
existence. The same estimates give closedness of the viability kernel.

Reference: J.-P. Aubin, *Viability Theory*, Birkhäuser, 1991.
-/

set_option autoImplicit false

namespace ControlPaperLib.Safety

open Set Filter Metric MeasureTheory ControlPaperLib.Foundations
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {a v : E} {x : ℝ → E} {f : E → E} {F : E → Set E}

/-- Bouligand's contingent cone, in the sequential formulation. -/
def contingentCone (K : Set E) (a : E) : Set E :=
  {v | ∃ (h : ℕ → ℝ) (w : ℕ → E), Tendsto h atTop (𝓝[>] 0) ∧
    Tendsto w atTop (𝓝 v) ∧ ∀ n, a + h n • w n ∈ K}

private theorem cone_of_slope {s : ℝ} (hs : 0 < s) (hx : MapsTo x (Icc 0 s) K)
    (hd : HasDerivWithinAt x v (Icc 0 s) 0) : v ∈ contingentCone K (x 0) := by
  have h := hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem (left_mem_Ico.mpr hs))
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp h
  obtain ⟨u, hu, hm⟩ := exists_seq_forall_of_frequently
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hs)).frequently
  refine ⟨u, _, hu, ht.comp hu, fun n => ?_⟩
  change x 0 + u n • slope x 0 (u n) ∈ K
  rw [slope_def_module, sub_zero, smul_inv_smul₀ (hm n).1.ne', add_sub_cancel]
  exact hx (Ioc_subset_Icc_self (hm n))

section Nagumo

variable [FiniteDimensional ℝ E]

private theorem local_segment (hf : LocallyLipschitz f) (a : E) :
    ∃ T > (0 : ℝ), ∃ x, IsForwardSolutionOn f a (Icc 0 T) x := by
  have hc := isCompact_closedBall a 1
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitzOn
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let B := C.toNNReal + 1
  have hB : 0 < (B : ℝ) := by positivity
  let T := (B : ℝ)⁻¹
  have hT : 0 < T := inv_pos.mpr hB
  let z : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
  have hp : IsPicardLindelof (fun _ => f) z a 1 0 B L := by
    apply IsPicardLindelof.of_time_independent _ (by simpa using hL)
    · change (B : ℝ) * max (T - 0) (0 - 0) ≤ _
      simp [max_eq_left hT.le, show (B : ℝ) * T = 1 from mul_inv_cancel₀ hB.ne']
    · intro y hy
      exact (hC y (by simpa using hy)).trans ((Real.le_coe_toNNReal _).trans
        (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨y, h₀, hy⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (mem_closedBall_self (by simp))
  exact ⟨T, hT, y, h₀, hy⟩

/- A contingent direction supplies a sequence of good steps. The lower right
Dini derivative suffices for the comparison principle. -/
omit [FiniteDimensional ℝ E] in
private theorem distance_slope {p : E} {t r : ℝ}
    (hp : infDist (x t) K = dist (x t) p) (hv : v ∈ contingentCone K p)
    (hd : HasDerivWithinAt x (f (x t)) (Ioi t) t) (hr : ‖f (x t) - v‖ < r) :
    ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (infDist (x z) K - infDist (x t) K) < r := by
  obtain ⟨h, w, hh, hw, hm⟩ := hv
  have hpos : ∀ᶠ n in atTop, 0 < h n := hh.eventually self_mem_nhdsWithin
  have hz : Tendsto (fun n => t + h n) atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun n hn => lt_add_of_pos_right _ hn⟩
    simpa using (tendsto_const_nhds (x := t)).add (tendsto_nhds_of_tendsto_nhdsWithin hh)
  have hs := ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd).comp hz
  apply hz.frequently
  apply Eventually.frequently
  filter_upwards [hpos, (hs.sub hw).norm.eventually_lt_const hr] with n hn hlt
  change ‖slope x t (t + h n) - w n‖ < r at hlt
  rw [add_sub_cancel_left, inv_mul_lt_iff₀ hn, sub_lt_iff_lt_add, hp]
  apply (infDist_le_dist_of_mem (hm n)).trans_lt
  rw [dist_eq_norm, dist_eq_norm, show x (t + h n) - (p + h n • w n) =
      h n • (slope x t (t + h n) - w n) + (x t - p) by
    rw [smul_sub, slope_def_module, add_sub_cancel_left, smul_inv_smul₀ hn.ne']
    abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, Real.norm_of_nonneg hn.le]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hlt hn) _

private theorem invariant_segment (hf : LocallyLipschitz f) (hK : IsClosed K)
    (htan : ∀ p ∈ K, f p ∈ contingentCone K p) : IsForwardInvariantSegment f K := by
  intro a ha T hT x hx
  have hc : ContinuousOn x (Icc 0 T) := fun s hs => (hx.2 s hs).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.sub (continuousOn_const (c := a)))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall a (R + R)) hf.locallyLipschitzOn
  let d := fun t => infDist (x t) K
  have hd : ContinuousOn d (Icc 0 T) := (continuous_infDist_pt K).comp_continuousOn hc
  have h₀ : d 0 ≤ 0 := by simp [d, hx.1, infDist_zero_of_mem ha]
  have hs (t : ℝ) (ht : t ∈ Ico 0 T) (r : ℝ) (hr : L * d t < r) :
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (d z - d t) < r := by
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨p, hp, he⟩ := hK.exists_infDist_eq_dist ⟨a, ha⟩ (x t)
    have hb : dist (x t) a ≤ R := by rw [dist_eq_norm]; exact hR t ht'
    have hbp : dist p a ≤ R + R := by
      apply (dist_triangle p (x t) a).trans
      rw [dist_comm p, ← he]
      exact add_le_add ((infDist_le_dist_of_mem ha).trans hb) hb
    have hbx : dist (x t) a ≤ R + R := hb.trans
      (le_add_of_nonneg_right (dist_nonneg.trans hb))
    apply distance_slope (f := f) he (htan p hp)
      ((hx.2 t ht').mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht))
    apply (hL.norm_sub_le (mem_closedBall.mpr hbx) (mem_closedBall.mpr hbp)).trans_lt
    rwa [← dist_eq_norm, ← he]
  intro t ht
  have hg := le_gronwallBound_of_liminf_deriv_right_le (K := L) (ε := 0)
    hd hs h₀ (fun _ _ => le_add_of_nonneg_right le_rfl) t ht
  rw [gronwallBound_ε0_δ0] at hg
  exact (hK.mem_iff_infDist_zero ⟨a, ha⟩).mpr (le_antisymm hg infDist_nonneg)

/-- Nagumo's criterion on every finite interval of existence, without a growth bound. -/
theorem nagumo_iff (hf : LocallyLipschitz f) (hK : IsClosed K) :
    IsForwardInvariantSegment f K ↔ ∀ p ∈ K, f p ∈ contingentCone K p := by
  refine ⟨fun hi p hp => ?_, invariant_segment hf hK⟩
  obtain ⟨T, hT, y, hy⟩ := local_segment hf p
  have h := cone_of_slope (x := y) hT (fun {s} hs => hi p hp T hT y hy s hs)
    (hy.2 0 (left_mem_Icc.mpr hT.le))
  rwa [hy.1] at h

/-- In particular, every global solution from the constraint remains in it. -/
theorem nagumo_global (hf : LocallyLipschitz f) (hK : IsClosed K)
    (htan : ∀ p ∈ K, f p ∈ contingentCone K p) : IsForwardInvariant f K := by
  intro a ha x hx t ht
  exact (nagumo_iff hf hK).mpr htan a ha (t + 1) (by linarith) x
    ⟨hx.1, fun s hs => (hx.2 s hs.1).mono Icc_subset_Ici_self⟩ t ⟨ht, by linarith⟩

/-- For complete forward dynamics, one may equivalently quantify only over
global solutions. Existence is only required for initial states in the constraint. -/
theorem nagumo_global_iff (hf : LocallyLipschitz f) (hK : IsClosed K)
    (hex : ∀ a ∈ K, ∃ x, IsForwardSolutionOn f a (Ici 0) x) :
    IsForwardInvariant f K ↔ ∀ p ∈ K, f p ∈ contingentCone K p := by
  refine ⟨fun hi p hp => ?_, nagumo_global hf hK⟩
  obtain ⟨x, hx⟩ := hex p hp
  have h := cone_of_slope (x := x) zero_lt_one
    (fun {s} hs => hi p hp x hx s hs.1) ((hx.2 0 self_mem_Ici).mono Icc_subset_Ici_self)
  rwa [hx.1] at h

end Nagumo

/-- Upper semicontinuity, nonempty compact convex values and linear growth. -/
def IsMarchaud (F : E → Set E) : Prop :=
  UpperHemicontinuous F ∧ (∀ p, (F p).Nonempty ∧ IsCompact (F p) ∧ Convex ℝ (F p)) ∧
    ∃ c ≥ (0 : ℝ), ∀ p, ∀ w ∈ F p, ‖w‖ ≤ c * (1 + ‖p‖)

/-- A global solution in the constraint, Lipschitz on every compact time interval. -/
def IsViableSolution (F : E → Set E) (K : Set E) (a : E) (x : ℝ → E) : Prop :=
  x 0 = a ∧ MapsTo x (Ici 0) K ∧
    (∀ T ≥ (0 : ℝ), ∃ L, LipschitzOnWith L x (Icc 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      HasDerivAt x (deriv x t) t ∧ deriv x t ∈ F (x t)

/-- A viable solution exists from every state in the constraint. -/
def IsViable (F : E → Set E) (K : Set E) : Prop :=
  ∀ a ∈ K, ∃ x, IsViableSolution F K a x

/-- Initial states with at least one global solution staying in the constraint. -/
def viabilityKernel (F : E → Set E) (K : Set E) : Set E :=
  {a ∈ K | ∃ x, IsViableSolution F K a x}

private theorem support_mem (hF : IsMarchaud F) {p v : E}
    (h : ∀ (l : E →L[ℝ] ℝ) (b : ℝ) (r : ℝ), 0 < r →
      (∀ y ∈ ball p r, ∀ w ∈ F y, l w ≤ b) → l v ≤ b) : v ∈ F p := by
  by_contra hv
  obtain ⟨l, b, hb, hvb⟩ := geometric_hahn_banach_closed_point
    (hF.2.1 p).2.2 (hF.2.1 p).2.1.isClosed hv
  have he := hF.1.forall_isOpen p (l ⁻¹' Iio b) (isOpen_Iio.preimage l.continuous)
    (fun w hw => hb w hw)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp he
  exact hvb.not_ge (h l b r hr fun y hy w hw => (show l w < b from hr' hy hw).le)

private theorem scalar_increment (hx : IsViableSolution F K a x)
    {s t b : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (l : E →L[ℝ] ℝ)
    (hb : ∀ u ∈ Icc s t, ∀ w ∈ F (x u), l w ≤ b) :
    l (x t - x s) ≤ (t - s) * b := by
  obtain ⟨L, hL⟩ := hx.2.2.1 t (hs.trans ht)
  have hac : AbsolutelyContinuousOnInterval (l ∘ x) s t := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ‖l‖₊ * L)
    rw [uIcc_of_le ht]
    exact l.lipschitzWith.comp_lipschitzOnWith (hL.mono (Icc_subset_Icc hs le_rfl))
  have he : deriv (l ∘ x) ≤ᵐ[volume.restrict (Icc s t)] fun _ => b := by
    change ∀ᵐ u ∂volume.restrict (Icc s t), deriv (l ∘ x) u ≤ b
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2] with u hu hut
    obtain ⟨hd, hm⟩ := hu (hs.trans hut.1)
    rw [(l.hasFDerivAt.comp_hasDerivAt u hd).deriv]
    exact hb u hut _ hm
  have hi := intervalIntegral.integral_mono_ae_restrict ht hac.intervalIntegrable_deriv
    intervalIntegrable_const he
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hi
  rwa [map_sub]

private theorem dist_increment (hx : IsViableSolution F K a x)
    {s t b : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : ∀ u ∈ Icc s t, ∀ w ∈ F (x u), ‖w‖ ≤ b) :
    dist (x t) (x s) ≤ (t - s) * b := by
  obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (x t - x s)
  change l (x t - x s) = ‖x t - x s‖ at he
  rw [dist_eq_norm, ← he]
  apply scalar_increment hx hs ht
  intro u hu w hw
  exact (le_abs_self _).trans ((l.le_opNorm w).trans
    ((mul_le_of_le_one_left (norm_nonneg w) hl).trans (hb u hu w hw)))

private theorem slope_bound {s t b : ℝ} (ht : s < t) (l : E →L[ℝ] ℝ)
    (h : l (x t - x s) ≤ (t - s) * b) : l (slope x s t) ≤ b := by
  rw [slope_def_module, map_smul, smul_eq_mul, inv_mul_le_iff₀ (sub_pos.mpr ht)]
  exact h

private theorem initial_tangent [FiniteDimensional ℝ E] (hF : IsMarchaud F)
    (hx : IsViableSolution F K a x) : (F a ∩ contingentCone K a).Nonempty := by
  obtain ⟨L, hL⟩ := hx.2.2.1 1 zero_le_one
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope x 0 t ∈ closedBall (0 : E) L := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [mem_closedBall, dist_zero_right, slope_def_module, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ht.1).le, inv_mul_le_iff₀ ht.1, mul_comm]
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos ht.1] using
      hL.norm_sub_le (Ioc_subset_Icc_self ht) (left_mem_Icc.mpr zero_le_one)
  obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : E) L).exists_mapClusterPt_of_frequently
    he.frequently
  obtain ⟨u, hvu, hu⟩ := hv.exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT zero_lt_one)))
  have hlim := hu.comp (tendsto_add_atTop_nat N)
  have hsl := hvu.comp (tendsto_add_atTop_nat N)
  rw [← hx.1]
  refine ⟨v, support_mem hF ?_, _, _, hlim, hsl, fun n => ?_⟩
  · intro l b r hr hb
    apply le_of_tendsto (l.continuous.continuousAt.tendsto.comp hsl)
    have ht := hL.continuousOn 0 (left_mem_Icc.mpr zero_le_one)
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ ball (x 0) r :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem (left_mem_Ico.mpr zero_lt_one))
        (ht (ball_mem_nhds _ hr))
    obtain ⟨δ, hδ, hδ'⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hnear
    filter_upwards [hlim.eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT hδ))] with n hn
    apply slope_bound hn.1
    apply scalar_increment hx le_rfl hn.1.le
    intro t h
    rcases h.1.eq_or_lt with h₀ | h₀
    · exact hb _ (by rw [← h₀]; exact mem_ball_self hr)
    · exact hb _ (hδ' ⟨h₀, h.2.trans hn.2⟩)
  · change x 0 + u (n + N) • slope x 0 (u (n + N)) ∈ K
    have hn := hN _ (Nat.le_add_left N n)
    rw [slope_def_module, sub_zero, smul_inv_smul₀ hn.1.ne', add_sub_cancel]
    exact hx.2.1 hn.1.le

/- The common radius and speed bounds give compactness on the entire half-line.
A stopped clock g(t) = min(t,T) lets us pass to a limit of terminal times without
an evaluation at a moving point. -/
private noncomputable def radius (R C t : ℝ) := R * Real.exp (C * t)

private noncomputable def speed (R C t : ℝ) := C * radius R C t

variable {R C ε T : ℝ}

private theorem radius_mono (hR : 0 ≤ R) (hC : 0 ≤ C) : Monotone (radius R C) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hC)) hR

private theorem speed_mono (hR : 0 ≤ R) (hC : 0 ≤ C) : Monotone (speed R C) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (radius_mono hR hC h) hC

private theorem speed_nonneg (hR : 0 ≤ R) (hC : 0 ≤ C) (t : ℝ) : 0 ≤ speed R C t :=
  mul_nonneg hC (mul_nonneg hR (Real.exp_pos _).le)

private theorem radius_step (hR : 0 ≤ R) (s t : ℝ) :
    radius R C s + (t - s) * speed R C s ≤ radius R C t := by
  unfold speed radius
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (C * (t - s)))
    (mul_nonneg hR (Real.exp_pos (C * s)).le)
  rw [mul_assoc R _ (Real.exp _), ← Real.exp_add, show C * s + C * (t - s) = C * t by ring] at h
  exact le_trans (by apply le_of_eq; ring) h

/- A local upper bound on a linear functional of the velocity also bounds the
corresponding increment. The strict radius condition is stable under convergence
at the two fixed times s and t. -/
private structure Approx (F : E → Set E) (K : Set E) (R C : ℝ)
    (g : ℝ → ℝ) (ε : ℝ) (x : ℝ → E) : Prop where
  bound : ∀ t ≥ 0, 1 + ‖x t‖ ≤ radius R C t
  near : ∀ t ≥ 0, infDist (x t) K ≤ ε
  dist_le : ∀ s ≥ 0, ∀ t ≥ s, dist (x t) (x s) ≤ (g t - g s) * speed R C t
  support : ∀ s ≥ 0, ∀ t ≥ s, ∀ (l : E →L[ℝ] ℝ) (b : ℝ) (p : E) (r : ℝ),
    (∀ y ∈ ball p r, ∀ w ∈ F y, l w ≤ b) →
    dist (x s) p + (t - s) * speed R C t + ε < r →
    l (x t - x s) ≤ (g t - g s) * (b + ‖l‖ * ε)

/- Tychonoff compactness gives a common cluster point at all times. Passing
the distance estimates to that point retains the local Lipschitz constants. -/
private theorem approx_limit [FiniteDimensional ℝ E]
    {u : ℕ → ℝ → E} {g : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {k : ℝ → ℝ}
    (hu : ∀ n, Approx F K R C (g n) (d n) (u n))
    (hg : ∀ t ≥ 0, Tendsto (fun n => g n t) atTop (𝓝 (k t)))
    (hd : Tendsto d atTop (𝓝 ε)) :
    ∃ y, Approx F K R C k ε y ∧
      ∀ t ≥ 0, MapClusterPt (y t) atTop (fun n => u n t) := by
  let z := fun n t => u n (max t 0)
  have hc : IsCompact {y : ℝ → E | ∀ t, y t ∈ closedBall 0 (radius R C (max t 0))} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hz : ∀ᶠ n in atTop, z n ∈ {y : ℝ → E | ∀ t,
      y t ∈ closedBall 0 (radius R C (max t 0))} := by
    refine Eventually.of_forall fun n t => ?_
    rw [mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_left zero_le_one).trans ((hu n).bound _ (le_max_right t 0))
  obtain ⟨y, _, hy⟩ := hc.exists_mapClusterPt_of_frequently hz.frequently
  let q := comap z (𝓝 y) ⊓ (atTop : Filter ℕ)
  have hq : NeBot q := by
    have h := hy.clusterPt.neBot
    rwa [← Filter.push_pull', map_neBot_iff] at h
  have hqa : q ≤ atTop := inf_le_right
  have hzy : Tendsto z q (𝓝 y) := tendsto_comap.mono_left inf_le_left
  have ht (t : ℝ) (h : 0 ≤ t) : Tendsto (fun n => u n t) q (𝓝 (y t)) := by
    simpa only [z, max_eq_left h] using (tendsto_pi_nhds.mp hzy t)
  refine ⟨y, ?_, fun t h => (ht t h).mapClusterPt.mono hqa⟩
  have he := hd.mono_left hqa
  have hk (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :=
    ((hg t (hs.trans hst)).sub (hg s hs)).mono_left hqa
  constructor
  · intro t h
    exact le_of_tendsto' (tendsto_const_nhds.add (ht t h).norm) (fun n => (hu n).bound t h)
  · intro t h
    exact le_of_tendsto_of_tendsto'
      ((continuous_infDist_pt K).continuousAt.tendsto.comp (ht t h)) he
      (fun n => (hu n).near t h)
  · intro s hs t hst
    exact le_of_tendsto_of_tendsto' ((ht t (hs.trans hst)).dist (ht s hs))
      ((hk s t hs hst).mul_const _) (fun n => (hu n).dist_le s hs t hst)
  · intro s hs t hst l b p r hb hr
    have hnear := (((ht s hs).dist (tendsto_const_nhds (x := p))).add_const
      ((t - s) * speed R C t)).add he
    apply le_of_tendsto_of_tendsto
      (l.continuous.continuousAt.tendsto.comp ((ht t (hs.trans hst)).sub (ht s hs)))
      ((hk s t hs hst).mul (tendsto_const_nhds.add (he.const_mul ‖l‖)))
    filter_upwards [hnear.eventually_lt_const hr] with n hn
    exact (hu n).support s hs t hst l b p r hb hn

private theorem viable_of_approx [FiniteDimensional ℝ E] (hF : IsMarchaud F)
    (hK : IsClosed K) (ha : a ∈ K) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hx : Approx F K R C id 0 x) (h₀ : x 0 = a) : IsViableSolution F K a x := by
  have hlip (T : ℝ) : LipschitzOnWith (speed R C T).toNNReal x (Icc 0 T) := by
    have hb (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
        dist (x t) (x s) ≤ ↑(speed R C T).toNNReal * dist t s := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
      exact (hx.dist_le s hs t hst).trans (mul_le_mul_of_nonneg_left
        ((speed_mono hR hC ht).trans (Real.le_coe_toNNReal _)) (sub_nonneg.mpr hst))
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    rcases le_total s t with h | h
    · exact hb s t hs.1 h ht.2
    · rw [dist_comm, dist_comm t]
      exact hb t s ht.1 h hs.2
  refine ⟨h₀, fun t ht => (hK.mem_iff_infDist_zero ⟨a, ha⟩).mpr
    (le_antisymm (hx.near t ht) infDist_nonneg), fun T _ => ⟨_, hlip T⟩, ?_⟩
  have hae : ∀ᵐ s ∂volume, ∀ n : ℕ, s ∈ Icc (0 : ℝ) n →
      DifferentiableWithinAt ℝ x (Icc 0 n) s :=
    ae_all_iff.mpr fun n => (hlip n).ae_differentiableWithinAt_of_mem
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hae, volume.ae_ne (0 : ℝ)] with s hs hne hpos
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hd : HasDerivAt x (deriv x s) s :=
    ((hs n ⟨hpos, hn.le⟩).differentiableAt
      (Icc_mem_nhds (lt_of_le_of_ne hpos (Ne.symm hne)) hn)).hasDerivAt
  refine ⟨hd, support_mem hF ?_⟩
  intro l b r hr hb
  have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hc : Continuous (fun t => (t - s) * speed R C t) := by
    unfold speed radius
    fun_prop
  have he : ∀ᶠ t in 𝓝[>] s, (t - s) * speed R C t < r :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using hr)
  apply le_of_tendsto (l.continuous.continuousAt.tendsto.comp hsl)
  filter_upwards [he, self_mem_nhdsWithin] with t hnear ht
  apply slope_bound ht
  simpa only [id, mul_zero, add_zero] using
    hx.support s hpos t (le_of_lt ht) l b (x s) r hb (by simpa using hnear)

private theorem stopped_eq (hx : Approx F K R C (fun s => min s T) ε x)
    (hT : 0 ≤ T) {t : ℝ} (ht : T ≤ t) : x t = x T := by
  have h := hx.dist_le T hT t ht
  rw [min_eq_right ht, min_self, sub_self, zero_mul] at h
  exact dist_le_zero.mp h

/- Append one affine segment at a contact point. The two increments of the
stopped clocks add up exactly, including on intervals crossing the join. -/
private theorem append_step (hR : 0 ≤ R) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hx : Approx F K R C (fun s => min s T) ε x) (hp : x T ∈ K)
    {U : ℝ} (hU : T < U) {w v : E} (hv : v ∈ F (x T))
    (hw : ‖w - v‖ ≤ ε) (hspeed : ‖w‖ ≤ speed R C T) (hlen : (U - T) * ‖w‖ ≤ ε)
    (hend : x T + (U - T) • w ∈ K) :
    ∃ y, y 0 = x 0 ∧ Approx F K R C (fun s => min s U) ε y ∧ y U ∈ K := by
  let d (t : ℝ) := min t U - min t T
  let y (t : ℝ) := x t + d t • w
  have hzero (t : ℝ) (ht : t ≤ T) : d t = 0 := by
    simp [d, min_eq_left ht, min_eq_left (ht.trans hU.le)]
  have heq (t : ℝ) (ht : t ≤ T) : y t = x t := by simp [y, hzero t ht]
  have hd (t : ℝ) : 0 ≤ d t := sub_nonneg.mpr (min_le_min le_rfl hU.le)
  have hmono : Monotone d := by
    intro s t h
    rcases le_total s T with hs | hs
    · rw [hzero s hs]
      exact hd t
    · unfold d
      rw [min_eq_right hs, min_eq_right (hs.trans h)]
      exact sub_le_sub_right (min_le_min h le_rfl) _
  have hshift (t : ℝ) : dist (x t) (y t) ≤ ε := by
    rw [dist_comm, dist_eq_norm, show y t - x t = d t • w by simp [y],
      norm_smul, Real.norm_of_nonneg (hd t)]
    apply le_trans _ hlen
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases le_total t T with ht | ht
    · rw [hzero t ht]
      exact sub_nonneg.mpr hU.le
    · unfold d
      rw [min_eq_right ht]
      exact sub_le_sub_right (min_le_right _ _) _
  refine ⟨y, heq 0 hT, ?_, ?_⟩
  · constructor
    · intro t ht
      rcases le_total t T with h | h
      · rw [heq t h]
        exact hx.bound t ht
      · have hdt : d t ≤ t - T := by
          unfold d
          rw [min_eq_right h]
          exact sub_le_sub_right (min_le_left _ _) _
        apply le_trans _ (radius_step hR T t)
        unfold y
        rw [stopped_eq hx hT h]
        have hm := mul_le_mul hdt hspeed (norm_nonneg _) (sub_nonneg.mpr h)
        have hn := norm_add_le (x T) (d t • w)
        rw [norm_smul, Real.norm_of_nonneg (hd t)] at hn
        linarith [hx.bound T hT]
    · intro t ht
      rcases le_total t T with h | h
      · rw [heq t h]
        exact hx.near t ht
      · apply (infDist_le_dist_of_mem hp).trans
        rw [dist_comm, ← stopped_eq hx hT h]
        exact hshift t
    · intro s hs t hst
      rcases le_total t T with ht | ht
      · rw [heq t ht, heq s (hst.trans ht), min_eq_left (ht.trans hU.le),
          min_eq_left ((hst.trans ht).trans hU.le)]
        simpa only [min_eq_left ht, min_eq_left (hst.trans ht)] using hx.dist_le s hs t hst
      · have hds := sub_nonneg.mpr (hmono hst)
        have hm := mul_le_mul_of_nonneg_left (hspeed.trans (speed_mono hR hC ht)) hds
        apply (dist_add_add_le (x t) (d t • w) (x s) (d s • w)).trans
        rw [dist_eq_norm (d t • w), ← sub_smul, norm_smul, Real.norm_of_nonneg hds]
        apply (add_le_add (hx.dist_le s hs t hst) hm).trans_eq
        unfold d
        ring
    · intro s hs t hst l b p r hb hr
      rcases le_total t T with ht | ht
      · rw [heq t ht, heq s (hst.trans ht), min_eq_left (ht.trans hU.le),
          min_eq_left ((hst.trans ht).trans hU.le)]
        rw [heq s (hst.trans ht)] at hr
        simpa only [min_eq_left ht, min_eq_left (hst.trans ht)] using
          hx.support s hs t hst l b p r hb hr
      · have hxt := stopped_eq hx hT ht
        have hxs : dist (x T) (x s) ≤ (t - s) * speed R C t := by
          rw [← hxt]
          apply (hx.dist_le s hs t hst).trans
          apply mul_le_mul_of_nonneg_right _ (speed_nonneg hR hC t)
          rw [min_eq_right ht]
          rcases le_total s T with h | h
          · rw [min_eq_left h]
            exact sub_le_sub_right ht _
          · rw [min_eq_right h, sub_self]
            exact sub_nonneg.mpr hst
        have hp' : x T ∈ ball p r := by
          rw [mem_ball]
          linarith [dist_triangle (x T) (x s) p, dist_triangle (x s) (y s) p, hshift s]
        have hw' : l w ≤ b + ‖l‖ * ε := by
          have h := (le_abs_self _).trans ((l.le_opNorm (w - v)).trans
            (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
          rw [map_sub] at h
          linarith [hb _ hp' _ hv]
        have hold : l (x t - x s) ≤ (min t T - min s T) * (b + ‖l‖ * ε) := by
          rcases le_total s T with h | h
          · rw [heq s h] at hr
            exact hx.support s hs t hst l b p r hb hr
          · rw [hxt, stopped_eq hx hT h, min_eq_right ht, min_eq_right h]
            simp
        rw [show y t - y s = (x t - x s) + (d t - d s) • w by
              unfold y
              rw [sub_smul (d t) (d s)]
              abel, map_add, map_smul, smul_eq_mul]
        apply (add_le_add hold (mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr
          (hmono hst)))).trans_eq
        unfold d
        ring
  · simpa only [y, d, min_self, min_eq_right hU.le, stopped_eq hx hT hU.le] using hend

private theorem finite_approx [FiniteDimensional ℝ E] (hK : IsClosed K) (ha : a ∈ K)
    (htan : ∀ p ∈ K, (F p ∩ contingentCone K p).Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (hg : ∀ p, ∀ w ∈ F p, ‖w‖ ≤ c * (1 + ‖p‖))
    (hR : 1 + ‖a‖ ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1) {N : ℝ} (hN : 0 ≤ N) :
    ∃ y, y 0 = a ∧ Approx F K R (c + 1) (fun s => min s N) ε y := by
  have hR' : 0 ≤ R := (by positivity : 0 ≤ 1 + ‖a‖).trans hR
  have hC : 0 ≤ c + 1 := by positivity
  let S := {t : ℝ | t ∈ Icc 0 N ∧ ∃ y, y 0 = a ∧
    Approx F K R (c + 1) (fun s => min s t) ε y ∧ y N ∈ K}
  have h₀ : 0 ∈ S := by
    refine ⟨left_mem_Icc.mpr hN, fun _ => a, rfl, ?_, ha⟩
    constructor
    · intro t ht
      apply le_trans _ (radius_mono hR' hC ht)
      simpa [radius] using hR
    · exact fun _ _ => (infDist_zero_of_mem ha).le.trans hε.le
    · intro s hs t ht
      simp [min_eq_right hs, min_eq_right (hs.trans ht)]
    · intro s hs t ht l b p r _ _
      simp [min_eq_right hs, min_eq_right (hs.trans ht)]
  have hb : BddAbove S := ⟨N, fun _ h => h.1.2⟩
  let T := sSup S
  have hT : 0 ≤ T := le_csSup hb h₀
  have hTN : T ≤ N := csSup_le ⟨0, h₀⟩ (fun _ h => h.1.2)
  have hmax : T ∈ S := by
    obtain ⟨u, _, hu, hum⟩ := exists_seq_tendsto_sSup ⟨0, h₀⟩ hb
    choose z hz₀ hz hzN using fun n => (hum n).2
    obtain ⟨y, hy, hlim⟩ := approx_limit (k := fun t => min t T) hz
      (fun t _ => tendsto_const_nhds.min hu) tendsto_const_nhds
    have hya : y 0 ∈ ({a} : Set E) :=
      isClosed_singleton.mem_of_mapClusterPt (hlim _ le_rfl) (Eventually.of_forall hz₀)
    exact ⟨⟨hT, hTN⟩, y, hya, hy, hK.mem_of_mapClusterPt (hlim _ hN)
      (Eventually.of_forall hzN)⟩
  obtain ⟨_, x, hx₀, hx, hxN⟩ := hmax
  rcases hTN.eq_or_lt with heq | hlt
  · exact ⟨x, hx₀, heq ▸ hx⟩
  have hp : x T ∈ K := (stopped_eq hx hT hTN) ▸ hxN
  obtain ⟨v, hv, h, w, hh, hw, hm⟩ := htan _ hp
  have hzero := tendsto_nhds_of_tendsto_nhdsWithin hh
  have he : Tendsto (fun n => h n * ‖w n‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hzero.mul hw.norm
  obtain ⟨n, hn, hw', he'⟩ := ((hh.eventually (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (sub_pos.mpr hlt)))).and
    ((hw.eventually (ball_mem_nhds v hε)).and (he.eventually_lt_const hε))).exists
  have hu : T < T + h n := lt_add_of_pos_right _ hn.1
  have huN : T + h n ≤ N := by linarith [hn.2]
  have hdiff : ‖w n - v‖ ≤ ε := by rw [← dist_eq_norm]; exact (mem_ball.mp hw').le
  have hsp : ‖w n‖ ≤ speed R (c + 1) T := by
    unfold speed
    have h := mul_le_mul_of_nonneg_left (hx.bound T hT) hc
    linarith [norm_sub_norm_le (w n) v,
      hg _ _ hv, hx.bound T hT, norm_nonneg (x T)]
  obtain ⟨y, hy₀, hy, hyU⟩ := append_step hR' hC hT hx hp hu hv hdiff hsp
    (by rw [add_sub_cancel_left]; exact he'.le) (by rw [add_sub_cancel_left]; exact hm n)
  have hyN : y N ∈ K := by rwa [stopped_eq hy (hT.trans hu.le) huN]
  exact False.elim (hu.not_ge (le_csSup hb
    ⟨⟨hT.trans hu.le, huN⟩, y, hy₀.trans hx₀, hy, hyN⟩))

private theorem viable_of_tangent [FiniteDimensional ℝ E] (hF : IsMarchaud F)
    (hK : IsClosed K) (htan : ∀ p ∈ K, (F p ∩ contingentCone K p).Nonempty) :
    IsViable F K := by
  intro a ha
  obtain ⟨c, hc, hg⟩ := hF.2.2
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < d n := by unfold d; positivity
  have he' (n : ℕ) : d n ≤ 1 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    simp
  choose z hz₀ hz using fun n : ℕ => finite_approx hK ha htan hc hg le_rfl (he n) (he' n)
    (Nat.cast_nonneg n)
  have ht (t : ℝ) (_ : 0 ≤ t) :
      Tendsto (fun n : ℕ => min t (n : ℝ)) atTop (𝓝 (id t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    exact (min_eq_left hn).symm
  obtain ⟨y, hy, hlim⟩ := approx_limit hz ht tendsto_one_div_add_atTop_nhds_zero_nat
  have hya : y 0 ∈ ({a} : Set E) :=
    isClosed_singleton.mem_of_mapClusterPt (hlim _ le_rfl) (Eventually.of_forall hz₀)
  exact ⟨y, viable_of_approx hF hK ha (by positivity) (by positivity) hy hya⟩

/-- Haddad's viability theorem for a Marchaud differential inclusion. -/
theorem haddad_iff [FiniteDimensional ℝ E] (hF : IsMarchaud F) (hK : IsClosed K) :
    IsViable F K ↔ ∀ p ∈ K, (F p ∩ contingentCone K p).Nonempty := by
  refine ⟨fun h p hp => ?_, viable_of_tangent hF hK⟩
  obtain ⟨x, hx⟩ := h p hp
  exact initial_tangent hF hx

/- For singleton values, the scalar increment bound upgrades an almost
everywhere solution to a classical one, including at the initial endpoint. -/
private theorem singleton_deriv (hf : Continuous f)
    (hx : IsViableSolution (fun p => {f p}) K a x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (f (x t)) (Ici 0) t := by
  obtain ⟨L, hL⟩ := hx.2.2.1 (t + 1) (by linarith)
  have hx' : ContinuousWithinAt x (Ici 0) t :=
    (hL.continuousOn t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ h => ⟨h.2, le_of_lt h.1⟩⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hc := hf.continuousAt.tendsto.comp hx'.tendsto
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc (ball_mem_nhds _ (half_pos hε)))
  have hb (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hsub : Icc u v ⊆ ball t δ) :
      dist (slope x u v) (f (x t)) < ε := by
    obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (slope x u v - f (x t))
    change l (slope x u v - f (x t)) = ‖slope x u v - f (x t)‖ at he
    rw [dist_eq_norm, ← he, map_sub]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply sub_le_iff_le_add.mpr
    apply slope_bound huv
    apply scalar_increment hx hu huv.le
    intro s hs w hw
    have hn : dist (f (x s)) (f (x t)) < ε / 2 :=
      hnear ⟨hsub hs, hu.trans hs.1⟩
    rw [dist_eq_norm] at hn
    have hm := (le_abs_self _).trans ((l.le_opNorm (f (x s) - f (x t))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hl).trans hn.le))
    rw [map_sub] at hm
    rw [show w = f (x s) from hw]
    exact sub_le_iff_le_add.mp hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ), self_mem_nhdsWithin]
    with s hs hs'
  rw [mem_ball, Real.dist_eq, abs_lt] at hs
  rcases lt_or_gt_of_ne (show s ≠ t from hs'.2) with h | h
  · rw [slope_comm]
    apply hb s t hs'.1 h
    intro r hr
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  · apply hb t s ht h
    intro r hr
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]

/-- Linear growth supplies the global solutions needed for Nagumo's global criterion. -/
theorem nagumo_global_iff_of_linear_growth [FiniteDimensional ℝ E]
    (hf : LocallyLipschitz f) (hK : IsClosed K)
    (hg : ∃ c ≥ (0 : ℝ), ∀ p, ‖f p‖ ≤ c * (1 + ‖p‖)) :
    IsForwardInvariant f K ↔ ∀ p ∈ K, f p ∈ contingentCone K p := by
  apply nagumo_global_iff hf hK
  obtain ⟨c, hc, hg⟩ := hg
  have hF : IsMarchaud (fun p => {f p}) := by
    refine ⟨hf.continuous.upperHemicontinuous,
      fun p => ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _⟩,
      c, hc, fun p w hw => ?_⟩
    rw [show w = f p from hw]
    exact hg p
  have hv : IsViable (fun p => {f p}) univ := by
    apply (haddad_iff hF isClosed_univ).mpr
    intro p _
    obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    exact ⟨f p, rfl, u, fun _ => f p, hu, tendsto_const_nhds, fun _ => mem_univ _⟩
  intro p _
  obtain ⟨x, hx⟩ := hv p (mem_univ _)
  exact ⟨x, hx.1, fun _ ht => singleton_deriv hf.continuous hx ht⟩

/- The same increment estimates apply to arbitrary solutions, which is needed
when the initial state varies in the kernel. -/
private theorem solution_radius (hx : IsViableSolution F K a x)
    (hg : ∀ p, ∀ w ∈ F p, ‖w‖ ≤ C * (1 + ‖p‖)) (hR : 1 + ‖a‖ ≤ R)
    (T : ℝ) (hT : 0 ≤ T) : 1 + ‖x T‖ ≤ radius R C T := by
  obtain ⟨L, hL⟩ := hx.2.2.1 T hT
  let m := fun t => 1 + ‖x t‖
  have hc : ContinuousOn m (Icc 0 T) := continuousOn_const.add hL.continuousOn.norm
  have hs (s : ℝ) (h : s ∈ Ico 0 T) (r : ℝ) (hr : C * m s < r) :
      ∃ᶠ t in 𝓝[>] s, (t - s)⁻¹ * (m t - m s) < r := by
    obtain ⟨q, hs', hq⟩ := exists_between hr
    have hloc : ∀ᶠ u in 𝓝[>] s, C * m u < q :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem h)
        (((hc s (Ico_subset_Icc_self h)).tendsto.const_mul C).eventually_lt_const hs')
    obtain ⟨δ, hδ, hδ'⟩ := (nhdsGT_basis_Ioc s).eventually_iff.mp hloc
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    have hd : dist (x t) (x s) ≤ (t - s) * q := by
      apply dist_increment hx h.1 ht.1.le
      intro u hu w hw
      apply (hg _ _ hw).trans
      rcases hu.1.eq_or_lt with heq | hsu
      · subst u
        exact hs'.le
      · exact (hδ' ⟨hsu, hu.2.trans ht.2⟩).le
    rw [inv_mul_lt_iff₀ (sub_pos.mpr ht.1)]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hq (sub_pos.mpr ht.1))
    rw [dist_eq_norm] at hd
    unfold m
    linarith [norm_sub_norm_le (x t) (x s)]
  have h₀ : m 0 ≤ R := by simpa only [m, hx.1] using hR
  have hb := le_gronwallBound_of_liminf_deriv_right_le (K := C) (ε := 0) hc hs h₀
    (fun _ _ => le_add_of_nonneg_right le_rfl) T (right_mem_Icc.mpr hT)
  simpa only [sub_zero, gronwallBound_ε0, m, radius] using hb

private theorem approx_of_viable (hx : IsViableSolution F K a x) (hC : 0 ≤ C)
    (hg : ∀ p, ∀ w ∈ F p, ‖w‖ ≤ C * (1 + ‖p‖)) (hR : 1 + ‖a‖ ≤ R) :
    Approx F K R C id 0 x := by
  have hR' : 0 ≤ R := (by positivity : 0 ≤ 1 + ‖a‖).trans hR
  have hb := solution_radius hx hg hR
  have hd (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (hst : s ≤ t) :
      dist (x t) (x s) ≤ (t - s) * speed R C t := by
    apply dist_increment hx hs hst
    intro u hu w hw
    apply (hg _ _ hw).trans
    exact mul_le_mul_of_nonneg_left
      ((hb u (hs.trans hu.1)).trans (radius_mono hR' hC hu.2)) hC
  refine ⟨hb, fun t ht => (infDist_zero_of_mem (hx.2.1 ht)).le, hd, ?_⟩
  intro s hs t hst l b p r hl hr
  simp only [id, mul_zero, add_zero]
  apply scalar_increment hx hs hst l
  intro u hu
  apply hl
  rw [mem_ball]
  have h := mul_le_mul (sub_le_sub_right hu.2 s) (speed_mono hR' hC hu.2)
    (speed_nonneg hR' hC u) (sub_nonneg.mpr hst)
  linarith [dist_triangle (x u) (x s) p, hd s hs u hu.1]

/-- The limit of viable initial states is viable, even when the constraint is unbounded. -/
theorem viabilityKernel_isClosed [FiniteDimensional ℝ E] (hF : IsMarchaud F)
    (hK : IsClosed K) : IsClosed (viabilityKernel F K) := by
  apply IsSeqClosed.isClosed
  intro u a hu ha
  have haK := hK.mem_of_tendsto ha (Eventually.of_forall fun n => (hu n).1)
  obtain ⟨c, hc, hg⟩ := hF.2.2
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u ha)
  have hR (n : ℕ) : 1 + ‖u n‖ ≤ 1 + M :=
    add_le_add_right (hM _ (mem_range_self n)) _
  choose z hz using fun n => (hu n).2
  have hap := fun n => approx_of_viable (hz n) hc hg (hR n)
  obtain ⟨y, hy, hlim⟩ := approx_limit (k := id) hap
    (fun _ _ => tendsto_const_nhds) tendsto_const_nhds
  have h₀ : Tendsto (fun n => z n 0) atTop (𝓝 a) :=
    ha.congr (fun n => (hz n).1.symm)
  have hya : y 0 = a := eq_of_nhds_neBot ((hlim 0 le_rfl).clusterPt.mono h₀).neBot
  have hR' : 0 ≤ 1 + M := (by positivity : 0 ≤ 1 + ‖u 0‖).trans (hR 0)
  exact ⟨haK, y, viable_of_approx hF hK haK hR' hc hy hya⟩

private theorem shift_solution (hx : IsViableSolution F K a x) (hT : 0 ≤ T) :
    IsViableSolution F K (x T) (fun t => x (T + t)) := by
  refine ⟨by simp, fun t ht => hx.2.1 (add_nonneg hT ht), ?_, ?_⟩
  · intro U hU
    obtain ⟨L, hL⟩ := hx.2.2.1 (T + U) (add_nonneg hT hU)
    have hm (t : ℝ) (ht : t ∈ Icc 0 U) : T + t ∈ Icc 0 (T + U) :=
      ⟨add_nonneg hT ht.1, add_le_add_right ht.2 _⟩
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_⟩
    simpa only [dist_add_left] using hL.dist_le_mul _ (hm t ht) _ (hm s hs)
  · rw [ae_restrict_iff' measurableSet_Ici]
    have he := (quasiMeasurePreserving_add_left volume T).ae
      ((ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2)
    filter_upwards [he] with t ht ht'
    obtain ⟨hd, hmem⟩ := ht (add_nonneg hT ht')
    have hd' := hd.comp_const_add T t
    rw [hd'.deriv]
    exact ⟨hd', hmem⟩

/-- Every tail of a viable trajectory witnesses membership in the same kernel. -/
theorem viabilityKernel_isViable (F : E → Set E) (K : Set E) :
    IsViable F (viabilityKernel F K) := by
  rintro a ⟨_, x, hx⟩
  exact ⟨x, hx.1, fun t ht => ⟨hx.2.1 ht, _, shift_solution hx ht⟩, hx.2.2⟩

/-- The viability kernel contains every viable subset, including nonclosed ones. -/
theorem viabilityKernel_isGreatest (F : E → Set E) (K : Set E) :
    IsGreatest {S : Set E | S ⊆ K ∧ IsViable F S} (viabilityKernel F K) := by
  refine ⟨⟨fun _ ha => ha.1, viabilityKernel_isViable F K⟩, ?_⟩
  intro S hS a ha
  obtain ⟨x, hx⟩ := hS.2 a ha
  exact ⟨hS.1 ha, x, hx.1, fun _ ht => hS.1 (hx.2.1 ht), hx.2.2⟩

/-- The viability kernel theorem for closed constraints and Marchaud maps. -/
theorem viabilityKernel_theorem [FiniteDimensional ℝ E] (hF : IsMarchaud F) (hK : IsClosed K) :
    IsClosed (viabilityKernel F K) ∧ IsViable F (viabilityKernel F K) ∧
      IsGreatest {S : Set E | S ⊆ K ∧ IsClosed S ∧ IsViable F S} (viabilityKernel F K) := by
  have hc := viabilityKernel_isClosed hF hK
  have hv := viabilityKernel_isViable F K
  have hg := viabilityKernel_isGreatest F K
  exact ⟨hc, hv, ⟨hg.1.1, hc, hv⟩, fun _ h => hg.2 ⟨h.1, h.2.2⟩⟩

end ControlPaperLib.Safety
