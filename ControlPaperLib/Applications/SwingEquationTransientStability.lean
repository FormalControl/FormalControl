import ControlPaperLib.Foundations.NagumoAndInvariance
import ControlPaperLib.Stability.BarbalatLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Convex.PathConnected

/-! # Transient stability of a single machine connected to an infinite bus

The rotor angle is unwrapped. The potential is tilted by the mechanical input,
so the two adjacent saddles have different energies. We use the lower barrier
to trap forward solutions, then apply Barbalat twice, to dissipation and acceleration.

Reference: P. Kundur, *Power System Stability and Control* (1994).
-/

set_option autoImplicit false

noncomputable section

namespace ControlPaperLib.Applications

open ControlPaperLib.Foundations ControlPaperLib.Stability Set Filter Real
open scoped Topology

/-- Parameters of the classical swing equation. Only attraction needs positive damping. -/
structure SwingParams where
  M : ℝ
  D : ℝ
  P_m : ℝ
  P_max : ℝ
  M_pos : 0 < M
  D_nonneg : 0 ≤ D
  P_max_pos : 0 < P_max

variable {p : SwingParams} {δ ω c : ℝ}

/-- State coordinates are rotor angle and speed deviation. -/
def swingField (p : SwingParams) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, (p.P_m - p.P_max * sin z.1 - p.D * z.2) / p.M)

def δ_s (p : SwingParams) : ℝ := arcsin (p.P_m / p.P_max)

def δ_u (p : SwingParams) : ℝ := π - δ_s p

/-- The adjacent saddles are separated by a full revolution. -/
def swingWell (p : SwingParams) : Set ℝ := Icc (-π - δ_s p) (δ_u p)

theorem swing_equilibria (h : p.P_m ∈ Ioo 0 p.P_max) :
    δ_s p ∈ Ioo 0 (π / 2) ∧ δ_u p ∈ Ioo (π / 2) π ∧
    p.P_max * sin (δ_s p) = p.P_m ∧ p.P_max * sin (δ_u p) = p.P_m := by
  have hp := div_pos h.1 p.P_max_pos
  have hl := (div_lt_one p.P_max_pos).mpr h.2
  have hs : δ_s p ∈ Ioo 0 (π / 2) := ⟨arcsin_pos.mpr hp, arcsin_lt_pi_div_two.mpr hl⟩
  have he : p.P_max * sin (δ_s p) = p.P_m := by
    rw [δ_s, sin_arcsin (by linarith : -1 ≤ p.P_m / p.P_max) hl.le,
      mul_div_cancel₀ _ p.P_max_pos.ne']
  refine ⟨hs, ?_, he, by rw [δ_u, sin_pi_sub, he]⟩
  exact ⟨by unfold δ_u; linarith [hs.2], by unfold δ_u; linarith [hs.1]⟩

private theorem field_zero_iff :
    swingField p (δ, ω) = 0 ↔ ω = 0 ∧ p.P_max * sin δ = p.P_m := by
  simp only [swingField, Prod.mk_eq_zero, div_eq_zero_iff, p.M_pos.ne', or_false]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, he⟩
    simp [he]

/-- Classification on the real line, including all translates by full revolutions. -/
theorem swing_equilibrium_iff (h : p.P_m ∈ Ioo 0 p.P_max) :
    swingField p (δ, ω) = 0 ↔ ω = 0 ∧
      ∃ k : ℤ, δ = 2 * k * π + δ_s p ∨ δ = 2 * k * π + δ_u p := by
  rw [field_zero_iff, ← (swing_equilibria h).2.2.1,
    mul_right_inj' p.P_max_pos.ne', eq_comm (a := sin δ), Real.sin_eq_sin_iff]
  simp only [δ_u, add_mul, one_mul, add_sub_assoc]

theorem swing_no_equilibrium_of_overload (h : p.P_max < p.P_m) (z : ℝ × ℝ) :
    swingField p z ≠ 0 := by
  intro he
  exact h.not_ge ((field_zero_iff.mp he).2 ▸
    (mul_le_of_le_one_right p.P_max_pos.le (sin_le_one z.1)) : p.P_m ≤ p.P_max)

/-- Energy measured relative to the low-angle equilibrium. -/
def swingEnergy (p : SwingParams) (δ ω : ℝ) : ℝ :=
  1 / 2 * p.M * ω ^ 2 + p.P_max * (cos (δ_s p) - cos δ) - p.P_m * (δ - δ_s p)

@[simp] theorem swingEnergy_eq_zero (p : SwingParams) : swingEnergy p (δ_s p) 0 = 0 := by
  simp [swingEnergy]

private theorem energy_cont (p : SwingParams) :
    Continuous (fun z : ℝ × ℝ => swingEnergy p z.1 z.2) := by
  unfold swingEnergy
  fun_prop

/-- The derivative along a solution, including the right derivative at time zero. -/
theorem swingEnergy_hasDerivWithinAt {θ v : ℝ → ℝ} {t : ℝ} {s : Set ℝ}
    (hθ : HasDerivWithinAt θ (v t) s t)
    (hv : HasDerivWithinAt v ((p.P_m - p.P_max * sin (θ t) - p.D * v t) / p.M) s t) :
    HasDerivWithinAt (fun r => swingEnergy p (θ r) (v r)) (-p.D * v t ^ 2) s t := by
  have hd := (((hv.fun_pow 2).const_mul (1 / 2 * p.M)).add
    ((hθ.cos.const_sub (cos (δ_s p))).const_mul p.P_max)).sub
    ((hθ.sub_const (δ_s p)).const_mul p.P_m)
  convert hd using 1 <;> try rfl
  have hm := p.M_pos.ne'
  norm_num
  field_simp
  ring

theorem swingEnergy_deriv {θ v : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (v t) t)
    (hv : HasDerivAt v ((p.P_m - p.P_max * sin (θ t) - p.D * v t) / p.M) t) :
    deriv (fun r => swingEnergy p (θ r) (v r)) t = -p.D * v t ^ 2 :=
  ((swingEnergy_hasDerivWithinAt (s := univ) hθ.hasDerivWithinAt hv.hasDerivWithinAt).hasDerivAt
    univ_mem).deriv

private theorem potential_deriv (p : SwingParams) (x : ℝ) :
    HasDerivAt (fun y => swingEnergy p y 0) (p.P_max * sin x - p.P_m) x := by
  have hd := ((((Real.hasDerivAt_cos x).const_sub (cos (δ_s p))).const_mul p.P_max).const_add
    (1 / 2 * p.M * (0 : ℝ) ^ 2)).sub (((hasDerivAt_id' x).sub_const (δ_s p)).const_mul p.P_m)
  simp only [neg_neg, mul_one] at hd
  exact hd

private theorem well_interior (h : p.P_m ∈ Ioo 0 p.P_max) :
    δ_s p ∈ Ioo (-π - δ_s p) (δ_u p) := by
  obtain ⟨hs, hu, _⟩ := swing_equilibria h
  exact ⟨by linarith [hs.1, pi_pos], hs.2.trans hu.1⟩

-- On either side, the cosine of the midpoint is positive throughout the well.
private theorem sin_lt_in_well {a b : ℝ} (hab : a < b) (hl : -π < a + b)
    (hr : a + b < π) (hw : b - a < 2 * π) : sin a < sin b := by
  rw [← sub_pos, sin_sub_sin]
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private theorem power_left (h : p.P_m ∈ Ioo 0 p.P_max)
    (hx : δ ∈ Ioo (-π - δ_s p) (δ_s p)) : p.P_max * sin δ < p.P_m := by
  have hs := (swing_equilibria h).1.2
  rw [← (swing_equilibria h).2.2.1]
  exact mul_lt_mul_of_pos_left
    (sin_lt_in_well hx.2 (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1]))
    p.P_max_pos

private theorem power_right (h : p.P_m ∈ Ioo 0 p.P_max)
    (hx : δ ∈ Ioo (δ_s p) (δ_u p)) : p.P_m < p.P_max * sin δ := by
  have hs := (swing_equilibria h).1.1
  rw [← (swing_equilibria h).2.2.1]
  obtain ⟨hl, hr⟩ := hx
  unfold δ_u at hr
  exact mul_lt_mul_of_pos_left
    (sin_lt_in_well hl (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos]))
    p.P_max_pos

private theorem potential_left (h : p.P_m ∈ Ioo 0 p.P_max) :
    StrictAntiOn (fun x => swingEnergy p x 0) (Icc (-π - δ_s p) (δ_s p)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (potential_deriv p x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun x hx => (potential_deriv p x).deriv.trans_lt (sub_neg.mpr (power_left h hx))

private theorem potential_right (h : p.P_m ∈ Ioo 0 p.P_max) :
    StrictMonoOn (fun x => swingEnergy p x 0) (Icc (δ_s p) (δ_u p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (potential_deriv p x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun x hx => (sub_pos.mpr (power_right h hx)).trans_eq (potential_deriv p x).deriv.symm

theorem swingPotential_pos_on_well (h : p.P_m ∈ Ioo 0 p.P_max)
    (hx : δ ∈ swingWell p) (hne : δ ≠ δ_s p) : 0 < swingEnergy p δ 0 := by
  apply (swingEnergy_eq_zero p).symm.trans_lt
  rcases hne.lt_or_gt with hl | hr
  · exact potential_left h ⟨hx.1, hl.le⟩ ⟨(well_interior h).1.le, le_rfl⟩ hl
  · exact potential_right h ⟨le_rfl, (well_interior h).2.le⟩ ⟨hr.le, hx.2⟩ hr

private theorem potential_nonneg (h : p.P_m ∈ Ioo 0 p.P_max)
    (hx : δ ∈ swingWell p) : 0 ≤ swingEnergy p δ 0 := by
  by_cases he : δ = δ_s p
  · simp [he]
  exact (swingPotential_pos_on_well h hx he).le

private theorem split_energy (p : SwingParams) (δ ω : ℝ) :
    swingEnergy p δ ω = 1 / 2 * p.M * ω ^ 2 + swingEnergy p δ 0 := by
  unfold swingEnergy
  ring

private theorem potential_le (p : SwingParams) (δ ω : ℝ) :
    swingEnergy p δ 0 ≤ swingEnergy p δ ω := by
  rw [split_energy p δ ω]
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) p.M_pos.le) (sq_nonneg ω))

theorem swingEnergy_nonneg_on_well (h : p.P_m ∈ Ioo 0 p.P_max)
    (hx : δ ∈ swingWell p) (ω : ℝ) : 0 ≤ swingEnergy p δ ω :=
  (potential_nonneg h hx).trans (potential_le p δ ω)

/-- Energy at the lower of the two saddles. -/
def criticalEnergy (p : SwingParams) : ℝ := swingEnergy p (δ_u p) 0

theorem criticalEnergy_eq (p : SwingParams) :
    criticalEnergy p = p.P_max * (2 * cos (δ_s p)) - p.P_m * (π - 2 * δ_s p) := by
  unfold criticalEnergy swingEnergy δ_u
  rw [cos_pi_sub]
  ring

theorem criticalEnergy_pos (h : p.P_m ∈ Ioo 0 p.P_max) : 0 < criticalEnergy p := by
  obtain ⟨hl, hr⟩ := well_interior h
  exact swingPotential_pos_on_well h ⟨(hl.trans hr).le, le_rfl⟩ hr.ne'

theorem swingEnergy_left_saddle (p : SwingParams) :
    swingEnergy p (-π - δ_s p) 0 = criticalEnergy p + 2 * π * p.P_m := by
  rw [criticalEnergy_eq, swingEnergy, show -π - δ_s p = -(δ_s p + π) by ring,
    cos_neg, cos_add_pi]
  ring

/-- Closed sublevel restricted to the well containing the synchronous state. -/
def swingStabilityRegion (p : SwingParams) (c : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ swingWell p ∧ swingEnergy p z.1 z.2 ≤ c}

theorem swing_stability_region_compact (h : p.P_m ∈ Ioo 0 p.P_max) (c : ℝ) :
    IsCompact (swingStabilityRegion p c) := by
  let r := √(c / (1 / 2 * p.M))
  apply (isCompact_Icc.prod (isCompact_Icc (a := -r) (b := r)) :
    IsCompact (swingWell p ×ˢ Icc (-r) r)).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le (energy_cont p) continuous_const)
  intro z hz
  have hk : 1 / 2 * p.M * z.2 ^ 2 ≤ c := by
    apply le_trans _ hz.2
    rw [split_energy p z.1 z.2]
    exact le_add_of_nonneg_right (potential_nonneg h hz.1)
  have hb : z.2 ^ 2 ≤ c / (1 / 2 * p.M) :=
    (le_div_iff₀ (mul_pos (by norm_num) p.M_pos)).mpr (by rwa [mul_comm])
  exact ⟨hz.1, (Real.sq_le ((sq_nonneg _).trans hb)).mp hb⟩

private theorem avoid_saddles (h : p.P_m ∈ Ioo 0 p.P_max) {z : ℝ × ℝ}
    (he : swingEnergy p z.1 z.2 < criticalEnergy p) :
    z.1 ≠ -π - δ_s p ∧ z.1 ≠ δ_u p := by
  have hp := (potential_le p z.1 z.2).trans_lt he
  constructor
  · intro hl
    rw [hl, swingEnergy_left_saddle] at hp
    exact hp.not_ge (le_add_of_nonneg_right (mul_pos (mul_pos (by norm_num) pi_pos) h.1).le)
  · intro hr
    rw [hr] at hp
    exact lt_irrefl _ hp

-- A connected family of subcritical states meeting the well cannot cross either saddle.
private theorem trapped {X : Type*} [TopologicalSpace X] {S : Set X} {x : X → ℝ × ℝ}
    (h : p.P_m ∈ Ioo 0 p.P_max) (hs : IsPreconnected S) (hx : ContinuousOn x S)
    (he : ∀ t ∈ S, swingEnergy p (x t).1 (x t).2 < criticalEnergy p)
    {a : X} (ha : a ∈ S) (h₀ : (x a).1 ∈ swingWell p) {b : X} (hb : b ∈ S) :
    (x b).1 ∈ swingWell p := by
  constructor
  · by_contra! hl
    obtain ⟨t, ht, ht'⟩ := hs.intermediate_value hb ha hx.fst
      (show -π - δ_s p ∈ Icc (x b).1 (x a).1 from ⟨hl.le, h₀.1⟩)
    exact (avoid_saddles h (he t ht)).1 ht'
  · by_contra! hr
    obtain ⟨t, ht, ht'⟩ := hs.intermediate_value ha hb hx.fst
      (show δ_u p ∈ Icc (x a).1 (x b).1 from ⟨h₀.2, hr.le⟩)
    exact (avoid_saddles h (he t ht)).2 ht'

variable {a : ℝ × ℝ} {x : ℝ → ℝ × ℝ}

private theorem speed_deriv (hx : IsForwardSolutionOn (swingField p) a (Ici 0) x)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (x s).2) (swingField p (x t)).2 (Ici 0) t :=
  by simpa using (hx.2 t ht).hasFDerivWithinAt.snd.hasDerivWithinAt

private theorem energy_deriv (hx : IsForwardSolutionOn (swingField p) a (Ici 0) x)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => swingEnergy p (x s).1 (x s).2) (-p.D * (x t).2 ^ 2) (Ici 0) t :=
  swingEnergy_hasDerivWithinAt (θ := fun s => (x s).1) (v := fun s => (x s).2)
    (by simpa [swingField] using (hx.2 t ht).hasFDerivWithinAt.fst.hasDerivWithinAt)
    (speed_deriv hx t ht)

/-- Every subcritical closed sublevel in the well is forward invariant. -/
theorem swing_stability_region_invariant (h : p.P_m ∈ Ioo 0 p.P_max)
    (hc : c < criticalEnergy p) : IsForwardInvariant (swingField p) (swingStabilityRegion p c) := by
  intro z hz y hy t ht
  have hd := energy_deriv hy
  have hm : AntitoneOn (fun s => swingEnergy p (y s).1 (y s).2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
      (fun s _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.D_nonneg) (sq_nonneg _))
  have he (s : ℝ) (hs : 0 ≤ s) : swingEnergy p (y s).1 (y s).2 ≤ c :=
    (hm self_mem_Ici hs hs).trans (by simpa only [hy.1] using hz.2)
  exact ⟨trapped h isPreconnected_Ici (x := y) (fun s hs => (hy.2 s hs).continuousWithinAt)
    (fun s hs => (he s hs).trans_lt hc) self_mem_Ici (by rw [hy.1]; exact hz.1) ht, he t ht⟩

private theorem field_cont (p : SwingParams) : Continuous (swingField p) := by
  unfold swingField
  fun_prop

private theorem solution_uniform (hx : IsForwardSolutionOn (swingField p) a (Ici 0) x)
    {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hm : MapsTo x (Ici 0) K) :
    UniformContinuousOn x (Ici 0) := by
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn (field_cont p).continuousOn
  have hB := (norm_nonneg _).trans (hb _ (hm self_mem_Ici))
  apply LipschitzOnWith.uniformContinuousOn (K := ⟨B, hB⟩)
  exact (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hx.2
    (fun _ ht => hb _ (hm ht))

private theorem equilibrium_in_region (h : p.P_m ∈ Ioo 0 p.P_max)
    (hc : c < criticalEnergy p) {z : ℝ × ℝ} (hz : z ∈ swingStabilityRegion p c)
    (he : swingField p z = 0) : z = (δ_s p, 0) := by
  obtain ⟨hv, hp⟩ := field_zero_iff.mp he
  obtain ⟨hl, hr⟩ := avoid_saddles h (hz.2.trans_lt hc)
  refine Prod.ext ?_ hv
  rcases lt_trichotomy z.1 (δ_s p) with hlt | heq | hgt
  · exact absurd hp (power_left h ⟨lt_of_le_of_ne hz.1.1 hl.symm, hlt⟩).ne
  · exact heq
  · exact absurd hp (power_right h ⟨hgt, lt_of_le_of_ne hz.1.2 hr⟩).ne'

/-- Below the lower saddle, speed vanishes by energy dissipation. A second
application of Barbalat gives vanishing acceleration, so every cluster point
is the unique equilibrium in the trapped sublevel. -/
theorem swing_asymptotic_convergence_in_well (h : p.P_m ∈ Ioo 0 p.P_max)
    (hD : 0 < p.D) (ha : a.1 ∈ swingWell p)
    (he : swingEnergy p a.1 a.2 < criticalEnergy p)
    (hx : IsForwardSolutionOn (swingField p) a (Ici 0) x) :
    Tendsto (fun t => (x t).2) atTop (𝓝 0) ∧ Tendsto (fun t => (x t).1) atTop (𝓝 (δ_s p)) := by
  let K := swingStabilityRegion p (swingEnergy p a.1 a.2)
  have hk : IsCompact K := swing_stability_region_compact h _
  have hm : MapsTo x (Ici 0) K :=
    fun _ ht => swing_stability_region_invariant h he a ⟨ha, le_rfl⟩ x hx _ ht
  have hu := solution_uniform hx hk hm
  have hd : Tendsto (fun t => -p.D * (x t).2 ^ 2) atTop (𝓝 0) := by
    apply tendsto_deriv_zero_of_lyapunov_descent
      ⟨0, fun t ht => swingEnergy_nonneg_on_well h (hm ht).1 (x t).2⟩ (energy_deriv hx)
      (fun _ _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (sq_nonneg _))
    exact (hk.uniformContinuousOn_of_continuous
      (show Continuous (fun z : ℝ × ℝ => -p.D * z.2 ^ 2) by fun_prop).continuousOn).comp hu hm
  have hv : Tendsto (fun t => (x t).2) atTop (𝓝 0) := by
    have hs : Tendsto (fun t => (x t).2 ^ 2) atTop (𝓝 0) := by
      simpa only [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hD.ne'), zero_div] using
        hd.div_const (-p.D)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, sqrt_sq_eq_abs, sqrt_zero] using hs.sqrt
  have ha' : Tendsto (fun t => (swingField p (x t)).2) atTop (𝓝 0) :=
    barbalat_of_tendsto_antiderivative
      ((hk.uniformContinuousOn_of_continuous (field_cont p).snd.continuousOn).comp hu hm)
      (speed_deriv hx) hv
  have hlim : Tendsto x atTop (𝓝 (δ_s p, 0)) := by
    apply hk.tendsto_nhds_of_unique_mapClusterPt
      ((eventually_ge_atTop (0 : ℝ)).mono (fun _ ht => hm ht))
    intro z hz hcluster
    obtain ⟨u, hu', hut⟩ := hcluster.exists_seq_tendsto
    apply equilibrium_in_region h he hz
    exact tendsto_nhds_unique (((field_cont p).continuousAt.tendsto).comp hu')
      ((hv.prodMk_nhds ha').comp hut)
  exact ⟨hv, hlim.fst_nhds⟩

/-- The component containing the low-angle equilibrium in the full strict sublevel. -/
def swingComponent (p : SwingParams) : Set (ℝ × ℝ) :=
  connectedComponentIn {z : ℝ × ℝ | swingEnergy p z.1 z.2 < criticalEnergy p} (δ_s p, 0)

private theorem center_mem (h : p.P_m ∈ Ioo 0 p.P_max) : δ_s p ∈ swingWell p :=
  Ioo_subset_Icc_self (well_interior h)

-- Moving along a radius toward the center decreases both terms separately.
private theorem radial_energy (h : p.P_m ∈ Ioo 0 p.P_max) (hd : δ ∈ swingWell p)
    (ω : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    swingEnergy p (u * δ_s p + v * δ) (v * ω) ≤ swingEnergy p δ ω := by
  rw [split_energy p _ (v * ω), split_energy p δ ω]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) p.M_pos.le)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hv (by linarith))
  · rcases le_total δ (δ_s p) with hl | hr
    · have hm : u * δ_s p + v * δ ∈ Icc δ (δ_s p) :=
        convex_Icc δ (δ_s p) (right_mem_Icc.mpr hl) (left_mem_Icc.mpr hl) hu hv huv
      exact (potential_left h).antitoneOn ⟨hd.1, hl⟩ ⟨hd.1.trans hm.1, hm.2⟩ hm.1
    · have hm : u * δ_s p + v * δ ∈ Icc (δ_s p) δ :=
        convex_Icc (δ_s p) δ (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hu hv huv
      exact (potential_right h).monotoneOn ⟨hm.1, hm.2.trans hd.2⟩ ⟨hr, hd.2⟩ hm.2

theorem swingComponent_eq (h : p.P_m ∈ Ioo 0 p.P_max) :
    swingComponent p =
      {z : ℝ × ℝ | z.1 ∈ swingWell p ∧ swingEnergy p z.1 z.2 < criticalEnergy p} := by
  let S := {z : ℝ × ℝ | swingEnergy p z.1 z.2 < criticalEnergy p}
  have hc : (δ_s p, (0 : ℝ)) ∈ S := by
    change swingEnergy p (δ_s p) 0 < criticalEnergy p
    rw [swingEnergy_eq_zero]
    exact criticalEnergy_pos h
  refine Subset.antisymm ?_ ?_
  · have hs := connectedComponentIn_subset S (δ_s p, 0)
    intro z hz
    exact ⟨trapped h isPreconnected_connectedComponentIn (x := id) continuousOn_id
      (fun _ ht => hs ht) (mem_connectedComponentIn hc) (center_mem h) hz, hs hz⟩
  · have hstar : StarConvex ℝ (δ_s p, (0 : ℝ))
        {z : ℝ × ℝ | z.1 ∈ swingWell p ∧ swingEnergy p z.1 z.2 < criticalEnergy p} := by
      intro z hz u v hu hv huv
      refine ⟨convex_Icc _ _ (center_mem h) hz.1 hu hv huv, ?_⟩
      change swingEnergy p (u * δ_s p + v * z.1) (u * 0 + v * z.2) < criticalEnergy p
      rw [mul_zero, zero_add]
      exact (radial_energy h hz.1 z.2 hu hv huv).trans_lt hz.2
    have hs := (hstar.isPathConnected ⟨center_mem h, hc⟩).isConnected.isPreconnected
    exact hs.subset_connectedComponentIn ⟨center_mem h, hc⟩ (fun _ hz => hz.2)

/-- The strict component is bounded and positively invariant. Every forward
solution from it converges to synchronism under positive damping. -/
theorem swingComponent_stability (h : p.P_m ∈ Ioo 0 p.P_max) (hD : 0 < p.D) :
    Bornology.IsBounded (swingComponent p) ∧ IsForwardInvariant (swingField p) (swingComponent p) ∧
    ∀ z ∈ swingComponent p, ∀ y, IsForwardSolutionOn (swingField p) z (Ici 0) y →
      Tendsto y atTop (𝓝 (δ_s p, 0)) := by
  rw [swingComponent_eq h]
  refine ⟨(swing_stability_region_compact h (criticalEnergy p)).isBounded.subset
    (fun _ hz => ⟨hz.1, hz.2.le⟩), ?_, ?_⟩
  · intro z hz y hy t ht
    have hm := swing_stability_region_invariant h hz.2 z ⟨hz.1, le_rfl⟩ y hy t ht
    exact ⟨hm.1, hm.2.trans_lt hz.2⟩
  · intro z hz y hy
    obtain ⟨hv, hd⟩ := swing_asymptotic_convergence_in_well h hD hz.1 hz.2 hy
    exact hd.prodMk_nhds hv

theorem swingEnergy_pos_on_well (h : p.P_m ∈ Ioo 0 p.P_max)
    (ha : a.1 ∈ swingWell p) (hne : a ≠ (δ_s p, 0)) : 0 < swingEnergy p a.1 a.2 := by
  by_cases hd : a.1 = δ_s p
  · have hv : a.2 ≠ 0 := fun he => hne (Prod.ext hd he)
    rw [split_energy, hd, swingEnergy_eq_zero, add_zero]
    exact mul_pos (mul_pos (by norm_num) p.M_pos) (sq_pos_of_ne_zero hv)
  exact (swingPotential_pos_on_well h ha hd).trans_le (potential_le _ _ _)

/-- Every neighborhood contains an invariant neighborhood of attraction. -/
theorem swing_local_asymptotic_stability (h : p.P_m ∈ Ioo 0 p.P_max) (hD : 0 < p.D)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (δ_s p, 0)) :
    ∃ V ∈ 𝓝 (δ_s p, (0 : ℝ)), V ⊆ U ∧ IsForwardInvariant (swingField p) V ∧
      ∀ z ∈ V, ∀ y, IsForwardSolutionOn (swingField p) z (Ici 0) y →
        Tendsto y atTop (𝓝 (δ_s p, 0)) := by
  let K := swingStabilityRegion p (criticalEnergy p) ∩ (interior U)ᶜ
  have hk : IsCompact K := (swing_stability_region_compact h _).inter_right
    isOpen_interior.isClosed_compl
  have hc : ∃ c ∈ Ioo 0 (criticalEnergy p), swingStabilityRegion p c ⊆ U := by
    by_cases hn : K.Nonempty
    · obtain ⟨z, hz, hm⟩ := hk.exists_isMinOn hn (energy_cont p).continuousOn
      have hne : z ≠ (δ_s p, 0) := fun he => hz.2 (he.symm ▸ mem_interior_iff_mem_nhds.mpr hU)
      obtain ⟨c, hp, hl⟩ := exists_between (swingEnergy_pos_on_well h hz.1.1 hne)
      have hc := hl.trans_le hz.1.2
      refine ⟨c, ⟨hp, hc⟩, fun w hw => ?_⟩
      by_contra hnot
      have hw' : w ∈ K := ⟨⟨hw.1, hw.2.trans hc.le⟩, fun hi => hnot (interior_subset hi)⟩
      exact hl.not_ge ((isMinOn_iff.mp hm w hw').trans hw.2)
    · obtain ⟨c, hp, hl⟩ := exists_between (criticalEnergy_pos h)
      refine ⟨c, ⟨hp, hl⟩, fun w hw => ?_⟩
      by_contra hnot
      exact hn ⟨w, ⟨hw.1, hw.2.trans hl.le⟩, fun hi => hnot (interior_subset hi)⟩
  obtain ⟨c, ⟨hp, hl⟩, hsub⟩ := hc
  refine ⟨swingStabilityRegion p c, ?_, hsub, swing_stability_region_invariant h hl, ?_⟩
  · have hθ : ∀ᶠ z : ℝ × ℝ in 𝓝 (δ_s p, 0), z.1 ∈ swingWell p :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (well_interior h).1 (well_interior h).2)
    have he : swingEnergy p (δ_s p) 0 < c := by rwa [swingEnergy_eq_zero]
    filter_upwards [hθ, (energy_cont p).continuousAt.tendsto.eventually_lt_const
      (show swingEnergy p (δ_s p, 0).1 (δ_s p, (0 : ℝ)).2 < c from he)] with z hz he'
    exact ⟨hz, he'.le⟩
  · intro z hz y hy
    apply (swingComponent_stability h hD).2.2 z _ y hy
    rw [swingComponent_eq h]
    exact ⟨hz.1, hz.2.trans_lt hl⟩

private theorem saddle_direction (p : SwingParams) (r : ℝ)
    (hr : p.M * r ^ 2 + p.D * r = p.P_max * cos (δ_s p)) :
    fderiv ℝ (swingField p) (δ_u p, 0) (1, r) = r • ((1, r) : ℝ × ℝ) := by
  have hd : Differentiable ℝ (swingField p) := by
    unfold swingField
    fun_prop
  have hθ := (hasDerivAt_id' (0 : ℝ)).const_add (δ_u p)
  have hv := (hasDerivAt_id' (0 : ℝ)).mul_const r
  have hc := (hd _).hasFDerivAt.comp_hasDerivAt 0 (hθ.prodMk hv)
  have he := hc.unique (hv.prodMk ((((hθ.sin.const_mul p.P_max).const_sub p.P_m).sub
    (hv.const_mul p.D)).div_const p.M))
  simp only [zero_mul, add_zero, one_mul, mul_one] at he
  rw [he]
  ext
  · simp
  · simp only [Prod.smul_snd, smul_eq_mul, δ_u, cos_pi_sub]
    apply (div_eq_iff p.M_pos.ne').mpr
    linarith only [hr]

/-- The high-angle equilibrium is a hyperbolic saddle. Its Jacobian has
two real eigendirections with eigenvalues of opposite sign. -/
theorem swing_saddle (h : p.P_m ∈ Ioo 0 p.P_max) :
    swingField p (δ_u p, 0) = 0 ∧
    ∃ r s : ℝ, r < 0 ∧ 0 < s ∧
      fderiv ℝ (swingField p) (δ_u p, 0) (1, r) = r • ((1, r) : ℝ × ℝ) ∧
      fderiv ℝ (swingField p) (δ_u p, 0) (1, s) = s • ((1, s) : ℝ × ℝ) := by
  obtain ⟨hs, _, _, he⟩ := swing_equilibria h
  have hp := cos_pos_of_mem_Ioo (show δ_s p ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [hs.1, pi_pos], hs.2⟩)
  let d := p.D ^ 2 + 4 * p.M * p.P_max * cos (δ_s p)
  have hl : p.D ^ 2 < d := lt_add_of_pos_right _
    (mul_pos (mul_pos (mul_pos (by norm_num) p.M_pos) p.P_max_pos) hp)
  have hd := (Real.lt_sqrt p.D_nonneg).mpr hl
  have hsq : √d ^ 2 = p.D ^ 2 + 4 * p.M * p.P_max * cos (δ_s p) :=
    Real.sq_sqrt ((sq_nonneg _).trans hl.le)
  have hm := mul_pos (show (0 : ℝ) < 2 by norm_num) p.M_pos
  refine ⟨field_zero_iff.mpr ⟨rfl, he⟩, (-p.D - √d) / (2 * p.M), (-p.D + √d) / (2 * p.M),
    div_neg_of_neg_of_pos (by linarith [p.D_nonneg]) hm, div_pos (by linarith) hm, ?_, ?_⟩
  all_goals
    apply saddle_direction
    have hM := p.M_pos
    field_simp
    linarith only [hsq]

end ControlPaperLib.Applications

end
