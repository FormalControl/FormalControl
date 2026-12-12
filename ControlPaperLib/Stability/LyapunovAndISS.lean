import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Foundations.GronwallAndComparison
import ControlPaperLib.Foundations.DiscreteDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Lyapunov stability and input-to-state estimates -/

set_option autoImplicit false

namespace ControlPaperLib.Stability

open ControlPaperLib.Foundations Set Filter
open scoped Topology

private theorem classK_radius {α₁ α₂ : ℝ → ℝ} (h₁ : IsClassK α₁) (h₂ : IsClassK α₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ≥ 0, r < δ → α₂ r < α₁ ε := by
  obtain ⟨δ, hδ, hr⟩ := Metric.continuousWithinAt_iff.mp (h₂.continuousOn 0 (by simp))
    (α₁ ε) (h₁.pos hε)
  refine ⟨δ, hδ, fun r h₀ h => ?_⟩
  simpa [h₂.zero_eq, Real.dist_eq, abs_of_nonneg (h₂.nonneg h₀)] using
    hr h₀ (by simpa [Real.dist_eq, abs_of_nonneg h₀] using h)

private theorem energy_antitone {v d : ℝ → ℝ}
    (hd : ∀ t ∈ Ici 0, HasDerivWithinAt v (d t) (Ici 0) t)
    (hle : ∀ t ∈ Ici 0, d t ≤ 0) : AntitoneOn v (Ici 0) := by
  intro s hs t _ hst
  have hsub : Icc s t ⊆ Ici 0 := fun r hr => le_trans hs hr.1
  simpa using exp_decay_on_Icc (k := 0)
    (fun r hr => (hd r (hsub hr)).mono hsub)
    (fun r hr => by simpa using hle r (hsub hr)) t (right_mem_Icc.mpr hst)

section Autonomous

variable {ι : Type*} [Fintype ι]

/-- Every forward solution starting sufficiently close to zero stays within the given radius. -/
def IsLyapunovStable (vf : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (a : (ι → ℝ)) (x : ℝ → (ι → ℝ)), ‖a‖ < δ →
    IsForwardSolutionIci vf a x → ∀ t ≥ 0, ‖x t‖ < ε

variable {vf : (ι → ℝ) → (ι → ℝ)} {V : (ι → ℝ) → ℝ} {DV : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
  {a : (ι → ℝ)} {x : ℝ → (ι → ℝ)}

/-- Class K comparison functions convert nonincreasing energy into stability of the origin. -/
theorem lyapunov_stability_of_nonincreasing_energy {α₁ α₂ : ℝ → ℝ}
    (h₁ : IsClassK α₁) (h₂ : IsClassK α₂)
    (hb : ∀ z, α₁ ‖z‖ ≤ V z ∧ V z ≤ α₂ ‖z‖)
    (hd : ∀ z, HasFDerivAt V (DV z) z) (hflow : ∀ z, DV z (vf z) ≤ 0) :
    IsLyapunovStable vf := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := classK_radius h₁ h₂ hε
  refine ⟨δ, hδ, fun a x ha hx t ht => ?_⟩
  have h := energy_antitone (v := fun s => V (x s))
    (fun s hs => (hd _).comp_hasDerivWithinAt s (hx.2 s hs))
    (fun s _ => hflow (x s)) (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
  simp only [hx.1] at h
  exact lt_of_not_ge fun he => (hsmall _ (norm_nonneg a) ha).not_ge
    ((h₁.strictMonoOn.monotoneOn hε.le (norm_nonneg _) he).trans
      ((hb _).1.trans (h.trans (hb _).2)))

/-- Quadratic energy comparison gives a squared-norm estimate with the energy decay rate. -/
theorem exponential_stability_of_quadratic_lyapunov {α₁ α₂ c : ℝ}
    (h₁ : 0 < α₁) (_h₂ : 0 < α₂) (_hc : 0 < c)
    (hb : ∀ z, α₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ α₂ * ‖z‖ ^ 2)
    (hd : ∀ z, HasFDerivAt V (DV z) z) (hflow : ∀ z, DV z (vf z) ≤ -c * V z)
    (hx : IsForwardSolutionIci vf a x) :
    ∀ t ≥ 0, ‖x t‖ ^ 2 ≤ (α₂ / α₁) * Real.exp (-c * t) * ‖a‖ ^ 2 := by
  intro t ht
  have h := exp_decay_on_Ici (V := fun s => V (x s))
    (fun s hs => (hd _).comp_hasDerivWithinAt s (hx.2 s hs)) (fun s _ => hflow (x s)) t ht
  rw [hx.1] at h
  have he := (hb _).1.trans (h.trans (mul_le_mul_of_nonneg_left (hb a).2 (Real.exp_pos _).le))
  calc
    ‖x t‖ ^ 2 ≤ (Real.exp (-c * t) * (α₂ * ‖a‖ ^ 2)) / α₁ :=
      (le_div_iff₀ h₁).mpr (by simpa [mul_comm α₁] using he)
    _ = _ := by ring

/-- On a compact initial sublevel set, strict descent implies convergence of energy and state. -/
theorem lyapunov_asymptotic_convergence_of_strict_descent {w : (ι → ℝ) → ℝ}
    (hd : ∀ z, HasFDerivAt V (DV z) z) (hV₀ : V 0 = 0) (hV : ∀ z ≠ 0, 0 < V z)
    (hwc : Continuous w) (hw₀ : w 0 = 0) (hw : ∀ z ≠ 0, 0 < w z)
    (hcompact : IsCompact {z | V z ≤ V a}) (hflow : ∀ z, DV z (vf z) ≤ -w z)
    (hx : IsForwardSolutionIci vf a x) :
    Tendsto (fun t => V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have nonneg {g : (ι → ℝ) → ℝ} (hg₀ : g 0 = 0) (hg : ∀ z ≠ 0, 0 < g z) (z : (ι → ℝ)) : 0 ≤ g z := by
    by_cases hz : z = 0
    · simp [hz, hg₀]
    · exact (hg z hz).le
  have hder t (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun s => V (x s)) (DV (x t) (vf (x t))) (Ici 0) t :=
    (hd _).comp_hasDerivWithinAt t (hx.2 t ht)
  have hanti := energy_antitone hder (fun t _ => (hflow _).trans (neg_nonpos.mpr (nonneg hw₀ hw _)))
  have hsub t (ht : 0 ≤ t) : V (x t) ≤ V a := by
    simpa [hx.1] using hanti (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
  have henergy : Tendsto (fun t => V (x t)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall fun t => hb.trans_le (nonneg hV₀ hV _), ?_⟩
    intro ε hε
    suffices ∃ s ≥ 0, V (x s) < ε by
      obtain ⟨s, hs, he⟩ := this
      exact (eventually_ge_atTop s).mono fun t ht => (hanti hs (hs.trans ht) ht).trans_lt he
    by_contra! hstay
    let K := {z | V z ≤ V a} ∩ {z | ε ≤ V z}
    have hK : IsCompact K := hcompact.inter_right (isClosed_le continuous_const hVc)
    have hmem t (ht : 0 ≤ t) : x t ∈ K := ⟨hsub t ht, hstay t ht⟩
    obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨x 0, hmem 0 le_rfl⟩ hwc.continuousOn
    have hm : 0 < w z := hw z fun hz₀ => by
      have h := hz.2
      simp [hz₀, hV₀, hε.not_ge] at h
    have hlin := energy_antitone (v := fun t => V (x t) + w z * t)
      (fun t ht => (hder t ht).add ((hasDerivWithinAt_id t (Ici 0)).const_mul (w z)))
      (fun t ht => by linarith only [hflow (x t), isMinOn_iff.mp hmin _ (hmem t ht)])
    obtain ⟨t, htmax⟩ := exists_gt (max 0 (V a / w z))
    have ht := (le_max_left _ _).trans htmax.le
    have hbig := lt_of_le_of_lt (le_max_right _ _) htmax
    have ht' := hlin (show 0 ∈ Ici (0 : ℝ) by simp) ht ht
    simp only [mul_zero, add_zero, hx.1] at ht'
    linarith only [ht', (div_lt_iff₀ hm).mp hbig, nonneg hV₀ hV (x t)]
  refine ⟨henergy, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let K := {z | V z ≤ V a} ∩ {z : (ι → ℝ) | ε ≤ ‖z‖}
  have hK : IsCompact K := hcompact.inter_right (isClosed_le continuous_const continuous_norm)
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hVc.continuousOn
    have hp := hV z fun hz₀ => by
      have h := hz.2
      simp [hz₀, hε.not_ge] at h
    filter_upwards [eventually_ge_atTop (0 : ℝ), henergy.eventually_lt_const hp] with t ht hlt
    rw [dist_zero_right]
    exact lt_of_not_ge fun h => hlt.not_ge (isMinOn_iff.mp hmin _ ⟨hsub t ht, h⟩)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [dist_zero_right]
    exact lt_of_not_ge fun h => hne ⟨x t, hsub t ht, h⟩

end Autonomous

section Controlled

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  {vf : E → U → E} {V : E → ℝ} {DV : E → E →L[ℝ] ℝ} {a : E} {x : ℝ → E}
  {u : ℝ → U} {α₁ α₂ lam γ B : ℝ}

/-- Bounded inputs add a steady bias to the exponentially decaying initial energy. -/
theorem iss_exp_bound_of_lyapunov (hlam : 0 < lam) (hγ : 0 ≤ γ)
    (_h₁ : 0 < α₁) (_h₂ : 0 < α₂)
    (hb : ∀ z, α₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ α₂ * ‖z‖ ^ 2)
    (hd : ∀ z, HasFDerivAt V (DV z) z)
    (hflow : ∀ z v, DV z (vf z v) ≤ -lam * V z + γ * ‖v‖ ^ 2)
    (hx : IsControlledSolutionIci vf u a x) (hu : ∀ t ≥ 0, ‖u t‖ ≤ B) :
    ∀ t ≥ 0, α₁ * ‖x t‖ ^ 2 ≤ Real.exp (-lam * t) * α₂ * ‖a‖ ^ 2 + (γ / lam) * B ^ 2 := by
  intro t ht
  have he := exp_decay_with_bias_le_on_Ici (V := fun s => V (x s)) hlam
    (mul_nonneg hγ (sq_nonneg B)) (fun s hs => (hd _).comp_hasDerivWithinAt s (hx.2 s hs))
    (fun s hs => (hflow _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu s hs) 2) hγ) _)) t ht
  rw [hx.1] at he
  have h := (hb _).1.trans (he.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hb a).2 (Real.exp_pos _).le) _))
  convert h using 1
  ring

/-- Every strict enlargement of the limiting ISS energy bound holds eventually. -/
theorem iss_ultimate_bound_of_lyapunov (hlam : 0 < lam) (hγ : 0 ≤ γ)
    (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hb : ∀ z, α₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ α₂ * ‖z‖ ^ 2)
    (hd : ∀ z, HasFDerivAt V (DV z) z)
    (hflow : ∀ z v, DV z (vf z v) ≤ -lam * V z + γ * ‖v‖ ^ 2)
    (hx : IsControlledSolutionIci vf u a x) (hu : ∀ t ≥ 0, ‖u t‖ ≤ B) :
    ∀ ε > 0, ∀ᶠ t in atTop, α₁ * ‖x t‖ ^ 2 < (γ / lam) * B ^ 2 + ε := by
  have h := iss_exp_bound_of_lyapunov hlam hγ h₁ h₂ hb hd hflow hx hu
  have hlim : Tendsto (fun t : ℝ => Real.exp (-lam * t) * α₂ * ‖a‖ ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam))).mul_const α₂).mul_const (‖a‖ ^ 2)
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually_lt_const hε] with t ht he
  linarith only [h t ht, he]

end Controlled

section Switched

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous trajectory following a fixed mode on each interval of a divergent partition. -/
def IsSwitchedTrajectory (vf : ι → E → E) (tSeq : ℕ → ℝ) (mode : ℕ → ι) (x : ℝ → E) : Prop :=
  tSeq 0 = 0 ∧ StrictMono tSeq ∧ Tendsto tSeq atTop atTop ∧ ContinuousOn x (Ici 0) ∧
    ∀ k, ∀ t ∈ Icc (tSeq k) (tSeq (k + 1)),
      HasDerivWithinAt x (vf (mode k) (x t)) (Icc (tSeq k) (tSeq (k + 1))) t

/-- Bound on the number of switches since time zero, evaluated at each switching time. -/
def AverageDwellTimeBound (tSeq : ℕ → ℝ) (N₀ τa : ℝ) : Prop :=
  ∀ k : ℕ, (k : ℝ) ≤ N₀ + tSeq k / τa

/-- Mode decay dominates the accumulated switch factors when the average dwell time is large enough. -/
theorem switched_adt_exponential_stability {vf : ι → E → E} {V : ι → E → ℝ}
    {α₁ α₂ μ lam N₀ τa : ℝ} {tSeq : ℕ → ℝ} {mode : ℕ → ι} {x : ℝ → E}
    (h₁ : 0 < α₁) (_h₂ : 0 < α₂) (hμ : 1 ≤ μ) (hτ : 0 < τa) (hrate : Real.log μ < lam * τa)
    (hb : ∀ p z, α₁ * ‖z‖ ^ 2 ≤ V p z ∧ V p z ≤ α₂ * ‖z‖ ^ 2)
    (hjump : ∀ p q z, V q z ≤ μ * V p z)
    (hd : ∀ p z, ∃ D : E →L[ℝ] ℝ, HasFDerivAt (V p) D z ∧ D (vf p z) ≤ -lam * V p z)
    (hx : IsSwitchedTrajectory vf tSeq mode x) (hadt : AverageDwellTimeBound tSeq N₀ τa) :
    0 < lam - Real.log μ / τa ∧ ∀ t ≥ 0, ‖x t‖ ^ 2 ≤
      (α₂ / α₁) * μ ^ N₀ * Real.exp (-(lam - Real.log μ / τa) * t) * ‖x 0‖ ^ 2 := by
  obtain ⟨h0, hs, hdiv, _, hder⟩ := hx
  choose D hD hdec using hd
  have hμ₀ : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hchain := piecewise_exp_decay_with_jump (V := fun k t => V (mode k) (x t))
    h0 hs hμ₀.le (fun k => exp_decay_on_Icc
      (fun t ht => (hD (mode k) (x t)).comp_hasDerivWithinAt t (hder k t ht))
      (fun t _ => hdec (mode k) (x t))) (fun k => hjump _ _ _)
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hτ).mpr hrate), fun t ht => ?_⟩
  obtain ⟨k, _, hk, hk'⟩ := hdiv.exists_le_lt_succ (show tSeq 0 ≤ t by rwa [h0])
  have hcount := (hadt k).trans
    (add_le_add_right (div_le_div_of_nonneg_right hk hτ.le) N₀)
  have hfactor : μ ^ k * Real.exp (-lam * t) ≤
      μ ^ N₀ * Real.exp (-(lam - Real.log μ / τa) * t) := by
    rw [← Real.rpow_natCast μ k, Real.rpow_def_of_pos hμ₀, Real.rpow_def_of_pos hμ₀,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    calc
      _ ≤ Real.log μ * (N₀ + t / τa) + -lam * t :=
        add_le_add_left (mul_le_mul_of_nonneg_left hcount (Real.log_nonneg hμ)) _
      _ = _ := by ring
  have henergy := (hb (mode k) (x t)).1.trans (hchain k t ⟨hk, hk'.le⟩)
  have hfinal := henergy.trans (mul_le_mul hfactor (hb (mode 0) (x 0)).2
    ((mul_nonneg h₁.le (sq_nonneg _)).trans (hb (mode 0) (x 0)).1)
    (mul_nonneg (Real.rpow_nonneg hμ₀.le _) (Real.exp_pos _).le))
  calc
    ‖x t‖ ^ 2 ≤ (μ ^ N₀ * Real.exp (-(lam - Real.log μ / τa) * t) *
        (α₂ * ‖x 0‖ ^ 2)) / α₁ :=
      (le_div_iff₀ h₁).mpr (by simpa [mul_comm α₁] using hfinal)
    _ = _ := by ring

end Switched

section Discrete

variable {E U W : Type*} [NormedAddCommGroup E]
  {f : E → U → W → E} {V : E → ℝ} {u : ℕ → U} {w : ℕ → W}

/-- Uniform Lyapunov descent gives both stability and convergence for every discrete solution. -/
theorem discrete_lyapunov_asymptotic_stability {α₁ α₂ : ℝ → ℝ} {c : ℝ}
    (h₁ : IsClassK α₁) (h₂ : IsClassK α₂) (hc : 0 < c)
    (hb : ∀ z, α₁ ‖z‖ ≤ V z ∧ V z ≤ α₂ ‖z‖)
    (hstep : ∀ z v d, V (f z v d) + c * ‖z‖ ^ 2 ≤ V z) :
    (∀ ε > 0, ∃ δ > 0, ∀ (a : E) (x : ℕ → E), ‖a‖ < δ →
      IsDiscreteSolution f a u w x → ∀ k, ‖x k‖ < ε) ∧
    (∀ (a : E) (x : ℕ → E), IsDiscreteSolution f a u w x → Tendsto x atTop (𝓝 0)) := by
  have htraj {a : E} {x : ℕ → E} (hx : IsDiscreteSolution f a u w x) (k : ℕ) :
      V (x (k + 1)) + c * ‖x k‖ ^ 2 ≤ V (x k) := by
    rw [hx.2 k]
    exact hstep _ _ _
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := classK_radius h₁ h₂ hε
    refine ⟨δ, hδ, fun a x ha hx k => ?_⟩
    have hmono : Antitone (fun n => V (x n)) := antitone_nat_of_succ_le fun n =>
      (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))).trans (htraj hx n)
    have he : V (x k) ≤ V a := by simpa only [hx.1] using hmono (Nat.zero_le k)
    exact lt_of_not_ge fun h => (hsmall _ (norm_nonneg a) ha).not_ge
      ((h₁.strictMonoOn.monotoneOn hε.le (norm_nonneg _) h).trans
        ((hb _).1.trans (he.trans (hb _).2)))
  · intro a x hx
    have hlim := discrete_tendsto_zero_of_lyapunov_descent (J := fun k => V (x k))
      (fun k => (h₁.nonneg (norm_nonneg _)).trans (hb (x k)).1) hc
      (fun k => sq_nonneg ‖x k‖) (htraj hx)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const (sq_pos_of_pos hε)] with k hk
    rw [dist_zero_right]
    exact lt_of_not_ge fun h => hk.not_ge (pow_le_pow_left₀ hε.le h 2)

/-- A discrete ISS estimate with a finite-time transient and an eventual bound for every margin. -/
theorem discrete_iss_ultimate_bound [NormedAddCommGroup U] {a : E} {x : ℕ → E}
    {α₁ α₂ ρ γ B : ℝ} (_h₁ : 0 < α₁) (_h₂ : 0 < α₂) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hγ : 0 ≤ γ) (hb : ∀ z, α₁ * ‖z‖ ^ 2 ≤ V z ∧ V z ≤ α₂ * ‖z‖ ^ 2)
    (hstep : ∀ z v d, V (f z v d) ≤ ρ * V z + γ * ‖v‖ ^ 2)
    (hx : IsDiscreteSolution f a u w x) (hu : ∀ k, ‖u k‖ ≤ B) :
    (∀ k : ℕ, α₁ * ‖x k‖ ^ 2 ≤ ρ ^ k * (α₂ * ‖a‖ ^ 2) + γ * B ^ 2 / (1 - ρ)) ∧
    (∀ ε > 0, ∀ᶠ k in atTop, α₁ * ‖x k‖ ^ 2 < γ * B ^ 2 / (1 - ρ) + ε) := by
  have he := discrete_geometric_decay_with_bias (v := fun k => V (x k)) hρ hρ₁
    (mul_nonneg hγ (sq_nonneg B)) (fun k => by
      rw [hx.2 k]
      exact (hstep _ _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hu k) 2) hγ) _))
  have hfinite k := (hb (x k)).1.trans ((he k).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hb (x 0)).2 (pow_nonneg hρ k)) _))
  simp only [hx.1] at hfinite
  refine ⟨hfinite, fun ε hε => ?_⟩
  have hlim : Tendsto (fun k : ℕ => ρ ^ k * (α₂ * ‖a‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁).mul_const (α₂ * ‖a‖ ^ 2)
  filter_upwards [hlim.eventually_lt_const hε] with k hk
  linarith only [hfinite k, hk]

end Discrete

end ControlPaperLib.Stability
