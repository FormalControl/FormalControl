import ControlPaperLib.Composition.PassivityAndSmallGain
import ControlPaperLib.Stability.LyapunovAndISS
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Interconnection and damping assignment passivity-based control

The desired port-Hamiltonian system shares the plant input matrix. The drift
may in particular be the open-loop port-Hamiltonian drift. Matching concerns
the vector fields, so it requires no choice of solutions to an ODE.

Reference: Ortega, van der Schaft, Maschke and Escobar, Automatica 38 (2002), 585–596.
-/

set_option autoImplicit false

namespace ControlPaperLib.Composition

open ControlPaperLib.Foundations Matrix Set Filter
open scoped Matrix Topology

noncomputable section

variable {n m p : ℕ} {d : PortHamiltonian n m}
  {f : (Fin n → ℝ) → Fin n → ℝ} {u : (Fin n → ℝ) → Fin m → ℝ}
  {a e : Fin n → ℝ} {x : ℝ → Fin n → ℝ}

/-- The plant under state feedback has the desired unforced dynamics. -/
def SatisfiesIDAPBCMatching (d : PortHamiltonian n m)
    (f : (Fin n → ℝ) → Fin n → ℝ) (u : (Fin n → ℝ) → Fin m → ℝ) : Prop :=
  ∀ z, f z + d.G z *ᵥ u z = (d.J z - d.R z) *ᵥ d.gradH z

/-- Recover a feedback from the required drift correction. -/
def idaPBCFeedback (d : PortHamiltonian n m) (f : (Fin n → ℝ) → Fin n → ℝ)
    (gPin : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) : Fin m → ℝ :=
  gPin z *ᵥ ((d.J z - d.R z) *ᵥ d.gradH z - f z)

section Matching

variable {gPerp : (Fin n → ℝ) → Matrix (Fin p) (Fin n) ℝ}
  {gPin : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}

/-- Every matching law satisfies the projected equation, independently of any inverse. -/
theorem idaPBC_matching_necessary (hm : SatisfiesIDAPBCMatching d f u)
    (hann : ∀ z, gPerp z * d.G z = 0) (z : Fin n → ℝ) :
    gPerp z *ᵥ ((d.J z - d.R z) *ᵥ d.gradH z - f z) = 0 := by
  rw [← hm z, add_sub_cancel_left, mulVec_mulVec, hann, zero_mulVec]

/-- A right inverse on the kernel of the annihilator suffices for reconstruction. -/
theorem idaPBC_matching_sufficient
    (hinv : ∀ z v, gPerp z *ᵥ v = 0 → (d.G z * gPin z) *ᵥ v = v)
    (hproj : ∀ z, gPerp z *ᵥ ((d.J z - d.R z) *ᵥ d.gradH z - f z) = 0) :
    SatisfiesIDAPBCMatching d f (idaPBCFeedback d f gPin) := by
  intro z
  rw [idaPBCFeedback, mulVec_mulVec, hinv z _ (hproj z), add_sub_cancel]

/-- Solvability is equivalent to the left-annihilator criterion. -/
theorem idaPBC_matching_iff (hann : ∀ z, gPerp z * d.G z = 0)
    (hinv : ∀ z v, gPerp z *ᵥ v = 0 → (d.G z * gPin z) *ᵥ v = v) :
    (∃ law, SatisfiesIDAPBCMatching d f law) ↔
      ∀ z, gPerp z *ᵥ ((d.J z - d.R z) *ᵥ d.gradH z - f z) = 0 :=
  ⟨fun ⟨_, hm⟩ => idaPBC_matching_necessary hm hann,
    fun h => ⟨_, idaPBC_matching_sufficient hinv h⟩⟩

end Matching

/-- Matching preserves the external port for every additional input. -/
theorem idaPBC_closedLoop_portHamiltonian (hm : SatisfiesIDAPBCMatching d f u)
    (z : Fin n → ℝ) (v : Fin m → ℝ) :
    f z + d.G z *ᵥ (u z + v) = d.vectorField z v := by
  rw [mulVec_add, ← add_assoc, hm z, PortHamiltonian.vectorField]

/-- Power dissipated by the assigned damping matrix. -/
def idaPBCDissipation (d : PortHamiltonian n m) (z : Fin n → ℝ) : ℝ :=
  d.gradH z ⬝ᵥ (d.R z *ᵥ d.gradH z)

private theorem matched_solution (hm : SatisfiesIDAPBCMatching d f u)
    (hx : IsForwardSolutionIci (fun z => f z + d.G z *ᵥ u z) a x) :
    IsControlledSolutionIci d.vectorField (fun _ => 0) a x := by
  refine ⟨hx.1, fun t ht => ?_⟩
  rw [← idaPBC_closedLoop_portHamiltonian hm, add_zero]
  exact hx.2 t ht

/-- Exact energy balance, including the right derivative at the initial time. -/
theorem idaPBC_energy_dissipation (hm : SatisfiesIDAPBCMatching d f u)
    (hx : IsForwardSolutionIci (fun z => f z + d.G z *ᵥ u z) a x) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (d.H ∘ x) (-idaPBCDissipation d (x t)) (Ici 0) t ∧
      -idaPBCDissipation d (x t) ≤ 0 := by
  refine ⟨?_, neg_nonpos.mpr (d.psd_R _ _)⟩
  simpa only [dotProduct_zero, zero_sub, idaPBCDissipation] using
    d.energy_balance (matched_solution hm hx) t ht

private theorem matched_energy_antitone (hm : SatisfiesIDAPBCMatching d f u)
    (hx : IsForwardSolutionIci (fun z => f z + d.G z *ᵥ u z) a x) :
    AntitoneOn (d.H ∘ x) (Ici 0) :=
  storage_antitone_of_zero_input (d.isPassive (matched_solution hm hx)) (fun _ _ => rfl)

/-- The new passive output is the transpose of the common input matrix applied
to the shaped energy gradient. -/
theorem idaPBC_damping_injection_passive (hm : SatisfiesIDAPBCMatching d f u)
    {v : ℝ → Fin m → ℝ}
    (hx : IsControlledSolutionIci (fun z w => f z + d.G z *ᵥ (u z + w)) v a x) :
    IsPassiveTrajectory (d.H ∘ x) v (d.output ∘ x) := by
  simp_rw [idaPBC_closedLoop_portHamiltonian hm] at hx
  exact d.isPassive hx

/-- A semidefinite gain gives extra dissipation exactly outside its kernel. -/
theorem idaPBC_damping_injection (hm : SatisfiesIDAPBCMatching d f u)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    (hx : IsForwardSolutionIci (fun z => f z + d.G z *ᵥ (u z + -(K *ᵥ d.output z))) a x)
    (t : ℝ) (ht : 0 ≤ t) :
    let y := d.output (x t)
    let rate := -idaPBCDissipation d (x t) - y ⬝ᵥ (K *ᵥ y)
    HasDerivWithinAt (d.H ∘ x) rate (Ici 0) t ∧ rate ≤ -idaPBCDissipation d (x t) ∧
      (rate < -idaPBCDissipation d (x t) ↔ K *ᵥ y ≠ 0) := by
  have hc : IsControlledSolutionIci d.vectorField (fun s => -(K *ᵥ d.output (x s))) a x := by
    simp_rw [idaPBC_closedLoop_portHamiltonian hm] at hx
    exact hx
  let y := d.output (x t)
  have hp : 0 ≤ y ⬝ᵥ (K *ᵥ y) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg y
  have hz : y ⬝ᵥ (K *ᵥ y) = 0 ↔ K *ᵥ y = 0 := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_zero_iff (x := y)
  refine ⟨?_, sub_le_self _ hp, (sub_lt_self_iff _).trans (hp.lt_iff_ne.trans ?_)⟩
  · have hd := d.energy_balance hc t ht
    rw [dotProduct_neg, neg_sub_left, add_comm, ← neg_sub_left] at hd
    exact hd
  · exact ne_comm.trans (not_congr hz)

private theorem shaped_energy_continuous (d : PortHamiltonian n m) : Continuous d.H :=
  continuous_iff_continuousAt.mpr fun z => by
    obtain ⟨_, hd, _⟩ := d.hasFDeriv_H z
    exact hd.continuousAt

/-- A strict local minimum is a stable equilibrium. A compact sphere inside
the strict-minimum neighborhood separates small initial energies from escape. -/
theorem idaPBC_lyapunov_stability (hm : SatisfiesIDAPBCMatching d f u)
    (hmin : ∀ᶠ z in 𝓝 e, z ≠ e → d.H e < d.H z) :
    f e + d.G e *ᵥ u e = 0 ∧
    ∀ ε > 0, ∃ δ > 0, ∀ a x, dist a e < δ →
      IsForwardSolutionIci (fun z => f z + d.G z *ᵥ u z) a x →
      ∀ t ≥ 0, dist (x t) e < ε := by
  constructor
  · have hl : IsLocalMin d.H e := by
      filter_upwards [hmin] with z hz
      exact le_of_eq_or_lt ((eq_or_ne z e).imp (fun h => congrArg d.H h.symm) hz)
    obtain ⟨L, hL, hgrad⟩ := d.hasFDeriv_H e
    have hg : d.gradH e = 0 := dotProduct_eq_zero _ fun v => by
      rw [← hgrad v, hl.hasFDerivAt_eq_zero hL]
      rfl
    rw [hm e, hg, mulVec_zero]
  intro ε hε
  obtain ⟨ρ, hρ, hlocal⟩ := Metric.eventually_nhds_iff.mp hmin
  let r := min ε (ρ / 2)
  have hr : 0 < r := lt_min hε (half_pos hρ)
  have hc := shaped_energy_continuous d
  obtain ⟨b, hb, hbarrier⟩ := (isCompact_sphere e r).exists_forall_le' hc.continuousOn
    (a := d.H e) (fun z hz => by
      have heq := Metric.mem_sphere.mp hz
      exact hlocal (heq.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)))
        (dist_pos.mp (hr.trans_eq heq.symm)))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.tendsto.eventually_lt_const hb)
  refine ⟨min r δ, lt_min hr hδ, fun a x ha hx t ht => ?_⟩
  obtain ⟨har, haδ⟩ := lt_min_iff.mp ha
  apply lt_of_lt_of_le _ (min_le_left ε (ρ / 2))
  by_contra! hfar
  have hcDist : ContinuousOn (fun s => dist (x s) e) (Icc 0 t) :=
    (continuous_id.dist continuous_const).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht hcDist
    (show r ∈ Icc (dist (x 0) e) (dist (x t) e) from ⟨by rw [hx.1]; exact har.le, hfar⟩)
  have hle : d.H (x s) ≤ d.H a := by
    simpa only [Function.comp_apply, hx.1] using
      matched_energy_antitone hm hx self_mem_Ici hs.1 hs.1
  exact (hsmall haδ).not_ge ((hbarrier _ (Metric.mem_sphere.mpr heq)).trans hle)

/-- Quadratic bounds on energy and dissipation yield an explicit squared-distance rate. -/
theorem idaPBC_exponential_stability (hm : SatisfiesIDAPBCMatching d f u)
    {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hb : ∀ z, α * dist z e ^ 2 ≤ d.H z ∧ d.H z ≤ β * dist z e ^ 2)
    (hd : ∀ z, c * dist z e ^ 2 ≤ idaPBCDissipation d z)
    (hx : IsForwardSolutionIci (fun z => f z + d.G z *ᵥ u z) a x) :
    0 < c / β ∧ ∀ t ≥ 0, dist (x t) e ^ 2 ≤
      (β / α) * Real.exp (-(c / β) * t) * dist a e ^ 2 := by
  have hr := div_pos hc hβ
  refine ⟨hr, fun t ht => ?_⟩
  have hdec (z) : -idaPBCDissipation d z ≤ -(c / β) * d.H z := by
    rw [neg_mul, neg_le_neg_iff]
    calc
      _ ≤ (c / β) * (β * dist z e ^ 2) := mul_le_mul_of_nonneg_left (hb z).2 hr.le
      _ ≤ _ := by rw [← mul_assoc, div_mul_cancel₀ _ hβ.ne']; exact hd z
  have he := exp_decay_on_Ici (V := d.H ∘ x)
    (fun s hs => (idaPBC_energy_dissipation hm hx s hs).1) (fun s _ => hdec (x s)) t ht
  simp only [Function.comp_apply, hx.1] at he
  have h := (hb _).1.trans (he.trans (mul_le_mul_of_nonneg_left (hb a).2 (Real.exp_pos _).le))
  calc
    _ ≤ (Real.exp (-(c / β) * t) * (β * dist a e ^ 2)) / α :=
      (le_div_iff₀ hα).mpr (by simpa only [mul_comm α] using h)
    _ = _ := by ring

section LaSalle

variable {b : ℝ} {φ : ℝ → (Fin n → ℝ) → Fin n → ℝ}

local notation "Ω" => connectedComponentIn (Set.preimage d.H (Iic b)) e

/-- LaSalle's principle for the matched continuous semiflow. The invariant-set
hypothesis excludes nontrivial forward orbits contained in the zero-dissipation
set. The entire sublevel component belongs to the basin of attraction. -/
theorem idaPBC_asymptotic_stability (hm : SatisfiesIDAPBCMatching d f u)
    (hmin : ∀ᶠ z in 𝓝 e, z ≠ e → d.H e < d.H z)
    (hb : d.H e < b) (hcompact : IsCompact {z | d.H z ≤ b})
    (hsol : ∀ z ∈ Ω, IsForwardSolutionIci (fun w => f w + d.G w *ᵥ u w) z (fun t => φ t z))
    (hcont : ∀ t ≥ 0, ContinuousOn (φ t) Ω)
    (hflow : ∀ z ∈ Ω, ∀ s ≥ 0, ∀ t ≥ 0, φ t (φ s z) = φ (s + t) z)
    (hinv : ∀ z ∈ Ω, (∀ t ≥ 0, idaPBCDissipation d (φ t z) = 0) → z = e) :
    f e + d.G e *ᵥ u e = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ a x, dist a e < δ →
      IsForwardSolutionIci (fun z => f z + d.G z *ᵥ u z) a x →
      ∀ t ≥ 0, dist (x t) e < ε) ∧
    Ω ∈ 𝓝 e ∧ ∀ a ∈ Ω, Tendsto (fun t => φ t a) atTop (𝓝 e) := by
  obtain ⟨heq, hstable⟩ := idaPBC_lyapunov_stability hm hmin
  have hc := shaped_energy_continuous d
  refine ⟨heq, hstable, ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.tendsto.eventually_lt_const hb)
    exact mem_of_superset (Metric.ball_mem_nhds e hr)
      ((convex_ball e r).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hr) (fun _ hz => (hball hz).le))
  intro a ha
  have hsub : Ω ⊆ {z | d.H z ≤ b} := connectedComponentIn_subset _ _
  have hcl := closure_minimal hsub hcompact.isClosed
  have hΩ : IsCompact Ω := by
    have hclosed : closure Ω ⊆ Ω :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hb.le)) hcl
    rw [← Subset.antisymm hclosed subset_closure]
    exact hcompact.of_isClosed_subset isClosed_closure hcl
  have hx := hsol a ha
  have hanti := matched_energy_antitone hm hx
  have hmem (t : ℝ) (ht : 0 ≤ t) : φ t a ∈ Ω := by
    rw [connectedComponentIn_eq ha]
    apply (isPreconnected_Ici.image _ hx.continuousOn).subset_connectedComponentIn
      ⟨0, self_mem_Ici, hx.1⟩ _ (mem_image_of_mem _ ht)
    rintro _ ⟨s, hs, rfl⟩
    have hle := hanti self_mem_Ici hs hs
    simp only [Function.comp_apply, hx.1] at hle
    exact hle.trans (hsub ha)
  apply hΩ.tendsto_nhds_of_unique_mapClusterPt ((eventually_ge_atTop 0).mono hmem)
  intro z hz hcluster
  obtain ⟨τ, hτ, htop⟩ := hcluster.exists_seq_tendsto
  have hτ₀ := htop.eventually (eventually_ge_atTop 0)
  have hτΩ := tendsto_nhdsWithin_iff.mpr ⟨hτ, hτ₀.mono fun i hi => hmem (τ i) hi⟩
  -- Every cluster point realizes the infimum of energy along the original orbit.
  have hlower (s : ℝ) (hs : 0 ≤ s) : d.H z ≤ d.H (φ s a) := by
    apply le_of_tendsto ((hc.tendsto z).comp hτ)
    filter_upwards [htop.eventually (eventually_ge_atTop s)] with i hi
    exact hanti hs (hs.trans hi) hi
  have hzsol := hsol z hz
  have hconstant (t : ℝ) (ht : 0 ≤ t) : d.H (φ t z) = d.H z := by
    apply le_antisymm
    · simpa only [Function.comp_apply, hzsol.1] using
        matched_energy_antitone hm hzsol self_mem_Ici ht ht
    · apply ge_of_tendsto ((hc.tendsto _).comp ((hcont t ht z hz).tendsto.comp hτΩ))
      filter_upwards [hτ₀] with i hi
      change d.H z ≤ d.H (φ t (φ (τ i) a))
      rw [hflow a ha _ hi _ ht]
      exact hlower _ (add_nonneg hi ht)
  apply hinv z hz
  intro t ht
  have hd := (idaPBC_energy_dissipation hm hzsol t ht).1
  have hzero := (hasDerivWithinAt_const t (Ici 0) (d.H z)).congr
    (f₁ := d.H ∘ fun s => φ s z) hconstant (hconstant t ht)
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht
  exact neg_eq_zero.mp ((hd.derivWithin hu).symm.trans (hzero.derivWithin hu))

end LaSalle

end
end ControlPaperLib.Composition
