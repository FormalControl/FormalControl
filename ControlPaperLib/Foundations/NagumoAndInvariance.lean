import ControlPaperLib.CertificateCheckers.Core
import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Forward invariance for autonomous trajectories -/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Set Filter
open scoped Topology Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every forward solution starting in the set stays in it for all nonnegative time. -/
def IsForwardInvariant (vf : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → E, IsForwardSolutionOn vf x₀ (Ici 0) x → ∀ t ≥ 0, x t ∈ S

/-- Invariance along every solution defined on a finite time interval. -/
def IsForwardInvariantSegment (vf : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ T > (0 : ℝ), ∀ x : ℝ → E,
    IsForwardSolutionOn vf x₀ (Icc 0 T) x → ∀ t ∈ Icc 0 T, x t ∈ S

theorem isForwardInvariant_inter {vf : E → E} {S U : Set E}
    (hS : IsForwardInvariant vf S) (hU : IsForwardInvariant vf U) :
    IsForwardInvariant vf (S ∩ U) :=
  fun a ha x hx t ht => ⟨hS a ha.1 x hx t ht, hU a ha.2 x hx t ht⟩

/-- Continuous induction along a trajectory with right-local persistence in a closed set. -/
theorem mem_of_isClosed_of_right_persistence {X : Type*} [TopologicalSpace X]
    {S : Set X} {x : ℝ → X} (hS : IsClosed S) (hx : ContinuousOn x (Ici 0))
    (h₀ : x 0 ∈ S) (hp : ∀ t ≥ 0, x t ∈ S →
      ∃ δ > (0 : ℝ), ∀ s ∈ Icc t (t + δ), x s ∈ S) : ∀ t ≥ 0, x t ∈ S := by
  intro T hT
  have hc : IsClosed ((x ⁻¹' S) ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (hx.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc hS
  apply hc.Icc_subset_of_forall_mem_nhdsWithin h₀ ?_ (right_mem_Icc.mpr hT)
  rintro t ⟨hmem, ht, _⟩
  obtain ⟨δ, hδ, hd⟩ := hp t ht hmem
  exact (nhdsGT_basis_Ioc t).mem_iff.mpr
    ⟨t + δ, lt_add_of_pos_right _ hδ, fun s hs => hd s ⟨hs.1.le, hs.2⟩⟩

private theorem invariant_of_eventually_right {vf : E → E} {S : Set E} (hS : IsClosed S)
    (hp : ∀ (x : ℝ → E) (t : ℝ), x t ∈ S → HasDerivWithinAt x (vf (x t)) (Ioi t) t →
      ∀ᶠ s in 𝓝[>] t, x s ∈ S) : IsForwardInvariant vf S := by
  intro a ha x hx
  apply mem_of_isClosed_of_right_persistence hS (fun t ht => (hx.2 t ht).continuousWithinAt)
    (hx.1.symm ▸ ha)
  intro t ht hmem
  have hd := (hx.2 t ht).mono (show Ioi t ⊆ Ici 0 from fun _ hs => ht.trans hs.le)
  obtain ⟨u, htu, hu⟩ := (nhdsGT_basis_Ioc t).eventually_iff.mp (hp x t hmem hd)
  refine ⟨u - t, sub_pos.mpr htu, fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | hts
  · exact hmem
  · exact hu ⟨hts, (add_sub_cancel t u ▸ hs.2 : s ≤ u)⟩

private theorem eventually_upper {f : ℝ → ℝ} {t d c : ℝ}
    (hd : HasDerivWithinAt f d (Ioi t) t) (hc : f t ≤ c) (hin : f t = c → d < 0) :
    ∀ᶠ s in 𝓝[>] t, f s ≤ c := by
  rcases hc.lt_or_eq with h | h
  · exact (hd.continuousWithinAt.tendsto.eventually_lt_const h).mono fun _ => le_of_lt
  · have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
    filter_upwards [hs.eventually_lt_const (hin h), self_mem_nhdsWithin] with s hsl hts
    exact ((slope_neg_iff_of_le (show t < s from hts).le).mp hsl).le.trans h.le

private theorem eventually_lower {f : ℝ → ℝ} {t d c : ℝ}
    (hd : HasDerivWithinAt f d (Ioi t) t) (hc : c ≤ f t) (hin : f t = c → 0 < d) :
    ∀ᶠ s in 𝓝[>] t, c ≤ f s := by
  have hu := eventually_upper hd.neg (neg_le_neg hc)
    (fun h => neg_lt_zero.mpr (hin (neg_inj.mp h)))
  exact hu.mono fun _ hs => le_of_neg_le_neg hs

/-- Closed axis-aligned box in real coordinate space. -/
def ClosedBox {n : ℕ} (lo hi : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

theorem closedBox_isClosed {n : ℕ} (lo hi : Fin n → ℝ) : IsClosed (ClosedBox lo hi) := by
  change IsClosed {x : Fin n → ℝ | ∀ i, x i ∈ Icc (lo i) (hi i)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

theorem closedBox_isForwardInvariant_of_strict_inward {n : ℕ} {lo hi : Fin n → ℝ}
    {vf : (Fin n → ℝ) → Fin n → ℝ} (hin : ∀ x ∈ ClosedBox lo hi, ∀ i,
      (x i = lo i → 0 < vf x i) ∧ (x i = hi i → vf x i < 0)) :
    IsForwardInvariant vf (ClosedBox lo hi) := by
  apply invariant_of_eventually_right (closedBox_isClosed lo hi)
  intro x t hmem hd
  apply eventually_all.mpr
  intro i
  have hdi := hasDerivWithinAt_pi.mp hd i
  exact (eventually_lower hdi (hmem i).1 (hin _ hmem i).1).and
    (eventually_upper hdi (hmem i).2 (hin _ hmem i).2)

theorem ratBox_isForwardInvariant_of_strict_inward {n : ℕ} {B : CertificateCheckers.RatBox n}
    {vf : (Fin n → ℝ) → Fin n → ℝ} (hin : ∀ x, B.mem x → ∀ i,
      (x i = ((B i).lo : ℝ) → 0 < vf x i) ∧ (x i = ((B i).hi : ℝ) → vf x i < 0)) :
    IsForwardInvariant vf {x | B.mem x} :=
  closedBox_isForwardInvariant_of_strict_inward
    (lo := fun i => ((B i).lo : ℝ)) (hi := fun i => ((B i).hi : ℝ)) hin

/-- The intersection of the closed half-spaces specified by the rows of a matrix. -/
def Polytope {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j, (A *ᵥ x) j ≤ b j}

theorem polytope_isForwardInvariant_of_strict_inward {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {vf : (Fin n → ℝ) → Fin n → ℝ}
    (hin : ∀ x ∈ Polytope A b, ∀ j, (A *ᵥ x) j = b j → (A *ᵥ vf x) j < 0) :
    IsForwardInvariant vf (Polytope A b) := by
  apply invariant_of_eventually_right
  · simp only [Polytope, ofPred_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_le _ continuous_const
    change Continuous (fun z : Fin n → ℝ => ∑ i, A j i * z i)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  intro x t hmem hd
  apply eventually_all.mpr
  intro j
  apply eventually_upper (f := fun s => (A *ᵥ x s) j) (d := (A *ᵥ vf (x t)) j)
    _ (hmem j) (hin _ hmem j)
  exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivWithinAt_pi.mp hd i).const_mul (A j i)

theorem superlevel_isForwardInvariant_of_strict_boundary {vf : E → E} {h : E → ℝ}
    {Dh : E → E →L[ℝ] ℝ} (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hin : ∀ z, h z = 0 → 0 < Dh z (vf z)) : IsForwardInvariant vf {z | 0 ≤ h z} := by
  apply invariant_of_eventually_right (isClosed_le continuous_const
    (continuous_iff_continuousAt.mpr fun z => (hh z).continuousAt))
  intro x t hmem hd
  exact eventually_lower ((hh (x t)).comp_hasDerivWithinAt t hd) hmem (hin _)

/-- The integrating factor gives invariance for any real gain. -/
theorem superlevel_isForwardInvariant_of_global_linear_cbf {vf : E → E} {h : E → ℝ}
    {Dh : E → E →L[ℝ] ℝ} {γ : ℝ} (hh : ∀ z, HasFDerivAt h (Dh z) z)
    (hcbf : ∀ z, -γ * h z ≤ Dh z (vf z)) : IsForwardInvariant vf {z | 0 ≤ h z} := by
  intro a ha x hx t ht
  let w (s : ℝ) := Real.exp (γ * s) * h (x s)
  have hd (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt w
      (Real.exp (γ * s) * γ * h (x s) + Real.exp (γ * s) * Dh (x s) (vf (x s))) (Ici 0) s := by
    have he : HasDerivAt (fun r => Real.exp (γ * r)) (Real.exp (γ * s) * γ) s := by
      simpa using ((hasDerivAt_id s).const_mul γ).exp
    exact he.hasDerivWithinAt.mul ((hh _).comp_hasDerivWithinAt s (hx.2 s hs))
  have hm : MonotoneOn w (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun s hs => (hd s hs).continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    intro s _
    simp only [mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hcbf (x s)])
  have hw := hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  have hwt : 0 ≤ Real.exp (γ * t) * h (x t) :=
    (show 0 ≤ w 0 by simpa [w, hx.1] using ha).trans hw
  exact nonneg_of_mul_nonneg_right hwt (Real.exp_pos _)

alias superlevel_isForwardInvariant_of_linear_cbf :=
  superlevel_isForwardInvariant_of_global_linear_cbf

theorem sublevel_isForwardInvariant_of_nonincreasing_lyapunov {vf : E → E} {V : E → ℝ}
    {DV : E → E →L[ℝ] ℝ} (hV : ∀ z, HasFDerivAt V (DV z) z)
    (hdec : ∀ z, DV z (vf z) ≤ 0) (c : ℝ) : IsForwardInvariant vf {z | V z ≤ c} := by
  intro a ha x hx t ht
  have hd (s : ℝ) (hs : s ∈ Ici 0) := (hV (x s)).comp_hasDerivWithinAt s (hx.2 s hs)
  have hm : AntitoneOn (V ∘ x) (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun s hs => (hd s hs).continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s _ => hdec (x s))
  exact (hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht).trans (show V (x 0) ≤ c by rwa [hx.1])

end ControlPaperLib.Foundations
