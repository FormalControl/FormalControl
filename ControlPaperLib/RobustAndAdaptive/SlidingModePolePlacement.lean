import ControlPaperLib.Foundations.WonhamMultiInput
import ControlPaperLib.RobustAndAdaptive.SlidingModeControl

/-! # Sliding-surface pole placement, persistent reaching and regular coordinates -/

set_option autoImplicit false

namespace ControlPaperLib.RobustAndAdaptive

open ControlPaperLib.Foundations Matrix Polynomial Set

variable {n m : ℕ}

/-- On the surface `z₂ = -K z₁`, `regularForm_sliding_dynamics` gives the reduced
matrix `A₁₁ - A₁₂ K`. Its characteristic polynomial can be assigned arbitrarily
among monic real polynomials of degree `n` exactly when the reduced pair is controllable. -/
theorem regularForm_sliding_pole_assignment_iff (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) :
    (∀ p : ℝ[X], p.Monic ∧ p.natDegree = n → ∃ K : Matrix (Fin m) (Fin n) ℝ,
      (A₁₁ - A₁₂ * K).charpoly = p) ↔
    Function.Surjective (controllabilityMatrix A₁₁ A₁₂ n).mulVec := by
  rw [wonham_pole_assignment_iff]
  constructor
  · intro h p hp
    obtain ⟨K, hK⟩ := h p hp
    exact ⟨-K, by rw [Matrix.mul_neg, ← sub_eq_add_neg, hK]⟩
  · intro h p hp
    obtain ⟨K, hK⟩ := h p hp
    exact ⟨-K, by rw [Matrix.mul_neg, sub_neg_eq_add, hK]⟩

/-- The reaching condition keeps the sliding variable at zero from the deadline
onward. No derivative is required at any contact with the surface. -/
theorem sliding_reaching_full_horizon {s ds : ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hc : ContinuousOn s (Ici 0))
    (hd : ∀ t ≥ 0, s t ≠ 0 → HasDerivWithinAt s (ds t) (Ici 0) t)
    (hr : ∀ t ≥ 0, s t ≠ 0 → s t * ds t ≤ -η * |s t|) :
    ∀ t ≥ |s 0| / η, s t = 0 := by
  obtain ⟨T, hT, hs⟩ := sliding_reaching_finite_time hη hc hd hr
  have hsub := Ici_subset_Ici.mpr hT.1
  intro t ht
  exact sliding_manifold_invariant hs (hc.mono hsub)
    (fun u hu h => (hd u (hT.1.trans hu) h).mono hsub)
    (fun u hu h => (hr u (hT.1.trans hu) h).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (abs_nonneg _)))
    t (hT.2.trans ht)

section RegularForm

variable (B : Matrix (Fin n) (Fin m) ℝ)

/-- Extend the isomorphism `B v ↦ J v` of input ranges to the whole state space. -/
private theorem input_range_change (J : Matrix (Fin n) (Fin m) ℝ)
    (hB : Function.Injective B.mulVecLin) (hJ : Function.Injective J.mulVecLin) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ T * B = J := by
  let b := LinearEquiv.ofInjective B.mulVecLin hB
  let j := LinearEquiv.ofInjective J.mulVecLin hJ
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (b.symm.trans j)
  refine ⟨LinearMap.toMatrix' g.toLinearMap, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v w h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact g.injective h
  · apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hg (b v)
    rw [LinearEquiv.trans_apply, b.symm_apply_apply] at h
    exact h.symm

/-- Split a row of the transformed drift into its two column blocks. -/
private theorem split_drift {k : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) {l : ℕ} (r : Fin l → Fin n) :
    (M *ᵥ z) ∘ r = M.submatrix r (e ∘ Sum.inl) *ᵥ (z ∘ (e ∘ Sum.inl)) +
      M.submatrix r (e ∘ Sum.inr) *ᵥ (z ∘ (e ∘ Sum.inr)) := by
  funext i
  change (∑ j, M (r i) j * z j) = _
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

/-- An injective input matrix admits regular coordinates `z = T x` with input
blocks zero and identity. The first `n - m` coordinates evolve independently of
the instantaneous input and matched disturbance; the last `m` receive `u + d`. -/
theorem exists_regularForm_of_injective (A : Matrix (Fin n) (Fin n) ℝ)
    (hmn : m ≤ n) (hB : Function.Injective B.mulVecLin) :
    let e := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hmn))
    let r₁ := e ∘ Sum.inl
    let r₂ := e ∘ Sum.inr
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧
      (T * B).submatrix r₁ id = 0 ∧ (T * B).submatrix r₂ id = 1 ∧
      ∀ (x : ℝ → Fin n → ℝ) (u d : Fin m → ℝ) (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt x (A *ᵥ x t + B *ᵥ (u + d)) s t →
        let M := T * A * T⁻¹
        let z₁ := fun τ => (T *ᵥ x τ) ∘ r₁
        let z₂ := fun τ => (T *ᵥ x τ) ∘ r₂
        HasDerivWithinAt z₁ (M.submatrix r₁ r₁ *ᵥ z₁ t + M.submatrix r₁ r₂ *ᵥ z₂ t) s t ∧
        HasDerivWithinAt z₂ (M.submatrix r₂ r₁ *ᵥ z₁ t + M.submatrix r₂ r₂ *ᵥ z₂ t + (u + d)) s t := by
  intro e r₁ r₂
  let J := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id r₂
  have hJ : Function.Injective J.mulVecLin := by
    apply Matrix.mulVec_injective_iff.mpr
    exact (Matrix.linearIndependent_cols_of_isUnit
      (isUnit_one : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ))).comp r₂
        (e.injective.comp Sum.inr_injective)
  obtain ⟨T, hT, hTB⟩ := input_range_change B J hB hJ
  have h₁ : (T * B).submatrix r₁ id = 0 := by
    ext i j
    simp [hTB, J, r₁, r₂]
  have h₂ : (T * B).submatrix r₂ id = 1 := by
    ext i j
    simp [hTB, J, r₂, Matrix.one_apply]
  refine ⟨T, hT, h₁, h₂, ?_⟩
  intro x u d s t hx M z₁ z₂
  have hz : HasDerivWithinAt (fun τ => T *ᵥ x τ)
      (T *ᵥ (A *ᵥ x t + B *ᵥ (u + d))) s t :=
    hasDerivWithinAt_pi.mpr fun i =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivWithinAt_pi.mp hx j).const_mul (T i j)
  have hM : T *ᵥ (A *ᵥ x t) = M *ᵥ (T *ᵥ x t) := by
    rw [mulVec_mulVec, mulVec_mulVec, show M = T * A * T⁻¹ from rfl,
      Matrix.mul_assoc, nonsing_inv_mul T hT, Matrix.mul_one]
  rw [mulVec_add, hM, mulVec_mulVec (u + d)] at hz
  have block {l : ℕ} (r : Fin l → Fin n) :
      HasDerivWithinAt (fun τ => (T *ᵥ x τ) ∘ r)
        (((M *ᵥ (T *ᵥ x t)) ∘ r) + (T * B).submatrix r id *ᵥ (u + d)) s t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mp hz (r i)
  constructor
  · have h := block r₁
    rw [split_drift e, h₁, zero_mulVec, add_zero] at h
    exact h
  · have h := block r₂
    rw [split_drift e, h₂, one_mulVec] at h
    exact h

end RegularForm

end ControlPaperLib.RobustAndAdaptive
