import ControlPaperLib.Foundations.Dynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-! # Dissipativity, port-Hamiltonian interconnections, and nonlinear small gain -/

set_option autoImplicit false

namespace ControlPaperLib.Composition

open ControlPaperLib.Foundations Matrix Set
open scoped Matrix

noncomputable section

/-- Differential storage inequality on forward time, including the right derivative at zero. -/
def SatisfiesDissipation (V s : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∃ d : ℝ, HasDerivWithinAt V d (Ici 0) t ∧ d ≤ s t

def IsPassiveTrajectory {m : ℕ} (V : ℝ → ℝ) (u y : ℝ → Fin m → ℝ) : Prop :=
  SatisfiesDissipation V (fun t => y t ⬝ᵥ u t)

def IsOutputStrictlyPassive {m : ℕ} (V : ℝ → ℝ) (u y : ℝ → Fin m → ℝ) (δ : ℝ) : Prop :=
  SatisfiesDissipation V (fun t => y t ⬝ᵥ u t - δ * (y t ⬝ᵥ y t))

theorem SatisfiesDissipation.mono {V s r : ℝ → ℝ} (h : SatisfiesDissipation V s)
    (hs : ∀ t ≥ 0, s t ≤ r t) : SatisfiesDissipation V r := by
  intro t ht
  obtain ⟨d, hd, hle⟩ := h t ht
  exact ⟨d, hd, hle.trans (hs t ht)⟩

theorem SatisfiesDissipation.add {V₁ V₂ s₁ s₂ : ℝ → ℝ} (h₁ : SatisfiesDissipation V₁ s₁)
    (h₂ : SatisfiesDissipation V₂ s₂) : SatisfiesDissipation (V₁ + V₂) (s₁ + s₂) := by
  intro t ht
  obtain ⟨d₁, hd₁, hle₁⟩ := h₁ t ht
  obtain ⟨d₂, hd₂, hle₂⟩ := h₂ t ht
  exact ⟨d₁ + d₂, hd₁.add hd₂, add_le_add hle₁ hle₂⟩

section Interconnection

variable {m : ℕ} {V V₁ V₂ : ℝ → ℝ} {u y u₁ u₂ y₁ y₂ r₁ r₂ : ℝ → Fin m → ℝ}

theorem storage_antitone_of_zero_input (h : IsPassiveTrajectory V u y)
    (hu : ∀ t ≥ 0, u t = 0) : AntitoneOn V (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := derivWithin V (Ici 0))
  · intro t ht
    obtain ⟨_, hd, _⟩ := h t ht
    exact hd.continuousWithinAt
  · intro t ht
    obtain ⟨_, hd, _⟩ := h t (interior_subset ht)
    exact hd.differentiableWithinAt.hasDerivWithinAt.mono interior_subset
  · intro t ht
    have ht₀ := interior_subset ht
    obtain ⟨d, hd, hle⟩ := h t ht₀
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht₀)]
    simpa [hu t ht₀] using hle

theorem parallel_composition_passive (h₁ : IsPassiveTrajectory V₁ u y₁)
    (h₂ : IsPassiveTrajectory V₂ u y₂) : IsPassiveTrajectory (V₁ + V₂) u (y₁ + y₂) := by
  apply (SatisfiesDissipation.add h₁ h₂).mono
  intro t _
  simp only [Pi.add_apply, add_dotProduct, le_refl]

private theorem feedback_power (a b p q : Fin m → ℝ) :
    a ⬝ᵥ (p - b) + b ⬝ᵥ (q + a) = a ⬝ᵥ p + b ⬝ᵥ q := by
  rw [dotProduct_sub, dotProduct_add, dotProduct_comm b a]
  abel

theorem negative_feedback_composition_passive (h₁ : IsPassiveTrajectory V₁ u₁ y₁)
    (h₂ : IsPassiveTrajectory V₂ u₂ y₂)
    (hu₁ : ∀ t ≥ 0, u₁ t = r₁ t - y₂ t) (hu₂ : ∀ t ≥ 0, u₂ t = r₂ t + y₁ t) :
    SatisfiesDissipation (V₁ + V₂) (fun t => y₁ t ⬝ᵥ r₁ t + y₂ t ⬝ᵥ r₂ t) := by
  apply (SatisfiesDissipation.add h₁ h₂).mono
  intro t ht
  simp only [Pi.add_apply, hu₁ t ht, hu₂ t ht, feedback_power, le_refl]

theorem negative_feedback_composition_outputStrictlyPassive {δ₁ δ₂ : ℝ}
    (h₁ : IsOutputStrictlyPassive V₁ u₁ y₁ δ₁) (h₂ : IsOutputStrictlyPassive V₂ u₂ y₂ δ₂)
    (hu₁ : ∀ t ≥ 0, u₁ t = r₁ t - y₂ t) (hu₂ : ∀ t ≥ 0, u₂ t = r₂ t + y₁ t) :
    SatisfiesDissipation (V₁ + V₂) (fun t => y₁ t ⬝ᵥ r₁ t + y₂ t ⬝ᵥ r₂ t -
      min δ₁ δ₂ * (y₁ t ⬝ᵥ y₁ t + y₂ t ⬝ᵥ y₂ t)) := by
  apply (SatisfiesDissipation.add h₁ h₂).mono
  intro t ht
  have sq (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  simp only [Pi.add_apply, hu₁ t ht, hu₂ t ht, mul_add]
  linarith only [feedback_power (y₁ t) (y₂ t) (r₁ t) (r₂ t),
    mul_le_mul_of_nonneg_right (min_le_left δ₁ δ₂) (sq (y₁ t)),
    mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) (sq (y₂ t))]

/-- A real skew-symmetric interconnection contributes zero instantaneous power. -/
theorem skew_power {ι : Type*} [Fintype ι] {F : Matrix ι ι ℝ} (hF : Fᵀ = -F)
    (y : ι → ℝ) : y ⬝ᵥ (F *ᵥ y) = 0 := by
  have h := dotProduct_transpose_mulVec F y y
  rw [hF, neg_mulVec, dotProduct_neg] at h
  linarith only [h]

theorem skew_interconnection_passive {F : Matrix (Fin m) (Fin m) ℝ} {r : ℝ → Fin m → ℝ}
    (hF : Fᵀ = -F) (h : IsPassiveTrajectory V u y)
    (hu : ∀ t ≥ 0, u t = F *ᵥ y t + r t) : IsPassiveTrajectory V r y := by
  apply SatisfiesDissipation.mono h
  intro t ht
  simp only [hu t ht, dotProduct_add, skew_power hF, zero_add, le_refl]

end Interconnection

structure PortHamiltonian (n m : ℕ) where
  J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  H : (Fin n → ℝ) → ℝ
  gradH : (Fin n → ℝ) → Fin n → ℝ
  skew_J : ∀ x, (J x)ᵀ = -(J x)
  psd_R : ∀ x v, 0 ≤ v ⬝ᵥ (R x *ᵥ v)
  hasFDeriv_H : ∀ x, ∃ L : (Fin n → ℝ) →L[ℝ] ℝ,
    HasFDerivAt H L x ∧ ∀ v, L v = gradH x ⬝ᵥ v

namespace PortHamiltonian

variable {n m : ℕ} (sys : PortHamiltonian n m)

def output (x : Fin n → ℝ) : Fin m → ℝ := (sys.G x)ᵀ *ᵥ sys.gradH x

def vectorField (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  (sys.J x - sys.R x) *ᵥ sys.gradH x + sys.G x *ᵥ u

variable {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}

/-- Exact energy derivative along a controlled trajectory, including at time zero. -/
theorem energy_balance (hx : IsControlledSolutionIci sys.vectorField u x₀ x) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (sys.H ∘ x) (sys.output (x t) ⬝ᵥ u t -
      sys.gradH (x t) ⬝ᵥ (sys.R (x t) *ᵥ sys.gradH (x t))) (Ici 0) t := by
  obtain ⟨L, hL, hgrad⟩ := sys.hasFDeriv_H (x t)
  have hd := hL.comp_hasDerivWithinAt t (hx.2 t ht)
  rw [hgrad, vectorField, dotProduct_add, sub_mulVec, dotProduct_sub, skew_power (sys.skew_J _),
    ← dotProduct_transpose_mulVec (sys.G (x t)), dotProduct_comm (u t)] at hd
  simpa only [zero_sub, neg_add_eq_sub, output] using hd

theorem isPassive (hx : IsControlledSolutionIci sys.vectorField u x₀ x) :
    IsPassiveTrajectory (sys.H ∘ x) u (sys.output ∘ x) := fun t ht =>
  ⟨_, sys.energy_balance hx t ht, sub_le_self _ (sys.psd_R _ _)⟩

section Coupled

variable {n₁ n₂ m₁ m₂ : ℕ} (sys₁ : PortHamiltonian n₁ m₁) (sys₂ : PortHamiltonian n₂ m₂)

/-- Stack the ports of the two subsystems in their original order. -/
def stackedOutput (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : Fin (m₁ + m₂) → ℝ :=
  Fin.append (sys₁.output x.1) (sys₂.output x.2)

/-- Coupled vector field with internal input equal to skew feedback plus external forcing. -/
def skewInterconnection (F : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) (r : Fin (m₁ + m₂) → ℝ) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
  let u := F *ᵥ sys₁.stackedOutput sys₂ x + r
  (sys₁.vectorField x.1 (u ∘ Fin.castAdd m₂), sys₂.vectorField x.2 (u ∘ Fin.natAdd m₁))

theorem skewInterconnection_isPassive {F : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ}
    (hF : Fᵀ = -F) {x₀ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} {x : ℝ → (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    {r : ℝ → Fin (m₁ + m₂) → ℝ} (hx : IsControlledSolutionIci (sys₁.skewInterconnection sys₂ F) r x₀ x) :
    IsPassiveTrajectory (fun t => sys₁.H (x t).1 + sys₂.H (x t).2) r (sys₁.stackedOutput sys₂ ∘ x) := by
  let u (t : ℝ) := F *ᵥ sys₁.stackedOutput sys₂ (x t) + r t
  have hx₁ : IsControlledSolutionIci sys₁.vectorField (fun t => u t ∘ Fin.castAdd m₂) x₀.1
      (Prod.fst ∘ x) := ⟨congrArg Prod.fst hx.1, fun t ht =>
        hasFDerivAt_fst.comp_hasDerivWithinAt t (hx.2 t ht)⟩
  have hx₂ : IsControlledSolutionIci sys₂.vectorField (fun t => u t ∘ Fin.natAdd m₁) x₀.2
      (Prod.snd ∘ x) := ⟨congrArg Prod.snd hx.1, fun t ht =>
        hasFDerivAt_snd.comp_hasDerivWithinAt t (hx.2 t ht)⟩
  apply skew_interconnection_passive (u := u) hF _ (fun _ _ => rfl)
  apply (SatisfiesDissipation.add (sys₁.isPassive hx₁) (sys₂.isPassive hx₂)).mono
  intro t _
  dsimp only [Pi.add_apply, Function.comp_apply, stackedOutput, dotProduct]
  rw [Fin.sum_univ_add (fun i => Fin.append _ _ i * u t i)]
  simp only [Fin.append_left, Fin.append_right, le_refl]

end Coupled
end PortHamiltonian

theorem small_gain_nonpos_of_le_comp {γ₁ γ₂ : ℝ → ℝ} (hgain : ∀ r > 0, γ₁ (γ₂ r) < r)
    {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ γ₁ (γ₂ a)) : a = 0 :=
  le_antisymm (le_of_not_gt fun hp => (hgain a hp).not_ge hle) ha

/-- Eliminate the internal gains from two coupled max inequalities on the nonnegative ray. -/
theorem small_gain_le_of_max_comp {γ₁ γ₂ : ℝ → ℝ} (h₁ : MonotoneOn γ₁ (Ici 0))
    (h₂ : MonotoneOn γ₂ (Ici 0)) (hgain : ∀ r > 0, γ₁ (γ₂ r) < r) {a b c₁ c₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : a ≤ max (γ₁ b) c₁) (hB : b ≤ max (γ₂ a) c₂) :
    a ≤ max c₁ (γ₁ c₂) ∧ b ≤ max c₂ (γ₂ c₁) := by
  rcases le_max_iff.mp hA with h | h
  · rcases le_max_iff.mp hB with k | k
    · have hzero := small_gain_nonpos_of_le_comp hgain ha (h.trans (h₁ hb (hb.trans k) k))
      have hac := hzero.le.trans hc₁
      exact ⟨le_max_of_le_left hac, le_max_of_le_right (k.trans (h₂ ha hc₁ hac))⟩
    · exact ⟨le_max_of_le_right (h.trans (h₁ hb hc₂ k)), le_max_of_le_left k⟩
  · refine ⟨le_max_of_le_left h, ?_⟩
    rw [max_comm] at hB
    exact hB.trans (max_le_max_left _ (h₂ ha hc₁ h))

end
end ControlPaperLib.Composition
