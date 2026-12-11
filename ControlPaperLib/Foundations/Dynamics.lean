import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Forward solutions, comparison functions, and reaction kinetics -/

namespace ControlPaperLib.Foundations

open Set Filter
open scoped Topology

section ForwardSolutions

/-- An autonomous trajectory with prescribed value at zero and dynamics on `S`. -/
def IsForwardSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vf : E → E) (x₀ : E) (S : Set ℝ) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ S, HasDerivWithinAt x (vf (x t)) S t

/-- A controlled trajectory driven by the time-dependent input `u`. -/
def IsControlledSolutionIci {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (u : ℝ → U) (x₀ : E) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t) (u t)) (Ici 0) t

variable {ι : Type*}

def IsForwardSolutionIci (vf : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (x : ℝ → ι → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (vf (x t)) (Ici 0) t

def IsGlobalForwardSolution (vf : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (x : ℝ → ι → ℝ) : Prop :=
  IsForwardSolutionIci vf x₀ x ∧ ∀ t > 0, HasDerivAt x (vf (x t)) t

def IsForwardSolutionSegment (vf : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ)
    (x : ℝ → ι → ℝ) (T : ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (vf (x t)) (Icc 0 T) t

variable {vf : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {x : ℝ → ι → ℝ}

theorem isGlobalForwardSolution_iff_ici :
    IsGlobalForwardSolution vf x₀ x ↔ IsForwardSolutionIci vf x₀ x :=
  ⟨And.left, fun h => ⟨h, fun t ht =>
    HasFDerivWithinAt.hasFDerivAt (h.2 t ht.le) (Ici_mem_nhds ht)⟩⟩

theorem IsForwardSolutionIci.continuousOn (h : IsForwardSolutionIci vf x₀ x) :
    ContinuousOn x (Ici 0) :=
  fun t ht => HasFDerivWithinAt.continuousWithinAt (h.2 t ht)

theorem isGlobalForwardSolution_const (heq : vf x₀ = 0) :
    IsGlobalForwardSolution vf x₀ (fun _ => x₀) := by
  apply isGlobalForwardSolution_iff_ici.mpr
  refine ⟨rfl, fun t _ => ?_⟩
  rw [heq]
  exact (hasFDerivWithinAt_const x₀ t (Ici 0)).hasDerivWithinAt

end ForwardSolutions

structure IsClassK (α : ℝ → ℝ) : Prop where
  zero_eq : α 0 = 0
  continuousOn : ContinuousOn α (Ici 0)
  strictMonoOn : StrictMonoOn α (Ici 0)

structure IsClassKInf (α : ℝ → ℝ) : Prop extends IsClassK α where
  tendsto_atTop : Tendsto α atTop atTop

structure IsClassKL (β : ℝ → ℝ → ℝ) : Prop where
  classK : ∀ t ≥ 0, IsClassK (fun r => β r t)
  antitoneOn : ∀ r > 0, AntitoneOn (β r) (Ici 0)
  tendsto_zero : ∀ r > 0, Tendsto (β r) atTop (𝓝 0)
  zero_eq : ∀ t ≥ 0, β 0 t = 0

variable {α γ : ℝ → ℝ}

theorem IsClassK.nonneg (h : IsClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := by
  simpa only [h.zero_eq] using h.strictMonoOn.monotoneOn (le_refl (0 : ℝ)) hr hr

theorem IsClassK.pos (h : IsClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r := by
  simpa only [h.zero_eq] using h.strictMonoOn (le_refl (0 : ℝ)) hr.le hr

theorem IsClassK.comp (hα : IsClassK α) (hγ : IsClassK γ) : IsClassK (α ∘ γ) := by
  have hmap : MapsTo γ (Ici 0) (Ici 0) := fun _ hr => hγ.nonneg hr
  exact ⟨by simp [Function.comp, hγ.zero_eq, hα.zero_eq],
    hα.continuousOn.comp hγ.continuousOn hmap, hα.strictMonoOn.comp hγ.strictMonoOn hmap⟩

theorem IsClassKInf.comp (hα : IsClassKInf α) (hγ : IsClassKInf γ) : IsClassKInf (α ∘ γ) :=
  ⟨hα.toIsClassK.comp hγ.toIsClassK, hα.tendsto_atTop.comp hγ.tendsto_atTop⟩

theorem isClassKInf_linear {c : ℝ} (hc : 0 < c) : IsClassKInf (fun r => c * r) :=
  ⟨⟨mul_zero c, (continuous_const.mul continuous_id).continuousOn,
      fun _ _ _ _ hrs => mul_lt_mul_of_pos_left hrs hc⟩, tendsto_id.const_mul_atTop hc⟩

theorem isClassKL_exp {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    IsClassKL (fun r t => c * r * Real.exp (-lam * t)) := by
  constructor
  · intro t _
    refine ⟨by simp, ((continuous_const.mul continuous_id).mul continuous_const).continuousOn, ?_⟩
    intro r _ s _ hrs
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrs hc) (Real.exp_pos _)
  · intro r hr t _ s _ hts
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hts (neg_nonpos.mpr hlam.le)))
      (mul_pos hc hr).le
  · intro r _
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    simpa [Function.comp_def] using h.const_mul (c * r)
  · simp

noncomputable def arrhenius (A Ea R T : ℝ) : ℝ := A * Real.exp (-(Ea / (R * T)))

noncomputable def semenovCrit : ℝ := (Real.exp 1)⁻¹

noncomputable def semenovResidual (ψ θ : ℝ) : ℝ := ψ * Real.exp θ - θ

theorem arrhenius_pos {A Ea R T : ℝ} (hA : 0 < A) : 0 < arrhenius A Ea R T :=
  mul_pos hA (Real.exp_pos _)

theorem arrhenius_lt_preExp {A Ea R T : ℝ} (hA : 0 < A) (hEa : 0 < Ea)
    (hR : 0 < R) (hT : 0 < T) : arrhenius A Ea R T < A :=
  mul_lt_of_lt_one_right hA (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hEa (mul_pos hR hT))))

theorem arrhenius_monoOn_T {A Ea R : ℝ} (hA : 0 < A) (hEa : 0 < Ea) (hR : 0 < R) :
    StrictMonoOn (arrhenius A Ea R) (Ioi 0) := by
  intro T hT S _ hTS
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg
    (div_lt_div_of_pos_left hEa (mul_pos hR hT) (mul_lt_mul_of_pos_left hTS hR)))) hA

theorem semenovCrit_pos : 0 < semenovCrit := inv_pos.mpr (Real.exp_pos 1)

end ControlPaperLib.Foundations
