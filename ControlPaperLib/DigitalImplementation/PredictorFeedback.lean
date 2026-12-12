import ControlPaperLib.DigitalImplementation.ExactZOHDiscretization
import ControlPaperLib.Foundations.RouthHurwitz

/-! # Artstein reduction and prediction for a constant input delay

For continuous input including its history, transport the shifted plant state
`x (s + h)` back to time `t` and integrate over the input window `[t-h, t]`.
This gives the reduction and the exact predictor from the same identity.
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation

open ControlPaperLib.Foundations Matrix Set
open scoped Matrix.Norms.Operator

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

private theorem transition_mul (a b : ℝ) :
    zohMatrixA A a * zohMatrixA A b = zohMatrixA A (a + b) := by
  unfold zohMatrixA
  rw [add_smul]
  exact (NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left a).smul_right b)).symm

private theorem transition_commute (a : ℝ) : Commute (zohMatrixA A a) A :=
  ((Commute.refl A).smul_left a).exp_left

/-- Multiplying the input matrix by the reverse transition preserves the
surjectivity of the Kalman matrix at every finite horizon. -/
theorem artstein_controllable_iff (h : ℝ) (N : ℕ) :
    Function.Surjective (controllabilityMatrix A (zohMatrixA A (-h) * B) N).mulVec ↔
      Function.Surjective (controllabilityMatrix A B N).mulVec := by
  have he : controllabilityMatrix A (zohMatrixA A (-h) * B) N =
      zohMatrixA A (-h) * controllabilityMatrix A B N := by
    ext i j
    change (A ^ (j.1 : ℕ) * (zohMatrixA A (-h) * B)) i j.2 = _
    rw [← Matrix.mul_assoc, ← ((transition_commute A (-h)).pow_right (j.1 : ℕ)).eq,
      Matrix.mul_assoc]
    rfl
  rw [he]
  constructor
  · intro hs v
    obtain ⟨w, hw⟩ := hs (zohMatrixA A (-h) *ᵥ v)
    refine ⟨w, ?_⟩
    rw [← mulVec_mulVec] at hw
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, transition_mul, add_neg_cancel,
      zohMatrixA_zero, Matrix.one_mul, one_mulVec] using
        congrArg (fun y => zohMatrixA A h *ᵥ y) hw
  · intro hs v
    obtain ⟨w, hw⟩ := hs (zohMatrixA A h *ᵥ v)
    exact ⟨w, by rw [← mulVec_mulVec, hw, mulVec_mulVec, transition_mul, neg_add_cancel,
      zohMatrixA_zero, one_mulVec]⟩

/-- The gain change between predictor and Artstein coordinates preserves all poles. -/
theorem artstein_feedback_charpoly (h : ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    (A + zohMatrixA A (-h) * B * K).charpoly = (A + B * (K * zohMatrixA A (-h))).charpoly := by
  let D := zohMatrixA A h * A + B * K
  have hl : zohMatrixA A (-h) * D = A + zohMatrixA A (-h) * B * K := by
    dsimp only [D]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, transition_mul, neg_add_cancel, zohMatrixA_zero,
      Matrix.one_mul, Matrix.mul_assoc (zohMatrixA A (-h)) B]
  have hr : D * zohMatrixA A (-h) = A + B * (K * zohMatrixA A (-h)) := by
    dsimp only [D]
    rw [Matrix.add_mul, (transition_commute A h).eq, Matrix.mul_assoc, transition_mul,
      add_neg_cancel, zohMatrixA_zero, Matrix.mul_one, Matrix.mul_assoc]
  rw [← hl, ← hr, Matrix.charpoly_mul_comm]

/-- Existence of a Hurwitz feedback gain is invariant under Artstein reduction. -/
theorem artstein_stabilizable_iff (h : ℝ) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitzPoly (A + zohMatrixA A (-h) * B * K).charpoly) ↔
      ∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitzPoly (A + B * K).charpoly := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K * zohMatrixA A (-h), by rwa [← artstein_feedback_charpoly]⟩
  · rintro ⟨K, hK⟩
    refine ⟨K * zohMatrixA A h, ?_⟩
    rwa [artstein_feedback_charpoly, Matrix.mul_assoc K, transition_mul, add_neg_cancel,
      zohMatrixA_zero, Matrix.mul_one]

/-- Artstein's variable, with the input history included in the moving window. -/
def artsteinState (h : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  x t + ∫ s in (t - h)..t, zohMatrixA A (t - h - s) *ᵥ (B *ᵥ u s)

/-- The predictor uses the measured state and inputs up to the present time. -/
def predictorState (h : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  zohMatrixA A h *ᵥ artsteinState A B h x u t

variable {h : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}

private theorem continuous_kernel (hu : Continuous u) (a : ℝ) :
    Continuous (fun s => zohMatrixA A (a - s) *ᵥ (B *ᵥ u s)) := by
  have he : Continuous (zohMatrixA A) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_zohMatrixA_left A t).continuousAt
  exact (he.comp (continuous_const.sub continuous_id)).matrix_mulVec
    (continuous_const.matrix_mulVec hu)

/-- Explicit prediction formula with the forward transition in the integral. -/
theorem predictorState_eq_integral (hu : Continuous u) (h : ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) :
    predictorState A B h x u t = zohMatrixA A h *ᵥ x t +
      ∫ s in (t - h)..t, zohMatrixA A (t - s) *ᵥ (B *ᵥ u s) := by
  let L := (zohMatrixA A h).mulVecLin.toContinuousLinearMap
  rw [predictorState, artsteinState, mulVec_add]
  congr 1
  refine (L.intervalIntegral_comp_comm
    ((continuous_kernel A B hu (t - h)).intervalIntegrable (t - h) t)).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  change zohMatrixA A h *ᵥ (zohMatrixA A (t - h - s) *ᵥ (B *ᵥ u s)) = _
  rw [mulVec_mulVec, transition_mul, show h + (t - h - s) = t - s by ring]

variable (hx : ∀ r ∈ Ici (0 : ℝ),
  HasDerivWithinAt x (A *ᵥ x r + B *ᵥ u (r - h)) (Ici 0) r)

include hx

private theorem shifted_deriv {S : Set ℝ} (hS : ∀ s ∈ S, 0 ≤ s + h) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun r => x (r + h)) (A *ᵥ x (s + h) + B *ᵥ u s) S s := by
  simpa only [Function.comp_def, id_eq, one_smul, add_sub_cancel_right] using!
    (hx (s + h) (hS s hs)).scomp s ((hasDerivAt_id s).add_const h).hasDerivWithinAt
      (show MapsTo (fun r => r + h) S (Ici 0) from hS)

private theorem artstein_eq_transport (hh : 0 ≤ h) (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    artsteinState A B h x u t = zohMatrixA A (-h) *ᵥ x (t + h) := by
  let a := t - h
  let F (s : ℝ) := zohMatrixA A (a - s) *ᵥ x (s + h)
  let G (s : ℝ) := zohMatrixA A (a - s) *ᵥ (B *ᵥ u s)
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))
  have hS (s : ℝ) (hs : s ∈ Icc a t) : 0 ≤ s + h :=
    ht.trans (sub_le_iff_le_add.mp hs.1)
  have hd (s : ℝ) (hs : s ∈ Icc a t) : HasDerivWithinAt F (G s) (Icc a t) s := by
    have he : HasDerivAt (fun r => zohMatrixA A (a - r)) (-(zohMatrixA A (a - s) * A)) s := by
      simpa only [Function.comp_def, id_eq, neg_one_smul] using!
        (hasDerivAt_zohMatrixA_right A (a - s)).scomp s ((hasDerivAt_id s).const_sub a)
    have d := ((L.hasFDerivAt.comp_hasDerivAt s he).hasDerivWithinAt).clm_apply
      (shifted_deriv A B hx hS hs)
    change HasDerivWithinAt F ((-(zohMatrixA A (a - s) * A)) *ᵥ x (s + h) +
      zohMatrixA A (a - s) *ᵥ (A *ᵥ x (s + h) + B *ᵥ u s)) (Icc a t) s at d
    simpa only [G, neg_mulVec, mulVec_add, mulVec_mulVec, neg_add_cancel_left] using d
  have hi : (∫ s in a..t, G s) = F t - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_le_self t hh)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((continuous_kernel A B hu a).intervalIntegrable a t)
  change x t + (∫ s in a..t, G s) = _
  rw [hi]
  simp only [F, sub_self, zohMatrixA_zero, one_mulVec, show a + h = t by exact sub_add_cancel t h,
    show a - t = -h by dsimp [a]; ring, add_sub_cancel]

/-- The predictor exactly matches the plant one delay into the future. -/
theorem predictor_eq_future_state (hh : 0 ≤ h) (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    predictorState A B h x u t = x (t + h) := by
  rw [predictorState, artstein_eq_transport A B hx hh hu ht, mulVec_mulVec,
    transition_mul, add_neg_cancel, zohMatrixA_zero, one_mulVec]

/-- Equality of the predictor and the time-shifted trajectory on the forward half-line. -/
theorem predictorState_eq_future (hh : 0 ≤ h) (hu : Continuous u) :
    EqOn (predictorState A B h x u) (fun s => x (s + h)) (Ici 0) :=
  fun _ ht => predictor_eq_future_state A B hx hh hu ht

/-- The delayed input disappears in Artstein coordinates, including at time zero. -/
theorem artstein_delay_free_dynamics (hh : 0 ≤ h) (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (artsteinState A B h x u)
      (A *ᵥ artsteinState A B h x u t + (zohMatrixA A (-h) * B) *ᵥ u t) (Ici 0) t := by
  have he {r : ℝ} (hr : 0 ≤ r) := artstein_eq_transport A B hx hh hu hr
  have hd := shifted_deriv A B hx (S := Ici 0) (fun _ hs => add_nonneg hs hh) ht
  let L := (zohMatrixA A (-h)).mulVecLin.toContinuousLinearMap
  rw [he ht, mulVec_mulVec, ← (transition_commute A (-h)).eq,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t hd).congr (fun _ hs => he hs) (he ht)

variable (K : Matrix (Fin m) (Fin n) ℝ)
  (hfeedback : ∀ t ∈ Ici (0 : ℝ), u t = K *ᵥ predictorState A B h x u t)

include hfeedback

/-- Predictor feedback realizes the undelayed closed-loop generator. -/
theorem predictor_feedback_dynamics (hh : 0 ≤ h) (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (predictorState A B h x u)
      ((A + B * K) *ᵥ predictorState A B h x u t) (Ici 0) t := by
  have he := predictorState_eq_future A B hx hh hu
  have hd := shifted_deriv A B hx (S := Ici 0) (fun _ hs => add_nonneg hs hh) ht
  rw [add_mulVec, ← mulVec_mulVec, ← hfeedback t ht, he ht]
  exact hd.congr (fun _ hs => he hs) (he ht)

/-- Quadratic decay of the predictor from time zero and of the plant after one delay. -/
theorem predictor_feedback_exponential_stability (hh : 0 ≤ h) (hu : Continuous u)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hL : SatisfiesContinuousLyapunov (A + B * K) P Q)
    {c₁ c₂ q₀ : ℝ} (hc₁ : 0 < c₁) (hq : 0 < q₀)
    (hP : ∀ v : Fin n → ℝ, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
      v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v : Fin n → ℝ, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v)) :
    let p := predictorState A B h x u
    (∀ t ≥ 0, ∑ i, (p t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (p 0 i)^2) ∧
    (∀ t ≥ h, ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * (t - h)) *
      ∑ i, (p 0 i)^2) := by
  intro p
  have hp : IsForwardSolutionIci (fun v => (A + B * K) *ᵥ v) (p 0) p :=
    ⟨rfl, fun _ ht => predictor_feedback_dynamics A B hx K hfeedback hh hu ht⟩
  have bound := fun (t : ℝ) (ht : 0 ≤ t) => continuous_lyapunov_exp_decay hL hc₁ hq hP hQ hp ht
  refine ⟨bound, fun t ht => ?_⟩
  have he : p (t - h) = x t := by
    rw [show p = predictorState A B h x u from rfl,
      predictor_eq_future_state A B hx hh hu (sub_nonneg.mpr ht), sub_add_cancel]
  rw [← he]
  exact bound _ (sub_nonneg.mpr ht)

/-- The control has the same exponential rate, with the squared Frobenius
norm of the gain as an additional factor. -/
theorem predictor_feedback_input_decay (hh : 0 ≤ h) (hu : Continuous u)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hL : SatisfiesContinuousLyapunov (A + B * K) P Q)
    {c₁ c₂ q₀ : ℝ} (hc₁ : 0 < c₁) (hq : 0 < q₀)
    (hP : ∀ v : Fin n → ℝ, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧
      v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v : Fin n → ℝ, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (u t i)^2 ≤ (∑ i, ∑ j, (K i j)^2) *
      ((c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (predictorState A B h x u 0 i)^2) := by
  have hb := (predictor_feedback_exponential_stability A B hx K hfeedback hh hu
    hL hc₁ hq hP hQ).1 t ht
  rw [hfeedback t ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (K i) (predictorState A B h x u t)

end

end ControlPaperLib.DigitalImplementation
