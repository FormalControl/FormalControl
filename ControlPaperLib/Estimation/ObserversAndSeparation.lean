import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Foundations.GronwallAndComparison
import ControlPaperLib.DigitalImplementation.EventAndQuantization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Luenberger observers and the linear separation principle -/

set_option autoImplicit false

namespace ControlPaperLib.Estimation

open Matrix Set ControlPaperLib.Foundations ControlPaperLib.DigitalImplementation
open scoped BigOperators

noncomputable section

variable {n m p : ℕ}

section Observers

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)

/-- Plant and observer driven by the same input and the measured output on forward time. -/
def IsContinuousLuenbergerObserver (x xhat : ℝ → Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (yMeas : ℝ → Fin p → ℝ) : Prop :=
  ∀ t ∈ Ici 0,
    HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Ici 0) t ∧
    HasDerivWithinAt xhat (A *ᵥ xhat t + B *ᵥ u t + L *ᵥ (yMeas t - C *ᵥ xhat t)) (Ici 0) t

/-- Plant process disturbance enters the discrete state update additively. -/
def IsDiscreteLuenbergerObserver (x xhat : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (yMeas : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) : Prop :=
  ∀ k, x (k+1) = A *ᵥ x k + B *ᵥ u k + w k ∧
    xhat (k+1) = A *ᵥ xhat k + B *ᵥ u k + L *ᵥ (yMeas k - C *ᵥ xhat k)

variable {A B C L}

theorem continuous_luenberger_error_dynamics {x xhat : ℝ → Fin n → ℝ}
    {u : ℝ → Fin m → ℝ} {yMeas : ℝ → Fin p → ℝ}
    (h : IsContinuousLuenbergerObserver A B C L x xhat u yMeas) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s - xhat s)
      ((A - L * C) *ᵥ (x t - xhat t) - L *ᵥ (yMeas t - C *ᵥ x t)) (Ici 0) t := by
  convert ((h t ht).1.sub (h t ht).2) using 1
  simp only [sub_mulVec, mulVec_sub, ← mulVec_mulVec]
  abel

theorem discrete_luenberger_error_dynamics {x xhat : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {yMeas : ℕ → Fin p → ℝ} {w : ℕ → Fin n → ℝ}
    (h : IsDiscreteLuenbergerObserver A B C L x xhat u yMeas w) (k : ℕ) :
    x (k+1) - xhat (k+1) =
      (A - L * C) *ᵥ (x k - xhat k) + w k - L *ᵥ (yMeas k - C *ᵥ x k) := by
  rw [(h k).1, (h k).2]
  simp only [sub_mulVec, mulVec_sub, ← mulVec_mulVec]
  abel

/-- Componentwise rounding and pre-quantization noise in the sup norm. -/
theorem quantized_noisy_measurement_error_le {T : Type*} {x : T → Fin n → ℝ}
    {v yMeas : T → Fin p → ℝ} (q : UniformQuantizerSpec) {t : T} {vBar : ℝ}
    (hy : yMeas t = quantizeVec q (C *ᵥ x t + v t)) (hv : ‖v t‖ ≤ vBar) :
    ‖yMeas t - C *ᵥ x t‖ ≤ q.step / 2 + vBar := by
  have he : yMeas t - C *ᵥ x t = (yMeas t - (C *ᵥ x t + v t)) + v t := by abel
  rw [he, hy]
  exact (norm_add_le _ _).trans (add_le_add (norm_quantizeVec_sub_le q _) hv)

end Observers

def squaredEuclideanNorm (z : Fin n → ℝ) : ℝ := ∑ i, (z i)^2

def squaredFrobeniusNorm (M : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i, squaredEuclideanNorm (M i)

def quadraticEnergy (P : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  z ⬝ᵥ (P *ᵥ z)

/-- Uniform lower and upper bounds with respect to the squared Euclidean norm. -/
def QuadraticEnergyBounds (P : Matrix (Fin n) (Fin n) ℝ) (lo hi : ℝ) : Prop :=
  ∀ z, lo * squaredEuclideanNorm z ≤ quadraticEnergy P z ∧
    quadraticEnergy P z ≤ hi * squaredEuclideanNorm z

private theorem squared_nonneg (z : Fin n → ℝ) : 0 ≤ squaredEuclideanNorm z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobenius_nonneg (M : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ squaredFrobeniusNorm M :=
  Finset.sum_nonneg fun _ _ => squared_nonneg _

private theorem cross_term_le (M : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ)
    (y : Fin p → ℝ) {d : ℝ} (hd : 0 < d) :
    -2 * (z ⬝ᵥ (M *ᵥ y)) ≤ d * squaredEuclideanNorm z +
      (squaredFrobeniusNorm M / d) * squaredEuclideanNorm y := by
  have hrow (i : Fin n) : (M *ᵥ y) i ^ 2 ≤ squaredEuclideanNorm (M i) * squaredEuclideanNorm y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) y
  have hy (i : Fin n) : -2 * (z i * (M *ᵥ y) i) ≤
      d * (z i)^2 + squaredEuclideanNorm (M i) * squaredEuclideanNorm y / d := by
    apply (le_of_mul_le_mul_right _ hd)
    have hc := sq_nonneg (d * z i + (M *ᵥ y) i)
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith only [hc, hrow i]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hy i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul] at hs
  simpa only [dotProduct, squaredEuclideanNorm, squaredFrobeniusNorm, div_eq_mul_inv,
    mul_right_comm _ d⁻¹] using hs

private theorem forced_energy_deriv {F P Q : Matrix (Fin n) (Fin n) ℝ}
    (h : SatisfiesContinuousLyapunov F P Q) {x : ℝ → Fin n → ℝ} {g : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (F *ᵥ x t - g) (Ici 0) t) :
    HasDerivWithinAt (fun s => quadraticEnergy P (x s))
      (-quadraticEnergy Q (x t) - 2 * (x t ⬝ᵥ (P *ᵥ g))) (Ici 0) t := by
  let v := F *ᵥ x t - g
  have hi := hasDerivWithinAt_pi.mp hx
  have hp (i : Fin n) : HasDerivWithinAt (fun s => (P *ᵥ x s) i) ((P *ᵥ v) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  have hv : HasDerivWithinAt (fun s => quadraticEnergy P (x s))
      (v ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ v)) (Ici 0) t := by
    unfold quadraticEnergy dotProduct
    rw [← Finset.sum_add_distrib]
    exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hp i)
  have hsym : g ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ (P *ᵥ g) := by
    simpa only [h.1] using dotProduct_transpose_mulVec P g (x t)
  convert hv using 1
  simp only [quadraticEnergy, ← h.2, neg_mulVec, dotProduct_neg, neg_neg, add_mulVec,
    dotProduct_add, ← mulVec_mulVec, dotProduct_transpose_mulVec, v, sub_dotProduct,
    mulVec_sub, dotProduct_sub, hsym, dotProduct_comm (P *ᵥ x t) (F *ᵥ x t)]
  ring

private theorem energy_rate_le {P : Matrix (Fin n) (Fin n) ℝ} {hi d : ℝ}
    (hhi : 0 < hi) (hd : 0 ≤ d) (z : Fin n → ℝ)
    (hu : quadraticEnergy P z ≤ hi * squaredEuclideanNorm z) :
    (d / hi) * quadraticEnergy P z ≤ d * squaredEuclideanNorm z := by
  calc
    _ ≤ (d / hi) * (hi * squaredEuclideanNorm z) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

/-- Exponential decay of squared estimation error to a noise-dependent floor.
The output disturbance uses the sup norm, hence the factor equal to the output dimension. -/
theorem observer_iss_error_decay
    {A P Q : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin p) ℝ} {lo hi q ηBar : ℝ}
    (h : SatisfiesContinuousLyapunov (A - L * C) P Q) (hlo : 0 < lo) (hhi : 0 < hi)
    (hq : 0 < q) (hP : QuadraticEnergyBounds P lo hi)
    (hQ : ∀ z, q * squaredEuclideanNorm z ≤ quadraticEnergy Q z)
    {e : ℝ → Fin n → ℝ} {η : ℝ → Fin p → ℝ}
    (he : ∀ s ∈ Ici 0, HasDerivWithinAt e ((A - L * C) *ᵥ e s - L *ᵥ η s) (Ici 0) s)
    (hη : ∀ s ∈ Ici 0, ‖η s‖ ≤ ηBar) {t : ℝ} (ht : 0 ≤ t) :
    let d := q / 2
    let lam := d / hi
    let gain := squaredFrobeniusNorm (P * L) / d
    squaredEuclideanNorm (e t) ≤
      (hi / lo) * Real.exp (-lam * t) * squaredEuclideanNorm (e 0) +
        (gain * p / lam / lo) * ηBar^2 := by
  intro d lam gain
  have hd : 0 < d := half_pos hq
  have hlam : 0 < lam := div_pos hd hhi
  have hg : 0 ≤ gain := div_nonneg (frobenius_nonneg _) hd.le
  have bound (s : ℝ) (hs : s ∈ Ici 0) : squaredEuclideanNorm (η s) ≤ p * ηBar^2 := by
    have hc (i : Fin p) : (η s i)^2 ≤ ηBar^2 := by
      have hh := (norm_le_pi_norm (η s) i).trans (hη s hs)
      rw [Real.norm_eq_abs] at hh
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    simpa [squaredEuclideanNorm] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
  have hdiff (s : ℝ) (hs : s ∈ Ici 0) := forced_energy_deriv h (he s hs)
  have hb (s : ℝ) (hs : s ∈ Ici 0) :
      -quadraticEnergy Q (e s) - 2 * (e s ⬝ᵥ (P *ᵥ (L *ᵥ η s))) ≤
      -lam * quadraticEnergy P (e s) + gain * (p * ηBar^2) := by
    have hc := cross_term_le (P * L) (e s) (η s) hd
    rw [← mulVec_mulVec] at hc
    change -2 * _ ≤ d * _ + gain * _ at hc
    have hr := energy_rate_le hhi hd.le (e s) (hP _).2
    change lam * _ ≤ d * _ at hr
    have hq' : q = d + d := by dsimp [d]; ring
    rw [hq'] at hQ
    linarith only [hr, hc, hQ (e s), mul_le_mul_of_nonneg_left (bound s hs) hg]
  have hv := exp_decay_with_bias_le_on_Ici hlam
    (mul_nonneg hg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg ηBar))) hdiff hb t ht
  have hu := mul_le_mul_of_nonneg_left (hP (e 0)).2 (Real.exp_pos (-lam*t)).le
  calc
    _ ≤ (Real.exp (-lam*t) * (hi * squaredEuclideanNorm (e 0)) + gain * (p * ηBar^2) / lam) / lo :=
      (le_div_iff₀ hlo).mpr (by linarith only [(hP (e t)).1, hv, hu])
    _ = _ := by ring

/-- Composite quadratic energy of the plant state and the estimation error. -/
def compositeObserverEnergy (Pc Po : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (x e : Fin n → ℝ) : ℝ := quadraticEnergy Pc x + κ * quadraticEnergy Po e

/-- The decay estimate is global in the initial plant state and estimation error.
The explicit weight leaves one full unit of error dissipation after absorbing the coupling. -/
theorem observer_controller_separation_exponential_stability
    {A Pc Qc Po Qo : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
    {c₁ c₂ o₁ o₂ qc qo : ℝ}
    (hc : SatisfiesContinuousLyapunov (A + B * K) Pc Qc)
    (ho : SatisfiesContinuousLyapunov (A - L * C) Po Qo)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ho₁ : 0 < o₁)
    (hqc : 0 < qc) (hqo : 0 < qo)
    (hPc : QuadraticEnergyBounds Pc c₁ c₂) (hPo : QuadraticEnergyBounds Po o₁ o₂)
    (hQc : ∀ z, qc * squaredEuclideanNorm z ≤ quadraticEnergy Qc z)
    (hQo : ∀ z, qo * squaredEuclideanNorm z ≤ quadraticEnergy Qo z)
    {x e : ℝ → Fin n → ℝ}
    (hx : ∀ s ∈ Ici 0, HasDerivWithinAt x
      ((A + B * K) *ᵥ x s - (B * K) *ᵥ e s) (Ici 0) s)
    (he : ∀ s ∈ Ici 0, HasDerivWithinAt e ((A - L * C) *ᵥ e s) (Ici 0) s) :
    let d := qc / 2
    let gain := squaredFrobeniusNorm (Pc * (B * K)) / d
    let κ := (gain + 1) / qo
    let lo := min c₁ (κ * o₁)
    let hi := max c₂ (κ * o₂)
    let lam := min d 1 / hi
    let V := fun s => compositeObserverEnergy Pc Po κ (x s) (e s)
    let E := fun s => squaredEuclideanNorm (x s) + squaredEuclideanNorm (e s)
    0 < κ ∧ 0 < lam ∧ ∀ t ≥ 0, V t ≤ Real.exp (-lam*t) * V 0 ∧
      E t ≤ (hi / lo) * Real.exp (-lam*t) * E 0 := by
  intro d gain κ lo hi lam V E
  have hd : 0 < d := half_pos hqc
  have hg : 0 ≤ gain := div_nonneg (frobenius_nonneg _) hd.le
  have hκ : 0 < κ := div_pos (by linarith only [hg]) hqo
  have hlo : 0 < lo := lt_min hc₁ (mul_pos hκ ho₁)
  have hhi : 0 < hi := lt_max_of_lt_left hc₂
  have hlam : 0 < lam := div_pos (lt_min hd one_pos) hhi
  have hV (s : ℝ) : lo * E s ≤ V s ∧ V s ≤ hi * E s := by
    have hn := squared_nonneg (x s)
    have hm := squared_nonneg (e s)
    dsimp only [V, E, compositeObserverEnergy]
    constructor
    · linarith only [(hPc (x s)).1, mul_le_mul_of_nonneg_left (hPo (e s)).1 hκ.le,
        mul_le_mul_of_nonneg_right (min_le_left c₁ (κ * o₁)) hn,
        mul_le_mul_of_nonneg_right (min_le_right c₁ (κ * o₁)) hm]
    · linarith only [(hPc (x s)).2, mul_le_mul_of_nonneg_left (hPo (e s)).2 hκ.le,
        mul_le_mul_of_nonneg_right (le_max_left c₂ (κ * o₂)) hn,
        mul_le_mul_of_nonneg_right (le_max_right c₂ (κ * o₂)) hm]
  let deriv := fun s => -quadraticEnergy Qc (x s) - 2 * (x s ⬝ᵥ (Pc *ᵥ ((B * K) *ᵥ e s))) +
    κ * (-quadraticEnergy Qo (e s))
  have hdiff (s : ℝ) (hs : s ∈ Ici 0) : HasDerivWithinAt V (deriv s) (Ici 0) s := by
    have he' := forced_energy_deriv (g := 0) ho (by simpa only [sub_zero] using he s hs)
    simp only [mulVec_zero, dotProduct_zero, mul_zero, sub_zero] at he'
    exact (forced_energy_deriv hc (hx s hs)).add (he'.const_mul κ)
  have hb (s : ℝ) (_ : s ∈ Ici 0) : deriv s ≤ -lam * V s := by
    have hr := mul_le_mul_of_nonneg_left (hV s).2 hlam.le
    have hr' : lam * hi = min d 1 := div_mul_cancel₀ _ hhi.ne'
    rw [← mul_assoc, hr'] at hr
    have hbalance : κ * qo = gain + 1 := div_mul_cancel₀ _ hqo.ne'
    have hobs := mul_le_mul_of_nonneg_left (hQo (e s)) hκ.le
    rw [← mul_assoc, hbalance] at hobs
    have hcoup := cross_term_le (Pc * (B * K)) (x s) (e s) hd
    rw [← mulVec_mulVec] at hcoup
    change -2 * _ ≤ d * _ + gain * _ at hcoup
    have hq' : qc = d + d := by dsimp [d]; ring
    rw [hq'] at hQc
    dsimp only [deriv, E] at *
    linarith only [hcoup, hQc (x s), hobs, hr,
      mul_le_mul_of_nonneg_right (min_le_left d 1) (squared_nonneg (x s)),
      mul_le_mul_of_nonneg_right (min_le_right d 1) (squared_nonneg (e s))]
  refine ⟨hκ, hlam, fun t ht => ?_⟩
  have hv := exp_decay_on_Ici hdiff hb t ht
  refine ⟨hv, ?_⟩
  have hu := mul_le_mul_of_nonneg_left (hV 0).2 (Real.exp_pos (-lam*t)).le
  calc
    E t ≤ (Real.exp (-lam*t) * (hi * E 0)) / lo :=
      (le_div_iff₀ hlo).mpr (by linarith only [(hV t).1, hv, hu])
    _ = _ := by ring

end

end ControlPaperLib.Estimation
