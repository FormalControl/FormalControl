import ControlPaperLib.Estimation.ObserversAndSeparation

/-! # Nonlinear observers with Lipschitz or monotone increments

All rates refer to squared Euclidean error along forward solutions.
For the circle criterion with positive feedback, the nonnegative sector
product is added to the energy derivative in the certificate.
-/

set_option autoImplicit false

namespace ControlPaperLib.Estimation

open Matrix Set Filter ControlPaperLib.Foundations
open scoped Topology

noncomputable section

variable {n m p r : ℕ}
  {A P Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {C : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ}
  {x xhat : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
  {c₁ c₂ q₀ γ τ : ℝ}

/-- The squared-error estimate and convergence of the error vector itself. -/
def ObserverErrorDecay (e : ℝ → Fin n → ℝ) (gain rate : ℝ) : Prop :=
  0 < rate ∧
  (∀ t ≥ 0, squaredEuclideanNorm (e t) ≤
    gain * Real.exp (-rate * t) * squaredEuclideanNorm (e 0)) ∧
  Tendsto e atTop (𝓝 0)

private theorem sqNorm_nonneg (z : Fin n → ℝ) : 0 ≤ squaredEuclideanNorm z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sqNorm_dot (z : Fin n → ℝ) : squaredEuclideanNorm z = z ⬝ᵥ z := by
  simp only [squaredEuclideanNorm, dotProduct, sq]

private theorem energy_derivative {e : ℝ → Fin n → ℝ} {s : ℝ} {v : Fin n → ℝ}
    (hsym : Pᵀ = P) (he : HasDerivWithinAt e v (Ici 0) s) :
    HasDerivWithinAt (fun t => quadraticEnergy P (e t))
      (2 * (e s ⬝ᵥ (P *ᵥ v))) (Ici 0) s := by
  have hi := hasDerivWithinAt_pi.mp he
  have hp (i : Fin n) : HasDerivWithinAt (fun t => (P *ᵥ e t) i) ((P *ᵥ v) i) (Ici 0) s :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  have hcross := dotProduct_transpose_mulVec P v (e s)
  rw [hsym] at hcross
  rw [two_mul]
  conv in (e s ⬝ᵥ (P *ᵥ v)) + _ => lhs; rw [← hcross]
  unfold quadraticEnergy dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hp i)

private theorem error_bound {e f : ℝ → Fin n → ℝ} {b : ℝ}
    (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀)
    (hP : QuadraticEnergyBounds P c₁ c₂)
    (he : ∀ s ≥ 0, HasDerivWithinAt e (f s) (Ici 0) s)
    (hd : ∀ s ≥ 0, 2 * (e s ⬝ᵥ (P *ᵥ f s)) ≤ -q₀ * squaredEuclideanNorm (e s) + b)
    (t : ℝ) (ht : 0 ≤ t) :
    let rate := q₀ / c₂
    squaredEuclideanNorm (e t) ≤
      (c₂ / c₁) * Real.exp (-rate * t) * squaredEuclideanNorm (e 0) +
      b / rate / c₁ * (1 - Real.exp (-rate * t)) := by
  intro rate
  have hr : 0 < rate := div_pos hq hc₂
  have hb (s : ℝ) (hs : s ∈ Ici 0) :
      2 * (e s ⬝ᵥ (P *ᵥ f s)) ≤ -rate * quadraticEnergy P (e s) + b := by
    have hu := mul_le_mul_of_nonneg_left (hP (e s)).2 hr.le
    rw [← mul_assoc, show rate * c₂ = q₀ from div_mul_cancel₀ _ hc₂.ne'] at hu
    linarith only [hd s hs, hu]
  have hv := exp_decay_with_bias_on_Ici hr.ne'
    (fun s hs => energy_derivative hsym (he s hs)) hb t ht
  have hu := mul_le_mul_of_nonneg_left (hP (e 0)).2 (Real.exp_pos (-rate * t)).le
  calc
    _ ≤ (Real.exp (-rate * t) * (c₂ * squaredEuclideanNorm (e 0)) +
        b / rate * (1 - Real.exp (-rate * t))) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by linarith only [(hP (e t)).1, hv, hu])
    _ = _ := by ring

private theorem error_decay {e f : ℝ → Fin n → ℝ}
    (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀)
    (hP : QuadraticEnergyBounds P c₁ c₂)
    (he : ∀ s ≥ 0, HasDerivWithinAt e (f s) (Ici 0) s)
    (hd : ∀ s ≥ 0, 2 * (e s ⬝ᵥ (P *ᵥ f s)) ≤ -q₀ * squaredEuclideanNorm (e s)) :
    ObserverErrorDecay e (c₂ / c₁) (q₀ / c₂) := by
  have hb := error_bound (b := 0) hsym hc₁ hc₂ hq hP he (by simpa using hd)
  simp only [zero_div, zero_mul, add_zero] at hb
  have hr := div_pos hq hc₂
  refine ⟨hr, hb, tendsto_pi_nhds.mpr fun i => ?_⟩
  have hlim : Tendsto (fun t : ℝ =>
      (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * squaredEuclideanNorm (e 0)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul
        (c₂ / c₁)).mul_const (squaredEuclideanNorm (e 0))
  have hs : Tendsto (fun t => (e t i)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact le_trans (Finset.single_le_sum (f := fun j => (e t j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hb t ht)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt

section Lipschitz

variable {φ : (Fin n → ℝ) → Fin n → ℝ} {v : ℝ → Fin p → ℝ}

/-- The plant and its copy use the same input. The innovation includes additive
measurement noise `v`, which can be set to zero. -/
def IsLipschitzObserver (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (φ : (Fin n → ℝ) → Fin n → ℝ) (x xhat : ℝ → Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (v : ℝ → Fin p → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivWithinAt x (A *ᵥ x t + φ (x t) + B *ᵥ u t) (Ici 0) t ∧
    HasDerivWithinAt xhat (A *ᵥ xhat t + φ (xhat t) + B *ᵥ u t +
      L *ᵥ (C *ᵥ x t + v t - C *ᵥ xhat t)) (Ici 0) t

private theorem lipschitz_dynamics (h : IsLipschitzObserver A B C L φ x xhat u v)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s - xhat s)
      ((A - L * C) *ᵥ (x t - xhat t) + (φ (x t) - φ (xhat t)) - L *ᵥ v t) (Ici 0) t := by
  convert ((h t ht).1.sub (h t ht).2) using 1
  simp only [sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec]
  abel

private theorem noiseless_dynamics (h : IsLipschitzObserver A B C L φ x xhat u 0)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s - xhat s)
      ((A - L * C) *ᵥ (x t - xhat t) + (φ (x t) - φ (xhat t))) (Ici 0) t := by
  simpa only [Pi.zero_apply, mulVec_zero, sub_zero] using lipschitz_dynamics h t ht

/-- The block LMI is evaluated on an arbitrary error and nonlinear increment. -/
theorem rajamani_lmi_lipschitz_observer_exp_convergence
    (h : IsLipschitzObserver A B C L φ x xhat u 0)
    (hφ : ∀ a b, squaredEuclideanNorm (φ a - φ b) ≤ γ^2 * squaredEuclideanNorm (a - b))
    (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀) (hτ : 0 ≤ τ)
    (hP : QuadraticEnergyBounds P c₁ c₂)
    (hLMI : ∀ e w, 2 * (e ⬝ᵥ (P *ᵥ ((A - L * C) *ᵥ e + w))) +
      τ * (γ^2 * squaredEuclideanNorm e - squaredEuclideanNorm w) ≤
      -q₀ * squaredEuclideanNorm e) :
    ObserverErrorDecay (fun t => x t - xhat t) (c₂ / c₁) (q₀ / c₂) := by
  apply error_decay hsym hc₁ hc₂ hq hP (noiseless_dynamics h)
  intro s _
  exact (le_add_of_nonneg_right (mul_nonneg hτ (sub_nonneg.mpr (hφ (x s) (xhat s))))).trans
    (hLMI (x s - xhat s) (φ (x s) - φ (xhat s)))

-- Expanding the nonnegative energy of γ e - w gives the sharp c₂ bound.
private theorem lipschitz_cross (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hP : QuadraticEnergyBounds P c₁ c₂) (hγ : 0 ≤ γ) {e w : Fin n → ℝ}
    (hw : squaredEuclideanNorm w ≤ γ^2 * squaredEuclideanNorm e) :
    2 * (e ⬝ᵥ (P *ᵥ w)) ≤ 2 * γ * c₂ * squaredEuclideanNorm e := by
  rcases hγ.eq_or_lt with hz | hpos
  · subst γ
    have heq := le_antisymm (show squaredEuclideanNorm w ≤ 0 by simpa using hw)
      (sqNorm_nonneg w)
    rw [sqNorm_dot, dotProduct_self_eq_zero] at heq
    simp [heq]
  have hnonneg : 0 ≤ quadraticEnergy P (γ • e - w) :=
    (mul_nonneg hc₁.le (sqNorm_nonneg _)).trans (hP _).1
  have hcross := dotProduct_transpose_mulVec P w e
  rw [hsym] at hcross
  simp only [quadraticEnergy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross] at hnonneg
  have he := mul_le_mul_of_nonneg_left (hP e).2 (sq_nonneg γ)
  have hu := (hP w).2.trans (mul_le_mul_of_nonneg_left hw hc₂.le)
  unfold quadraticEnergy at he hu
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  linarith only [hnonneg, he, hu]

private theorem thau_dissipation {F : Matrix (Fin n) (Fin n) ℝ}
    (hlyap : SatisfiesContinuousLyapunov F P Q)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hP : QuadraticEnergyBounds P c₁ c₂)
    (hQ : ∀ e, q₀ * squaredEuclideanNorm e ≤ quadraticEnergy Q e)
    (hγ : 0 ≤ γ) {e w : Fin n → ℝ}
    (hw : squaredEuclideanNorm w ≤ γ^2 * squaredEuclideanNorm e) :
    2 * (e ⬝ᵥ (P *ᵥ (F *ᵥ e + w))) ≤ -(q₀ - 2 * γ * c₂) * squaredEuclideanNorm e := by
  have hlin := hQ e
  have hcross := dotProduct_transpose_mulVec P (F *ᵥ e) e
  rw [hlyap.1] at hcross
  simp only [quadraticEnergy, ← hlyap.2, neg_mulVec, dotProduct_neg, add_mulVec,
    dotProduct_add, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm (P *ᵥ e) (F *ᵥ e), hcross] at hlin
  rw [mulVec_add, dotProduct_add]
  linarith only [hlin, lipschitz_cross hlyap.1 hc₁ hc₂ hP hγ hw]

/-- Thau's margin uses the upper quadratic bound on P and allows γ = 0. -/
theorem thau_lipschitz_observer_exp_convergence
    (h : IsLipschitzObserver A B C L φ x xhat u 0)
    (hφ : ∀ a b, squaredEuclideanNorm (φ a - φ b) ≤ γ^2 * squaredEuclideanNorm (a - b))
    (hlyap : SatisfiesContinuousLyapunov (A - L * C) P Q)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hP : QuadraticEnergyBounds P c₁ c₂)
    (hQ : ∀ e, q₀ * squaredEuclideanNorm e ≤ quadraticEnergy Q e)
    (hγ : 0 ≤ γ) (hmargin : 2 * γ * c₂ < q₀) :
    ObserverErrorDecay (fun t => x t - xhat t) (c₂ / c₁) ((q₀ - 2 * γ * c₂) / c₂) := by
  apply error_decay hlyap.1 hc₁ hc₂ (sub_pos.mpr hmargin) hP (noiseless_dynamics h)
  exact fun s _ => thau_dissipation hlyap hc₁ hc₂ hP hQ hγ (hφ (x s) (xhat s))

private theorem noise_cross {d vBar : ℝ} (hd : 0 < d)
    (M : Matrix (Fin n) (Fin p) ℝ) (e : Fin n → ℝ) {z : Fin p → ℝ}
    (hz : squaredEuclideanNorm z ≤ vBar^2) :
    -2 * (e ⬝ᵥ (M *ᵥ z)) ≤ d * squaredEuclideanNorm e + squaredFrobeniusNorm M * vBar^2 / d := by
  have hrow (i : Fin n) : ((M *ᵥ z) i)^2 ≤ squaredEuclideanNorm (M i) * vBar^2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) z).trans
      (mul_le_mul_of_nonneg_left hz (sqNorm_nonneg _))
  have hm : squaredEuclideanNorm (M *ᵥ z) ≤ squaredFrobeniusNorm M * vBar^2 := by
    rw [squaredFrobeniusNorm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hrow i
  have hy := sqNorm_nonneg (d • e + M *ᵥ z)
  rw [sqNorm_dot] at hm ⊢
  simp only [sqNorm_dot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (M *ᵥ z) e] at hy
  apply (mul_le_mul_iff_of_pos_right hd).mp
  rw [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith only [hm, hy]

/-- With bounded Euclidean measurement noise, half the Thau margin absorbs the
noise cross term. The bias contribution starts at zero and approaches the
explicit bound `‖P L‖_F² vBar² / (d * rate * c₁)`. -/
theorem lipschitz_observer_measurement_noise_bound {vBar : ℝ}
    (h : IsLipschitzObserver A B C L φ x xhat u v)
    (hφ : ∀ a b, squaredEuclideanNorm (φ a - φ b) ≤ γ^2 * squaredEuclideanNorm (a - b))
    (hlyap : SatisfiesContinuousLyapunov (A - L * C) P Q)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hP : QuadraticEnergyBounds P c₁ c₂)
    (hQ : ∀ e, q₀ * squaredEuclideanNorm e ≤ quadraticEnergy Q e)
    (hγ : 0 ≤ γ) (hmargin : 2 * γ * c₂ < q₀)
    (hv : ∀ t ≥ 0, squaredEuclideanNorm (v t) ≤ vBar^2) (t : ℝ) (ht : 0 ≤ t) :
    let d := (q₀ - 2 * γ * c₂) / 2
    let rate := d / c₂
    squaredEuclideanNorm (x t - xhat t) ≤
      (c₂ / c₁) * Real.exp (-rate * t) * squaredEuclideanNorm (x 0 - xhat 0) +
      squaredFrobeniusNorm (P * L) * vBar^2 / d / rate / c₁ * (1 - Real.exp (-rate * t)) := by
  intro d rate
  have hd : 0 < d := half_pos (sub_pos.mpr hmargin)
  refine error_bound (b := squaredFrobeniusNorm (P * L) * vBar^2 / d)
    hlyap.1 hc₁ hc₂ hd hP (lipschitz_dynamics h) ?_ t ht
  intro s hs
  have hnom := thau_dissipation hlyap hc₁ hc₂ hP hQ hγ (hφ (x s) (xhat s))
  have hn := noise_cross hd (P * L) (x s - xhat s) (hv s hs)
  rw [← mulVec_mulVec] at hn
  rw [mulVec_sub P, dotProduct_sub]
  dsimp only [d] at hn ⊢
  linarith only [hnom, hn]

end Lipschitz

section Circle

variable {G : Matrix (Fin n) (Fin r) ℝ} {H : Matrix (Fin r) (Fin n) ℝ}
  {K : Matrix (Fin r) (Fin p) ℝ} {ψ : (Fin r → ℝ) → Fin r → ℝ}

/-- The output innovation corrects both the state equation and the argument of ψ. -/
def IsCircleObserver (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (K : Matrix (Fin r) (Fin p) ℝ) (ψ : (Fin r → ℝ) → Fin r → ℝ)
    (x xhat : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivWithinAt x (A *ᵥ x t + G *ᵥ ψ (H *ᵥ x t) + B *ᵥ u t) (Ici 0) t ∧
    HasDerivWithinAt xhat (A *ᵥ xhat t +
      G *ᵥ ψ (H *ᵥ xhat t + K *ᵥ (C *ᵥ x t - C *ᵥ xhat t)) +
      B *ᵥ u t + L *ᵥ (C *ᵥ x t - C *ᵥ xhat t)) (Ici 0) t

/-- Arcak–Kokotović circle criterion. For the error equation with `+ G w`,
the certificate adds the nonnegative sector term. Subtracting it would
permit positive feedback of arbitrarily large slope. -/
theorem arcak_kokotovic_circle_observer_exp_convergence
    (h : IsCircleObserver A B C L G H K ψ x xhat u)
    (hψ : ∀ a b i, 0 ≤ (ψ a i - ψ b i) * (a i - b i))
    (hsym : Pᵀ = P) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀) (hτ : 0 ≤ τ)
    (hP : QuadraticEnergyBounds P c₁ c₂)
    (hLMI : ∀ e w, 2 * (e ⬝ᵥ (P *ᵥ ((A - L * C) *ᵥ e + G *ᵥ w))) +
      2 * τ * (w ⬝ᵥ ((H - K * C) *ᵥ e)) ≤ -q₀ * squaredEuclideanNorm e) :
    ObserverErrorDecay (fun t => x t - xhat t) (c₂ / c₁) (q₀ / c₂) := by
  let a := fun t => H *ᵥ x t
  let b := fun t => H *ᵥ xhat t + K *ᵥ (C *ᵥ x t - C *ᵥ xhat t)
  let w := fun t => ψ (a t) - ψ (b t)
  have he (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun s => x s - xhat s)
      ((A - L * C) *ᵥ (x t - xhat t) + G *ᵥ w t) (Ici 0) t := by
    convert ((h t ht).1.sub (h t ht).2) using 1
    simp only [w, a, b, sub_mulVec, mulVec_sub, ← mulVec_mulVec]
    abel
  apply error_decay hsym hc₁ hc₂ hq hP he
  intro t _
  have hab : (H - K * C) *ᵥ (x t - xhat t) = a t - b t := by
    simp only [a, b, sub_mulVec, mulVec_sub, ← mulVec_mulVec]
    abel
  have hsector : 0 ≤ w t ⬝ᵥ ((H - K * C) *ᵥ (x t - xhat t)) := by
    rw [hab]
    exact Finset.sum_nonneg fun i _ => hψ (a t) (b t) i
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hτ) hsector)).trans
    (hLMI (x t - xhat t) (w t))

end Circle

end

end ControlPaperLib.Estimation
