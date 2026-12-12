import ControlPaperLib.Foundations.LinearControl
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.OptimalControl.BellmanAndMPC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Continuous LQR gain and sector margins, and nonlinear inverse optimality

The gain includes the feedback sign. Decay rates refer to squared Euclidean norms
along forward solutions. The nonlinear verification argument uses terminal value
`2 * β * V`, so the gain coefficient `β = 1/2` gives value `V`.
-/

set_option autoImplicit false

namespace ControlPaperLib.OptimalControl

open ControlPaperLib.Foundations Matrix Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

variable {n m : ℕ}

section LQR

/-- Symmetry, a supplied inverse and the continuous algebraic Riccati equation. -/
structure SatisfiesCARE (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R Rinv : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symmP : Pᵀ = P
  symmQ : Qᵀ = Q
  symmR : Rᵀ = R
  symmRinv : Rinvᵀ = Rinv
  rightInv : R * Rinv = 1
  riccati : Aᵀ * P + P * A - P * B * Rinv * Bᵀ * P + Q = 0

/-- Continuous state feedback with the convention `u = K x`. -/
def continuousLqrGain (B : Matrix (Fin n) (Fin m) ℝ) (Rinv : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) := -(Rinv * Bᵀ * P)

variable {A P Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {R Rinv : Matrix (Fin m) (Fin m) ℝ} {α c₁ c₂ q₀ : ℝ}
  {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ}

local notation "K" => continuousLqrGain B Rinv P

private theorem gain_weight (h : SatisfiesCARE A B Q R Rinv P) :
    R * K = -(Bᵀ * P) := by
  simp only [continuousLqrGain, Matrix.mul_neg, ← Matrix.mul_assoc, h.rightInv, Matrix.one_mul]

private theorem gain_weight_transpose (h : SatisfiesCARE A B Q R Rinv P) :
    Kᵀ * R = -(P * B) := by
  simpa only [transpose_mul, transpose_neg, transpose_transpose, h.symmP, h.symmR]
    using congrArg Matrix.transpose (gain_weight h)

private theorem care_drift (h : SatisfiesCARE A B Q R Rinv P) :
    Aᵀ * P + P * A = Kᵀ * R * K - Q := by
  rw [gain_weight_transpose h, continuousLqrGain, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left h.riccati) |>.trans (by abel)

/-- Exact Lyapunov identity for every real scalar gain, including destabilizing gains. -/
theorem lqr_perturbed_lyapunov_identity (h : SatisfiesCARE A B Q R Rinv P) (α : ℝ) :
    (A + α • (B * K))ᵀ * P + P * (A + α • (B * K)) =
      -(Q + (2 * α - 1) • (Kᵀ * R * K)) := by
  have hl : (B * K)ᵀ * P = -(Kᵀ * R * K) := by
    rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, gain_weight h, Matrix.mul_neg, neg_neg]
  have hr : P * (B * K) = -(Kᵀ * R * K) := by
    rw [gain_weight_transpose h, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, hl, hr, add_add_add_comm, care_drift h, sub_smul, one_smul,
    two_mul, add_smul, smul_neg]
  abel

/-- At and above half gain the Lyapunov dissipation dominates the state cost. -/
theorem lqr_gain_margin_half_to_infty (h : SatisfiesCARE A B Q R Rinv P)
    (hR : ∀ u, 0 ≤ u ⬝ᵥ (R *ᵥ u)) (hα : 1 / 2 ≤ α) (v : Fin n → ℝ) :
    v ⬝ᵥ (((A + α • (B * K))ᵀ * P + P * (A + α • (B * K))) *ᵥ v) ≤
      -(v ⬝ᵥ (Q *ᵥ v)) := by
  rw [lqr_perturbed_lyapunov_identity h, neg_mulVec, dotProduct_neg, neg_le_neg_iff,
    add_mulVec, dotProduct_add, le_add_iff_nonneg_right, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  exact mul_nonneg (by linarith only [hα]) (hR _)

/-- With coercive state cost the endpoint is included and there is no upper gain limit. -/
theorem lqr_gain_margin_exponential_stability (h : SatisfiesCARE A B Q R Rinv P)
    (hR : ∀ u, 0 ≤ u ⬝ᵥ (R *ᵥ u)) (hα : 1 / 2 ≤ α) (hc₁ : 0 < c₁) (hq : 0 < q₀)
    (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (hx : IsForwardSolutionIci (fun z => (A + α • (B * K)) *ᵥ z) a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (a i)^2 := by
  refine continuous_lyapunov_exp_decay ⟨h.symmP, rfl⟩ hc₁ hq hP (fun v => (hQ v).trans ?_) hx ht
  rw [neg_mulVec, dotProduct_neg, le_neg]
  exact lqr_gain_margin_half_to_infty h hR hα v

variable {r : Fin m → ℝ} {φ : Fin m → ℝ → ℝ}

private theorem sector_weight (hr : ∀ i, 0 < r i)
    (hφ : ∀ i σ, 1 / 2 * σ^2 ≤ σ * φ i σ) (w : Fin m → ℝ) :
    w ⬝ᵥ (diagonal r *ᵥ w) ≤ 2 * ((fun i => φ i (w i)) ⬝ᵥ (diagonal r *ᵥ w)) := by
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (hφ i (w i)) (hr i).le]

private theorem sector_dissipation (h : SatisfiesCARE A B Q (diagonal r) Rinv P)
    (hr : ∀ i, 0 < r i) (hφ : ∀ i σ, 1 / 2 * σ^2 ≤ σ * φ i σ) (v : Fin n → ℝ) :
    2 * (v ⬝ᵥ (P *ᵥ (A *ᵥ v + B *ᵥ (fun i => φ i ((K *ᵥ v) i))))) ≤
      -(v ⬝ᵥ (Q *ᵥ v)) := by
  have hd := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) (care_drift h)
  have hs (z : Fin n → ℝ) : z ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ z) := by
    simpa only [h.symmP] using dotProduct_transpose_mulVec P z v
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ v) (A *ᵥ v), hs (A *ᵥ v),
    dotProduct_comm (diagonal r *ᵥ (K *ᵥ v)) (K *ᵥ v)] at hd
  have hu (u : Fin m → ℝ) : v ⬝ᵥ (P *ᵥ (B *ᵥ u)) = -(u ⬝ᵥ (diagonal r *ᵥ (K *ᵥ v))) := by
    rw [mulVec_mulVec v (diagonal r), gain_weight h, neg_mulVec, dotProduct_neg, neg_neg,
      ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ v), hs]
  rw [mulVec_add, dotProduct_add, hu]
  linarith only [hd, sector_weight hr hφ (K *ᵥ v)]

local notation "Fφ" => fun z => A *ᵥ z + B *ᵥ (fun i => φ i ((K *ᵥ z) i))

/-- The true derivative along any forward solution satisfies the sector estimate. -/
theorem lqr_sector_nonlinearity_derivative (h : SatisfiesCARE A B Q (diagonal r) Rinv P)
    (hr : ∀ i, 0 < r i) (hφ : ∀ i σ, 1 / 2 * σ^2 ≤ σ * φ i σ)
    (hx : IsForwardSolutionIci Fφ a x) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d ≤ -(x t ⬝ᵥ (Q *ᵥ x t)),
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) d (Ici 0) t := by
  refine ⟨_, sector_dissipation h hr hφ (x t), ?_⟩
  let v := (Fφ) (x t)
  have hi := hasDerivWithinAt_pi.mp (hx.2 t ht)
  have hp (i : Fin n) : HasDerivWithinAt (fun s => (P *ᵥ x s) i) ((P *ᵥ v) i) (Ici 0) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  have he : 2 * (x t ⬝ᵥ (P *ᵥ v)) = v ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ v) := by
    rw [two_mul, ← h.symmP, dotProduct_transpose_mulVec P v, h.symmP]
  rw [he]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hp i)

/-- Componentwise memoryless feedback with only a lower sector bound. -/
theorem lqr_sector_nonlinearity_stability (h : SatisfiesCARE A B Q (diagonal r) Rinv P)
    (hr : ∀ i, 0 < r i) (hφ : ∀ i σ, 1 / 2 * σ^2 ≤ σ * φ i σ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q₀)
    (hP : ∀ v, c₁ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ c₂ * ∑ i, (v i)^2)
    (hQ : ∀ v, q₀ * ∑ i, (v i)^2 ≤ v ⬝ᵥ (Q *ᵥ v))
    (hx : IsForwardSolutionIci Fφ a x) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ (c₂ / c₁) * Real.exp (-(q₀ / c₂) * t) * ∑ i, (a i)^2 := by
  choose! d hd hd' using fun s (hs : 0 ≤ s) => lqr_sector_nonlinearity_derivative h hr hφ hx hs
  have hb (s : ℝ) (hs : 0 ≤ s) : d s ≤ -(q₀ / c₂) * (x s ⬝ᵥ (P *ᵥ x s)) := by
    rw [neg_mul, le_neg]
    calc
      _ ≤ q₀ / c₂ * (c₂ * ∑ i, (x s i)^2) :=
        mul_le_mul_of_nonneg_left (hP _).2 (div_nonneg hq.le hc₂.le)
      _ = q₀ * ∑ i, (x s i)^2 := by field_simp
      _ ≤ _ := (hQ _).trans (le_neg.mpr (hd s hs))
  have he := exp_decay_on_Ici hd' hb t ht
  rw [hx.1] at he
  have hb' := (hP (x t)).1.trans (he.trans (mul_le_mul_of_nonneg_left (hP a).2 (Real.exp_pos _).le))
  calc
    _ ≤ (Real.exp (-(q₀ / c₂) * t) * (c₂ * ∑ i, (a i)^2)) / c₁ :=
      (le_div_iff₀ hc₁).mpr (by simpa only [mul_comm c₁] using hb')
    _ = _ := by ring

section Frequency

open scoped ComplexOrder

local notation "ℂm(" M ")" => Matrix.map M Complex.ofRealHom

private theorem complex_transpose {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) :
    ℂm(Mᵀ) = ℂm(M)ᴴ := by
  ext
  simp

private theorem return_difference_algebra
    {A P Q : Matrix (Fin n) (Fin n) ℂ} {B X : Matrix (Fin n) (Fin m) ℂ}
    {G : Matrix (Fin m) (Fin n) ℂ} {R : Matrix (Fin m) (Fin m) ℂ} {s : ℂ}
    (hs : star s = -s) (hx : A * X = s • X - B)
    (hk : R * G = -(Bᴴ * P)) (hk' : Gᴴ * R = -(P * B))
    (hd : Aᴴ * P + P * A = Gᴴ * R * G - Q) :
    (1 - G * X)ᴴ * R * (1 - G * X) = R + Xᴴ * Q * X := by
  have hx' := congrArg Matrix.conjTranspose hx
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, hs] at hx'
  have hq : Q = Gᴴ * R * G - (Aᴴ * P + P * A) := by rw [hd]; abel
  rw [hq, conjTranspose_sub, conjTranspose_one, conjTranspose_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R G, hk, hk', ← Matrix.mul_assoc Xᴴ Aᴴ, hx', hx]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.mul_smul, neg_smul]
  rw [Matrix.mul_neg Xᴴ (P * B)]
  simp only [Matrix.mul_assoc]
  abel

/-- Kalman's return difference at every regular imaginary frequency. With the signed
gain, the return difference is `1 - K X` for the open-loop state response `X`. -/
theorem lqr_return_difference (h : SatisfiesCARE A B Q R Rinv P)
    (hQ : ℂm(Q).PosSemidef) (ω : ℝ)
    (hω : IsUnit (((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - ℂm(A)).det) :
    let X := (((ω : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - ℂm(A))⁻¹ * ℂm(B)
    let D := 1 - ℂm(K) * X
    Dᴴ * ℂm(R) * D = ℂm(R) + Xᴴ * ℂm(Q) * X ∧
      (Dᴴ * ℂm(R) * D - ℂm(R)).PosSemidef := by
  intro X D
  let s := (ω : ℂ) * Complex.I
  have hs : star s = -s := by simp [s]
  have hx : ℂm(A) * X = s • X - ℂm(B) := by
    have he : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - ℂm(A)) * X = ℂm(B) := by
      unfold X
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hω, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at he
    rw [← he]; abel
  have hk := congrArg (fun M => ℂm(M)) (gain_weight h)
  have hk' := congrArg (fun M => ℂm(M)) (gain_weight_transpose h)
  have hd := congrArg (fun M => ℂm(M)) (care_drift h)
  rw [Matrix.map_neg _ (map_neg Complex.ofRealHom)] at hk hk'
  simp only [Matrix.map_mul, complex_transpose] at hk hk'
  simp only [Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _),
    Matrix.map_mul, complex_transpose] at hd
  have he := return_difference_algebra hs hx hk hk' hd
  exact ⟨he, by dsimp only [D]; rw [he, add_sub_cancel_left]; exact hQ.conjTranspose_mul_mul_same X⟩

private theorem zero_dissipation_of_eigenmode
    {M P Q : Matrix (Fin n) (Fin n) ℂ} {G : Matrix (Fin m) (Fin n) ℂ}
    {R : Matrix (Fin m) (Fin m) ℂ} {c : ℝ} {s : ℂ} {v : Fin n → ℂ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hr : R.PosDef) (hc : 0 < c)
    (hd : Mᴴ * P + P * M = -(Q + c • (Gᴴ * R * G)))
    (hv : M *ᵥ v = s • v) (hs : 0 ≤ s.re) :
    Q *ᵥ v = 0 ∧ G *ᵥ v = 0 := by
  have he := congrArg (fun N => star v ⬝ᵥ (N *ᵥ v)) hd
  have hcross (U : Matrix (Fin m) (Fin n) ℂ) (w : Fin m → ℂ) :
      star v ⬝ᵥ (Uᴴ *ᵥ w) = star (U *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_mulVec, star_mulVec]
  have hm : star v ⬝ᵥ (Mᴴ *ᵥ (P *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_mulVec, star_mulVec]
  simp only [add_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_neg, dotProduct_smul, hcross, hm, hv, mulVec_smul, star_smul,
    smul_dotProduct, smul_eq_mul, Complex.real_smul] at he
  rw [← add_mul, add_comm (star s), Complex.star_def, Complex.add_conj] at he
  have hn := mul_nonneg (Complex.zero_le_real.mpr (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hs))
    (hp.dotProduct_mulVec_nonneg v)
  have hu := mul_nonneg (Complex.zero_le_real.mpr hc.le)
    (hr.posSemidef.dotProduct_mulVec_nonneg (G *ᵥ v))
  rw [he] at hn
  have hz := le_antisymm (neg_nonneg.mp hn) (add_nonneg (hq.dotProduct_mulVec_nonneg v) hu)
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (hq.dotProduct_mulVec_nonneg v) hu).mp hz
  refine ⟨hq.dotProduct_mulVec_zero_iff.mp h₁, ?_⟩
  by_contra hne
  exact (mul_pos (Complex.zero_lt_real.mpr hc) (hr.dotProduct_mulVec_pos hne)).ne' h₂

private theorem complex_smul {i j : ℕ} (c : ℝ) (M : Matrix (Fin i) (Fin j) ℝ) :
    ℂm(c • M) = c • ℂm(M) := by
  ext
  simp [Complex.real_smul]

/-- With a semidefinite Riccati solution and state cost, detectability excludes
every closed-loop eigenmode in the closed right half-plane for gains above half.
The kernel of the state cost is also the kernel of its positive square root. -/
theorem lqr_gain_margin_detectable (h : SatisfiesCARE A B Q R Rinv P)
    (hP : ℂm(P).PosSemidef) (hQ : ℂm(Q).PosSemidef) (hR : ℂm(R).PosDef)
    (hdet : ∀ (s : ℂ) (v : Fin n → ℂ), 0 ≤ s.re → ℂm(A) *ᵥ v = s • v →
      ℂm(Q) *ᵥ v = 0 → v = 0)
    (hα : 1 / 2 < α) {s : ℂ} {v : Fin n → ℂ} (hne : v ≠ 0)
    (hv : ℂm(A + α • (B * K)) *ᵥ v = s • v) : s.re < 0 := by
  by_contra! hs
  have hd := congrArg (fun N => ℂm(N)) (lqr_perturbed_lyapunov_identity h α)
  rw [Matrix.map_neg _ (map_neg Complex.ofRealHom)] at hd
  simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, complex_transpose, complex_smul]
    at hd hv
  obtain ⟨hq, hk⟩ := zero_dissipation_of_eigenmode hP hQ hR (by linarith only [hα]) hd hv hs
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, hk, mulVec_zero, smul_zero, add_zero] at hv
  exact hne (hdet s v hs hv hq)

end Frequency

end LQR

section Nonlinear

variable (β : ℝ) (R Rinv : Matrix (Fin m) (Fin m) ℝ)
  (f : (Fin n → ℝ) → Fin n → ℝ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
  (grad : (Fin n → ℝ) → Fin n → ℝ)

/-- Feedback for the value function `2 * β * V`, where `grad` represents the derivative of `V`. -/
def inverseOptimalFeedback (z : Fin n → ℝ) : Fin m → ℝ :=
  (-β) • (Rinv *ᵥ ((g z)ᵀ *ᵥ grad z))

/-- The state penalty forced by the Hamilton–Jacobi equation. -/
def inverseOptimalStateCost (z : Fin n → ℝ) : ℝ :=
  let b := (g z)ᵀ *ᵥ grad z
  β^2 * (b ⬝ᵥ (Rinv *ᵥ b)) - 2 * β * (grad z ⬝ᵥ f z)

/-- Running cost with input weight `R`. -/
def inverseOptimalRunningCost (z : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  inverseOptimalStateCost β Rinv f g grad z + u ⬝ᵥ (R *ᵥ u)

/-- Weighted deviation from the candidate feedback. -/
def inverseOptimalGap (z : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  let e := u - inverseOptimalFeedback β Rinv g grad z
  e ⬝ᵥ (R *ᵥ e)

variable {β R Rinv f g grad} {V ℓ : (Fin n → ℝ) → ℝ} {α T : ℝ}
  {a : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}

local notation "κ" => inverseOptimalFeedback β Rinv g grad
local notation "L" => inverseOptimalRunningCost β R Rinv f g grad
local notation "gap" => inverseOptimalGap β R Rinv g grad

private theorem inverse_energy_nonneg (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v)) (b : Fin m → ℝ) : 0 ≤ b ⬝ᵥ (Rinv *ᵥ b) := by
  rw [dotProduct_comm]
  simpa only [mulVec_mulVec b R, hi, one_mulVec] using hR (Rinv *ᵥ b)

/-- For every gain coefficient at least one, the CLF inequality gives a nonnegative
state cost dominating the scaled CLF dissipation. -/
theorem inverse_optimal_state_cost_lower_bound (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v)) (hβ : 1 ≤ β)
    (hℓ : ∀ z, 0 ≤ ℓ z)
    (hclf : ∀ z, let b := (g z)ᵀ *ᵥ grad z
                 grad z ⬝ᵥ f z - 1 / 2 * (b ⬝ᵥ (Rinv *ᵥ b)) ≤ -ℓ z) (z : Fin n → ℝ) :
    0 ≤ 2 * β * ℓ z ∧ 2 * β * ℓ z ≤ inverseOptimalStateCost β Rinv f g grad z := by
  have hb : 0 ≤ β := by linarith only [hβ]
  refine ⟨mul_nonneg (by positivity) (hℓ z), ?_⟩
  unfold inverseOptimalStateCost
  have hc := hclf z
  dsimp only at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc hb,
    mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hβ))
      (inverse_energy_nonneg hi hR ((g z)ᵀ *ᵥ grad z))]

/-- Pointwise HJB identity for arbitrary input and arbitrary scaling. -/
theorem nonlinear_inverse_optimality_hjb (hs : Rᵀ = R) (hi : R * Rinv = 1)
    (z : Fin n → ℝ) (v : Fin m → ℝ) :
    2 * β * (grad z ⬝ᵥ (f z + g z *ᵥ v)) + L z v = gap z v := by
  let b := (g z)ᵀ *ᵥ grad z
  let w := Rinv *ᵥ b
  have hw : R *ᵥ w = b := by simp only [w, mulVec_mulVec b R, hi, one_mulVec]
  have hcross : w ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ b := by
    simpa only [hs, hw] using dotProduct_transpose_mulVec R w v
  have hu : grad z ⬝ᵥ (g z *ᵥ v) = v ⬝ᵥ b := (dotProduct_transpose_mulVec _ _ _).symm
  change _ + (β^2 * (b ⬝ᵥ w) - 2 * β * (grad z ⬝ᵥ f z) + v ⬝ᵥ (R *ᵥ v)) =
    (v - (-β) • w) ⬝ᵥ (R *ᵥ (v - (-β) • w))
  simp only [dotProduct_add, hu, mulVec_sub, mulVec_smul, hw, sub_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross, dotProduct_comm w b]
  ring

/-- The half-gain margin holds for the scaled value function with its exact state cost. -/
theorem nonlinear_inverse_optimality_gain_margin (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v)) (hα : 1 / 2 ≤ α) (z : Fin n → ℝ) :
    2 * β * (grad z ⬝ᵥ (f z + g z *ᵥ (α • κ z))) ≤
      -inverseOptimalStateCost β Rinv f g grad z := by
  let b := (g z)ᵀ *ᵥ grad z
  have hu : grad z ⬝ᵥ (g z *ᵥ (Rinv *ᵥ b)) = b ⬝ᵥ (Rinv *ᵥ b) := by
    rw [← dotProduct_transpose_mulVec, dotProduct_comm]
  change 2 * β * (grad z ⬝ᵥ (f z + g z *ᵥ (α • (-β) • (Rinv *ᵥ b)))) ≤
    -(β^2 * (b ⬝ᵥ (Rinv *ᵥ b)) - 2 * β * (grad z ⬝ᵥ f z))
  simp only [mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hu]
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ 2 * α - 1 by linarith only [hα])
    (sq_nonneg β)) (inverse_energy_nonneg hi hR b)]

/-- Along a perturbed feedback trajectory the original CLF still dissipates at least `ℓ`. -/
theorem nonlinear_inverse_optimality_clf_descent (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v)) (hβ : 1 ≤ β) (hα : 1 / 2 ≤ α)
    (hV : ∀ z, HasFDerivAt V (dotProductBilin ℝ ℝ (grad z)).toContinuousLinearMap z)
    (hℓ : ∀ z, 0 ≤ ℓ z)
    (hclf : ∀ z, let b := (g z)ᵀ *ᵥ grad z
                 grad z ⬝ᵥ f z - 1 / 2 * (b ⬝ᵥ (Rinv *ᵥ b)) ≤ -ℓ z)
    (hx : IsForwardSolutionIci (fun z => f z + g z *ᵥ (α • κ z)) a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d ≤ -ℓ (x t), HasDerivWithinAt (fun s => V (x s)) d (Ici 0) t := by
  refine ⟨grad (x t) ⬝ᵥ (f (x t) + g (x t) *ᵥ (α • κ (x t))), ?_,
    (hV _).comp_hasDerivWithinAt t (hx.2 t ht)⟩
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * β by linarith only [hβ])).mp
  rw [mul_neg]
  exact (nonlinear_inverse_optimality_gain_margin hi hR hα _).trans
    (neg_le_neg (inverse_optimal_state_cost_lower_bound hi hR hβ hℓ hclf _).2)

local notation "dyn" => fun z v => f z + g z *ᵥ v

/-- The excess of running plus terminal cost over the initial value is exactly the
integrated quadratic feedback error. Both integrability hypotheses concern finite intervals. -/
theorem nonlinear_inverse_optimality_cost_bound (hs : Rᵀ = R) (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v))
    (hV : ∀ z, HasFDerivAt V (dotProductBilin ℝ ℝ (grad z)).toContinuousLinearMap z)
    (hx : IsControlledSolutionIci dyn u a x) (hT : 0 ≤ T)
    (hL : IntervalIntegrable (fun s => L (x s) (u s)) volume 0 T)
    (he : IntervalIntegrable (fun s => gap (x s) (u s)) volume 0 T) :
    2 * β * V (x T) - 2 * β * V a + (∫ s in (0 : ℝ)..T, L (x s) (u s)) =
      (∫ s in (0 : ℝ)..T, gap (x s) (u s)) ∧
    2 * β * V a ≤ 2 * β * V (x T) + (∫ s in (0 : ℝ)..T, L (x s) (u s)) := by
  have hd (s : ℝ) (ht : 0 ≤ s) :
      HasDerivWithinAt (fun t => 2 * β * V (x t))
        (gap (x s) (u s) - L (x s) (u s)) (Ici 0) s := by
    rw [← nonlinear_inverse_optimality_hjb hs hi, add_sub_cancel_right]
    exact ((hV _).comp_hasDerivWithinAt s (hx.2 s ht)).const_mul (2 * β)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun s ht => (hd s ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s ht => (hd s ht.1.le).mono (fun _ h => ht.1.le.trans (le_of_lt h))) (he.sub hL)
  rw [intervalIntegral.integral_sub he hL, hx.1] at hftc
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, gap (x s) (u s) :=
    intervalIntegral.integral_nonneg hT fun _ _ => hR _
  exact ⟨eq_sub_iff_add_eq.mp hftc.symm, by linarith only [hftc, hnn]⟩

variable {y : ℝ → Fin n → ℝ}

/-- The optimal feedback attains the value on every finite interval. -/
theorem nonlinear_inverse_optimality_feedback_value (hs : Rᵀ = R) (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v))
    (hV : ∀ z, HasFDerivAt V (dotProductBilin ℝ ℝ (grad z)).toContinuousLinearMap z)
    (hy : IsForwardSolutionIci (fun z => f z + g z *ᵥ κ z) a y) (hT : 0 ≤ T)
    (hyL : IntervalIntegrable (fun s => L (y s) (κ (y s))) volume 0 T) :
    2 * β * V (y T) + (∫ s in (0 : ℝ)..T, L (y s) (κ (y s))) = 2 * β * V a := by
  have hy' : IsControlledSolutionIci dyn (fun s => κ (y s)) a y := ⟨hy.1, hy.2⟩
  have hz (z : Fin n → ℝ) : gap z (κ z) = 0 := by simp [inverseOptimalGap]
  have heq := (nonlinear_inverse_optimality_cost_bound hs hi hR hV hy' hT hyL
    (by simp [hz])).1
  simp only [hz, intervalIntegral.integral_zero] at heq
  linarith only [heq]

/-- The feedback minimizes running plus terminal cost over admissible trajectories. -/
theorem nonlinear_inverse_optimality_optimal (hs : Rᵀ = R) (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v))
    (hV : ∀ z, HasFDerivAt V (dotProductBilin ℝ ℝ (grad z)).toContinuousLinearMap z)
    (hy : IsForwardSolutionIci (fun z => f z + g z *ᵥ κ z) a y)
    (hx : IsControlledSolutionIci dyn u a x) (hT : 0 ≤ T)
    (hyL : IntervalIntegrable (fun s => L (y s) (κ (y s))) volume 0 T)
    (hL : IntervalIntegrable (fun s => L (x s) (u s)) volume 0 T)
    (he : IntervalIntegrable (fun s => gap (x s) (u s)) volume 0 T) :
    2 * β * V (y T) + (∫ s in (0 : ℝ)..T, L (y s) (κ (y s))) ≤
      2 * β * V (x T) + (∫ s in (0 : ℝ)..T, L (x s) (u s)) := by
  rw [nonlinear_inverse_optimality_feedback_value hs hi hR hV hy hT hyL]
  exact (nonlinear_inverse_optimality_cost_bound hs hi hR hV hx hT hL he).2

/-- Among trajectories converging to zero, the feedback realizes limiting cost
`2 * β * V a`. In particular `β = 1/2` yields the Freeman–Kokotović value `V a`. -/
theorem nonlinear_inverse_optimality_infinite_horizon (hs : Rᵀ = R) (hi : R * Rinv = 1)
    (hR : ∀ v, 0 ≤ v ⬝ᵥ (R *ᵥ v))
    (hV : ∀ z, HasFDerivAt V (dotProductBilin ℝ ℝ (grad z)).toContinuousLinearMap z)
    (hV₀ : V 0 = 0)
    (hy : IsForwardSolutionIci (fun z => f z + g z *ᵥ κ z) a y)
    (hy₀ : Tendsto y atTop (𝓝 0))
    (hyL : ∀ T ≥ 0, IntervalIntegrable (fun s => L (y s) (κ (y s))) volume 0 T) :
    Tendsto (fun T => ∫ s in (0 : ℝ)..T, L (y s) (κ (y s))) atTop (𝓝 (2 * β * V a)) ∧
    ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (J : ℝ),
      IsControlledSolutionIci dyn u a x → Tendsto x atTop (𝓝 0) →
      (∀ T ≥ 0, IntervalIntegrable (fun s => L (x s) (u s)) volume 0 T) →
      (∀ T ≥ 0, IntervalIntegrable (fun s => gap (x s) (u s)) volume 0 T) →
      Tendsto (fun T => ∫ s in (0 : ℝ)..T, L (x s) (u s)) atTop (𝓝 J) → 2 * β * V a ≤ J := by
  have hv {w : ℝ → Fin n → ℝ} (hw : Tendsto w atTop (𝓝 0)) :
      Tendsto (fun T => 2 * β * V (w T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hV₀, mul_zero] using
      (((hV 0).continuousAt.tendsto.comp hw).const_mul (2 * β))
  constructor
  · have hlim := (tendsto_const_nhds (x := 2 * β * V a)).sub (hv hy₀)
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
    exact sub_eq_of_eq_add ((nonlinear_inverse_optimality_feedback_value hs hi hR hV hy ht
      (hyL T ht)).symm.trans (add_comm _ _))
  · intro x u J hx hx₀ hL he hJ
    have hlim := (hv hx₀).add hJ
    rw [zero_add] at hlim
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
    exact (nonlinear_inverse_optimality_cost_bound hs hi hR hV hx ht (hL T ht) (he T ht)).2

end Nonlinear

end

end ControlPaperLib.OptimalControl
