import Mathlib
import ControlPaperLib.Foundations.DiscreteDynamics
import ControlPaperLib.Estimation.IntermittentKalmanFilter

/-! # Extended Kalman prediction and uniform covariance bounds

The predictor uses the measurement at time k to predict the state at k+1.
We work in the dual description of a covariance ellipsoid, so neither a
choice of coordinates for its square root nor a stochastic independence
argument is needed. Q and R are the positive design covariances. Actual
additive disturbances are bounded separately, including the noiseless case.

References:
* K. Reif, S. Günther, E. Yaz and R. Unbehauen, IEEE TAC 44 (1999), 714–728.
* K. Reif and R. Unbehauen, IEEE TSP 47 (1999), 2324–2328.
* J. J. Deyst and C. F. Price, IEEE TAC 13 (1968), 702–705.
-/

set_option autoImplicit false

namespace ControlPaperLib.Estimation.EKF

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

local notation "Mat" m:arg n:arg => Matrix (Fin m) (Fin n) ℝ
local notation "Vec" n:arg => EuclideanSpace ℝ (Fin n)
local notation:73 A:74 " *ₑ " x:73 => (Matrix.toLpLin 2 2 A) x

variable {n p : ℕ}

section Prediction

variable {A P Q X : Mat n n} {C : Mat p n} {R : Mat p p}

private theorem sandwich (D : Mat p n) (h : 0 ≤ P) : 0 ≤ D * P * Dᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (h.posSemidef.mul_mul_conjTranspose_same D).nonneg

private theorem sandwich_mono (D : Mat p n) (h : P ≤ X) :
    D * P * Dᵀ ≤ D * X * Dᵀ := by
  simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] using
    sandwich D (sub_nonneg.mpr h)

private theorem positive_of_lower {r : ℝ} (hr : 0 < r) (h : r • (1 : Mat n n) ≤ P) :
    P.PosDef := by
  simpa only [add_sub_cancel] using
    (PosDef.one.smul hr).add_posSemidef (Matrix.le_iff.mp h)

/-- Kalman gain in predictor convention. -/
def gain (A : Mat n n) (C : Mat p n) (R : Mat p p) (P : Mat n n) : Mat n p :=
  A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹

/-- Joseph form of the prediction covariance, valid even for singular priors. -/
theorem joseph (hP : 0 ≤ P) (hR : R.PosDef) :
    let K := gain A C R P
    riccatiStep A C Q R P = (A - K * C) * P * (A - K * C)ᵀ + Q + K * R * Kᵀ := by
  let K := gain A C R P
  have hs : (C * P * Cᵀ + R).PosDef :=
    PosDef.posSemidef_add (sandwich C hP).posSemidef hR
  have hk : K * (C * P * Cᵀ + R) = A * P * Cᵀ :=
    nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hs.det_pos.ne')
  have he := congrArg (fun D => D * Kᵀ) hk
  change A * P * Aᵀ + Q - K * C * P * Aᵀ =
    (A - K * C) * P * (A - K * C)ᵀ + Q + K * R * Kᵀ
  simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc] at he ⊢
  rw [← he]
  abel

private theorem joseph_bounds (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hx : X = riccatiStep A C Q R P) :
    let K := gain A C R P
    (A - K * C) * P * (A - K * C)ᵀ + Q ≤ X ∧ Q ≤ X ∧ K * R * Kᵀ ≤ X := by
  let K := gain A C R P
  have hf := sandwich (A - K * C) hP
  have hk := sandwich K hR.posSemidef.nonneg
  rw [hx, joseph hP hR]
  exact ⟨le_add_of_nonneg_right hk,
    (le_add_of_nonneg_left hf).trans (le_add_of_nonneg_right hk),
    le_add_of_nonneg_left (add_nonneg hf hQ)⟩

end Prediction

section Ellipsoids

variable {P X : Mat n n} {e : Vec n} {t m M : ℝ}

private theorem inner_mul (D : Mat p n) (x : Vec n) (y : Vec p) :
    ⟪D *ₑ x, y⟫ = ⟪x, Dᵀ *ₑ y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change y.ofLp ⬝ᵥ D *ᵥ x.ofLp = (Dᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  rw [dotProduct_mulVec, mulVec_transpose]

private theorem apply_mul {d : ℕ} (D : Mat p n) (B : Mat n d) (x : Vec d) :
    (D * B) *ₑ x = D *ₑ B *ₑ x := by
  rw [toLpLin_mul 2 2 2]
  rfl

private theorem quad_mono (h : P ≤ X) (z : Vec n) :
    ⟪P *ₑ z, z⟫ ≤ ⟪X *ₑ z, z⟫ := by
  have hq := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg z.ofLp
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hq
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact hq

private theorem quad_scalar (s : ℝ) (P : Mat n n) (z : Vec n) :
    ⟪(s • P) *ₑ z, z⟫ = s * ⟪P *ₑ z, z⟫ := by
  rw [map_smul, LinearMap.smul_apply, real_inner_smul_left]

private theorem quad_one (s : ℝ) (z : Vec n) :
    ⟪(s • (1 : Mat n n)) *ₑ z, z⟫ = s * ‖z‖ ^ 2 := by
  rw [quad_scalar, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- Membership in the covariance ellipsoid via its support function. -/
private def inside (P : Mat n n) (t : ℝ) (e : Vec n) : Prop :=
  ∀ z : Vec n, |⟪e, z⟫| ≤ t * Real.sqrt ⟪P *ₑ z, z⟫

private theorem inside_ball (hm : 0 < m) (hl : m ^ 2 • (1 : Mat n n) ≤ P)
    (e : Vec n) : inside P (‖e‖ / m) e := by
  intro z
  have h := Real.sqrt_le_sqrt (quad_mono hl z)
  rw [quad_one, ← mul_pow, Real.sqrt_sq (by positivity)] at h
  exact (abs_real_inner_le_norm e z).trans
    ((le_of_eq (by field_simp : ‖e‖ * ‖z‖ = ‖e‖ / m * (m * ‖z‖))).trans
      (mul_le_mul_of_nonneg_left h (by positivity)))

private theorem inside_norm (hM : 0 < M) (hu : P ≤ M ^ 2 • (1 : Mat n n))
    (ht : 0 ≤ t) (he : inside P t e) : ‖e‖ ≤ M * t := by
  by_cases hz : e = 0
  · rw [hz, norm_zero]
    positivity
  have h := (he e).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (quad_mono hu e)) ht)
  rw [quad_one, ← mul_pow, Real.sqrt_sq (by positivity), real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith only [h]

private theorem inside_map {s : ℝ} (D : Mat p n) {Y : Mat p p} (hs : 0 ≤ s)
    (hd : D * P * Dᵀ ≤ s ^ 2 • Y) (ht : 0 ≤ t) (he : inside P t e) :
    inside Y (s * t) (D *ₑ e) := by
  intro z
  have h := Real.sqrt_le_sqrt (quad_mono hd z)
  rw [quad_scalar, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs] at h
  have eq : ⟪(D * P * Dᵀ) *ₑ z, z⟫ = ⟪P *ₑ Dᵀ *ₑ z, Dᵀ *ₑ z⟫ := by
    rw [apply_mul, apply_mul, inner_mul]
  rw [eq] at h
  rw [inner_mul, mul_comm s t, mul_assoc]
  exact (he _).trans (mul_le_mul_of_nonneg_left h ht)

private theorem inside_add {s : ℝ} {d : Vec n} (he : inside P t e) (hd : inside P s d) :
    inside P (t + s) (e + d) := by
  intro z
  rw [inner_add_left, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (he z) (hd z))

end Ellipsoids

section LocalStability

variable {f : Vec n → Vec n} {h : Vec n → Vec p} {m M κ ε : ℝ}

/-- Nonlinear plant and predictor on one sample path. The observation
`h (x k) + v k` is substituted directly into the innovation. The matrices
are the derivatives at the estimate. The Taylor estimates apply to all
perturbations within radius ε of the estimate.
A common positive lower bound may be taken by minimizing the three bounds. -/
def IsPredictor (f : Vec n → Vec n) (h : Vec n → Vec p)
    (x xhat w : ℕ → Vec n) (v : ℕ → Vec p) (m M κ ε : ℝ) : Prop :=
  ∃ (A P Q : ℕ → Mat n n) (C : ℕ → Mat p n) (R : ℕ → Mat p p) (J : ℝ), ∀ k,
    x (k+1) = f (x k) + w k ∧
    xhat (k+1) = f (xhat k) +
      gain (A k) (C k) (R k) (P k) *ₑ (h (x k) + v k - h (xhat k)) ∧
    P (k+1) = riccatiStep (A k) (C k) (Q k) (R k) (P k) ∧
    m ^ 2 • (1 : Mat n n) ≤ P k ∧ P k ≤ M ^ 2 • (1 : Mat n n) ∧
    m ^ 2 • (1 : Mat n n) ≤ Q k ∧ m ^ 2 • (1 : Mat p p) ≤ R k ∧
    HasFDerivAt f (toEuclideanLin (A k)).toContinuousLinearMap (xhat k) ∧
    HasFDerivAt h (toEuclideanLin (C k)).toContinuousLinearMap (xhat k) ∧
    ‖A k‖ ≤ J ∧ ‖C k‖ ≤ J ∧
    ∀ d : Vec n, ‖d‖ ≤ ε →
      ‖f (xhat k + d) - f (xhat k) - A k *ₑ d‖ ≤ κ * ‖d‖ ^ 2 ∧
      ‖h (xhat k + d) - h (xhat k) - C k *ₑ d‖ ≤ κ * ‖d‖ ^ 2

private theorem linear_contraction {A P Q X : Mat n n} {C : Mat p n} {R : Mat p p}
    {s : ℝ} (hm : 0 < m) (hP : 0 ≤ P) (hQ : m ^ 2 • (1 : Mat n n) ≤ Q)
    (hR : m ^ 2 • (1 : Mat p p) ≤ R) (hu : X ≤ M ^ 2 • (1 : Mat n n))
    (hx : X = riccatiStep A C Q R P) (hs : s ≤ 1) (hs' : 0 ≤ s)
    (hg : (1 - s ^ 2) * M ^ 2 ≤ m ^ 2) :
    let K := gain A C R P
    (A - K * C) * P * (A - K * C)ᵀ ≤ s ^ 2 • X ∧
      K * R * Kᵀ ≤ (1 : ℝ) ^ 2 • X := by
  have hp := sq_pos_of_pos hm
  obtain ⟨hb, _, hk⟩ := joseph_bounds hP (positive_of_lower hp hQ).posSemidef.nonneg
    (positive_of_lower hp hR) hx
  have hq : (1 - s ^ 2) • X ≤ Q := by
    refine (smul_le_smul_of_nonneg_left hu (sub_nonneg.mpr (pow_le_one₀ hs' hs))).trans ?_
    rw [smul_smul]
    exact (smul_le_smul_of_nonneg_right hg PosSemidef.one.nonneg).trans hQ
  refine ⟨?_, by simpa using hk⟩
  rw [sub_smul, one_smul] at hq
  exact (le_sub_iff_add_le.mpr hb).trans (sub_le_comm.mp hq)

private theorem error_step {A P Q X : Mat n n} {C : Mat p n} {R : Mat p p}
    {s t η : ℝ} (hm : 0 < m) (hP : 0 ≤ P) (hQ : m ^ 2 • (1 : Mat n n) ≤ Q)
    (hR : m ^ 2 • (1 : Mat p p) ≤ R) (hl : m ^ 2 • (1 : Mat n n) ≤ X)
    (hu : X ≤ M ^ 2 • (1 : Mat n n)) (hx : X = riccatiStep A C Q R P)
    (hs : s ≤ 1) (hs' : 0 ≤ s) (hg : (1 - s ^ 2) * M ^ 2 ≤ m ^ 2)
    (ht : 0 ≤ t) {a b u : Vec n} {z : Vec p}
    (he : inside P t (a - b)) (hw : ‖u‖ ≤ η) (hv : ‖z‖ ≤ η)
    (hf : ‖f a - f b - A *ₑ (a - b)‖ ≤ κ * ‖a - b‖ ^ 2)
    (hh : ‖h a - h b - C *ₑ (a - b)‖ ≤ κ * ‖a - b‖ ^ 2) :
    inside X (s * t + 2 * (κ * ‖a - b‖ ^ 2 + η) / m)
      (f a + u - (f b + gain A C R P *ₑ (h a + z - h b))) := by
  let K := gain A C R P
  let d := f a - f b - A *ₑ (a - b) + u
  let c := -(h a - h b - C *ₑ (a - b) + z)
  have hd : ‖d‖ ≤ κ * ‖a - b‖ ^ 2 + η := (norm_add_le _ _).trans (add_le_add hf hw)
  have hc : ‖c‖ ≤ κ * ‖a - b‖ ^ 2 + η := by
    unfold c
    rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add hh hv)
  obtain ⟨hF, hK⟩ := linear_contraction hm hP hQ hR hu hx hs hs' hg
  have hi := inside_add (inside_map _ hs' hF ht he)
    (inside_add (inside_ball hm hl d)
      (inside_map _ zero_le_one hK (div_nonneg (norm_nonneg c) hm.le) (inside_ball hm hR c)))
  have eq : f a + u - (f b + K *ₑ (h a + z - h b)) =
      (A - K * C) *ₑ (a - b) + (d + K *ₑ c) := by
    simp only [d, c, map_neg, map_add, map_sub, LinearMap.sub_apply, apply_mul]
    abel
  rw [eq]
  intro y
  refine (hi y).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [one_mul, ← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hd, hc]) hm.le)

private theorem select_rate (hm : 0 < m) (hmM : m < M) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s ^ 2) * M ^ 2 ≤ m ^ 2 := by
  have hM := hm.trans hmM
  have ht : m ^ 2 / M ^ 2 < 1 :=
    (div_lt_one (by positivity)).mpr (by nlinarith)
  have hs := sub_pos.mpr ht
  refine ⟨Real.sqrt (1 - m ^ 2 / M ^ 2), Real.sqrt_pos.mpr hs,
    (Real.sqrt_lt hs.le zero_le_one).mpr ?_, ?_⟩
  · have hd : 0 < m ^ 2 / M ^ 2 := by positivity
    linarith
  · rw [Real.sq_sqrt hs.le, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]

-- The same scalar envelope both ensures the domain of Taylor's estimate
-- at the current time and bounds the ellipsoid radius at the next time.
private theorem local_envelope (hm : 0 < m) (hmM : m < M) (hκ : 0 ≤ κ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ δ B r : ℝ, 0 < δ ∧ 0 < B ∧ 0 < r ∧ r < 1 ∧
      ∀ d η : ℝ, 0 ≤ d → d ≤ δ → 0 ≤ η → η ≤ δ →
      ∀ k : ℕ, let t := r ^ k * (d / m) + B * η
        0 ≤ t ∧ M * t ≤ ε ∧
          s * t + 2 * (κ * (M * t) ^ 2 + η) / m ≤ r ^ (k+1) * (d / m) + B * η := by
  obtain ⟨r, hsr, hr⟩ := exists_between hs1
  have hr0 := hs.trans hsr
  have hM := hm.trans hmM
  let B := (2 / m) / (1 - r)
  have hB : 0 < B := div_pos (by positivity) (sub_pos.mpr hr)
  let L := min (ε / M) ((r - s) * m / (2 * κ * M ^ 2 + 1))
  have hL : 0 < L :=
    lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hsr) hm) (by positivity))
  let δ := min (L / 2 * m) (L / 2 / B)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, B, r, hδ, hB, hr0, hr, ?_⟩
  intro d η hd hdδ hη hηδ k
  let t := r ^ k * (d / m) + B * η
  have ht : 0 ≤ t := by unfold t; positivity
  have hsmall : t ≤ L := by
    have h1 := (mul_le_of_le_one_left (div_nonneg hd hm.le)
      (pow_le_one₀ (n := k) hr0.le hr.le)).trans
      ((div_le_iff₀ hm).mpr (hdδ.trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ hB).mp (hηδ.trans (min_le_right _ _))
    unfold t
    linarith only [h1, h2]
  have h1 := (le_div_iff₀ hM).mp (hsmall.trans (min_le_left _ _))
  refine ⟨ht, by rw [mul_comm]; exact h1, ?_⟩
  have h2 := (le_div_iff₀ (show 0 < 2 * κ * M ^ 2 + 1 by positivity)).mp
    (hsmall.trans (min_le_right _ _))
  have h3 : 2 * (κ * (M * t) ^ 2) / m ≤ (r - s) * t := by
    rw [div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right h2 ht, sq_nonneg t]
  have h4 : B * (1 - r) = 2 / m := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  calc
    _ = s * t + 2 * (κ * (M * t) ^ 2) / m + (2 / m) * η := by unfold t; ring
    _ ≤ s * t + (r - s) * t + (2 / m) * η := by gcongr
    _ = _ := by rw [← h4, pow_succ]; unfold t; ring

/-- Robust local estimate, uniform over paths. In particular, the trajectory
stays in the Taylor neighborhood for every admissible disturbance sequence. -/
theorem local_error_bound (f : Vec n → Vec n) (h : Vec n → Vec p)
    (hm : 0 < m) (hmM : m < M) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ δ B r : ℝ, 0 < δ ∧ 0 < B ∧ 0 < r ∧ r < 1 ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ δ →
      ∀ (x xhat w : ℕ → Vec n) (v : ℕ → Vec p),
      IsPredictor f h x xhat w v m M κ ε → ‖x 0 - xhat 0‖ ≤ δ →
      (∀ j, ‖w j‖ ≤ η ∧ ‖v j‖ ≤ η) →
      ∀ k, ‖x k - xhat k‖ ≤ ε ∧
        ‖x k - xhat k‖ ≤ M / m * r ^ k * ‖x 0 - xhat 0‖ + B * η := by
  have hM := hm.trans hmM
  obtain ⟨s, hs, hs1, hg⟩ := select_rate hm hmM
  obtain ⟨δ, B, r, hδ, hB, hr, hr1, env⟩ := local_envelope hm hmM hκ hε hs hs1
  refine ⟨δ, M * B, r, hδ, mul_pos hM hB, hr, hr1, ?_⟩
  rintro η hη hηδ x xhat w v ⟨A, P, Q, C, R, _, path⟩ hinit hw
  let t := fun k : ℕ => r ^ k * (‖x 0 - xhat 0‖ / m) + B * η
  have ht := env _ _ (norm_nonneg _) hinit hη hηδ
  have hin (k : ℕ) : inside (P k) (t k) (x k - xhat k) := by
    induction k with
    | zero =>
      intro y
      refine (inside_ball hm (path 0).2.2.2.1 _ y).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      simp only [t, pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hB.le hη)
    | succ k ih =>
      obtain ⟨hx, hxhat, hp, hl, hu, hq, hr', _, _, _, _, hlin⟩ := path k
      obtain ⟨_, _, _, hl', hu', _⟩ := path (k+1)
      have he := inside_norm hM hu (ht k).1 ih
      have hfg := hlin _ (he.trans (ht k).2.1)
      rw [add_sub_cancel] at hfg
      rw [hx, hxhat]
      have hi := error_step hm (positive_of_lower (sq_pos_of_pos hm) hl).posSemidef.nonneg
        hq hr' hl' hu' hp hs1.le hs.le hg (ht k).1 ih (hw k).1 (hw k).2 hfg.1 hfg.2
      intro y
      refine (hi y).trans (mul_le_mul_of_nonneg_right (le_trans ?_ (ht k).2.2)
        (Real.sqrt_nonneg _))
      gcongr
  intro k
  have he := inside_norm hM (path k).2.2.2.2.1 (ht k).1 (hin k)
  refine ⟨he.trans (ht k).2.1, he.trans (le_of_eq ?_)⟩
  ring

/-- Reif–Unbehauen local exponential convergence with zero actual noises.
The rate, multiplier and radius precede the quantifiers over trajectories. -/
theorem deterministic_exponential_convergence (f : Vec n → Vec n) (h : Vec n → Vec p)
    (hm : 0 < m) (hmM : m < M) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ (x xhat : ℕ → Vec n), IsPredictor f h x xhat 0 0 m M κ ε →
      ‖x 0 - xhat 0‖ ≤ δ →
      (∀ k, ‖x k - xhat k‖ ≤ C * r ^ k * ‖x 0 - xhat 0‖) ∧
      Filter.Tendsto (fun k => x k - xhat k) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, B, r, hδ, _, hr, hr1, he⟩ := local_error_bound f h hm hmM hκ hε
  refine ⟨δ, M / m, r, hδ, div_pos (hm.trans hmM) hm, hr, hr1, ?_⟩
  intro x xhat hpath hinit
  have bound (k : ℕ) : ‖x k - xhat k‖ ≤ M / m * r ^ k * ‖x 0 - xhat 0‖ := by
    simpa using (he 0 le_rfl hδ.le x xhat 0 0 hpath hinit (by simp) k).2
  refine ⟨bound, squeeze_zero_norm' (Filter.Eventually.of_forall bound) ?_⟩
  simpa only [mul_zero, zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (M / m)).mul_const
      ‖x 0 - xhat 0‖

/-- Reif–Günther–Yaz–Unbehauen mean-square estimate for almost surely
bounded disturbances. The additive term is proportional to the squared
noise amplitude. The estimate also proves integrability at each time,
so it never uses a default value for a divergent integral. -/
theorem stochastic_mean_square_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Vec n → Vec n) (h : Vec n → Vec p)
    (hm : 0 < m) (hmM : m < M) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ∃ δ a b ρ : ℝ, 0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ δ →
      ∀ (x xhat w : Ω → ℕ → Vec n) (v : Ω → ℕ → Vec p),
      (∀ j, AEStronglyMeasurable (fun ω => x ω j - xhat ω j) μ) →
      (∀ᵐ ω ∂μ, IsPredictor f h (x ω) (xhat ω) (w ω) (v ω) m M κ ε ∧
        ‖x ω 0 - xhat ω 0‖ ≤ δ ∧ (∀ j, ‖w ω j‖ ≤ η ∧ ‖v ω j‖ ≤ η)) →
      ∀ k, Integrable (fun ω => ‖x ω k - xhat ω k‖ ^ 2) μ ∧
        (∫ ω, ‖x ω k - xhat ω k‖ ^ 2 ∂μ) ≤
          a * ρ ^ k * (∫ ω, ‖x ω 0 - xhat ω 0‖ ^ 2 ∂μ) + b * η ^ 2 := by
  have hM := hm.trans hmM
  obtain ⟨δ, B, r, hδ, hB, hr, hr1, he⟩ := local_error_bound f h hm hmM hκ hε
  refine ⟨δ, 2 * (M / m) ^ 2, 2 * B ^ 2, r ^ 2, hδ, by positivity, by positivity,
    by positivity, by nlinarith, ?_⟩
  intro η hη hηδ x xhat w v hmeas ha k
  have hi (j : ℕ) : Integrable (fun ω => ‖x ω j - xhat ω j‖ ^ 2) μ := by
    refine Integrable.of_bound ((hmeas j).norm.pow 2) (ε ^ 2) ?_
    filter_upwards [ha] with ω hω
    have hle := (he η hη hηδ _ _ _ _ hω.1 hω.2.1 hω.2.2 j).1
    change ‖‖x ω j - xhat ω j‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).mpr hle
  let a := 2 * (M / m) ^ 2 * (r ^ 2) ^ k
  let b := 2 * B ^ 2 * η ^ 2
  have hi' := (hi 0).const_mul a
  have hb : Integrable (fun _ : Ω => b) μ := integrable_const _
  refine ⟨hi k, (integral_mono_ae (hi k) (hi'.add hb) ?_).trans (le_of_eq ?_)⟩
  · filter_upwards [ha] with ω hω
    have hle := (he η hη hηδ _ _ _ _ hω.1 hω.2.1 hω.2.2 k).2
    apply le_trans ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hle)).mpr hle)
    change _ ≤ 2 * (M / m) ^ 2 * (r ^ 2) ^ k * ‖x ω 0 - xhat ω 0‖ ^ 2 + 2 * B ^ 2 * η ^ 2
    rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
    linarith only [sq_nonneg (M / m * r ^ k * ‖x ω 0 - xhat ω 0‖ - B * η)]
  · change (∫ ω, a * ‖x ω 0 - xhat ω 0‖ ^ 2 + b ∂μ) = _
    rw [integral_add hi' hb, integral_const_mul, integral_const, probReal_univ, one_smul]

end LocalStability

section TimeVarying

/-- Forward transition from time t through j prediction steps. -/
def transition (A : ℕ → Mat n n) (t : ℕ) : ℕ → Mat n n
  | 0 => 1
  | j + 1 => A (t+j) * transition A t j

/-- Sum of the squared observation maps from the start of the window.
Uniform upper and lower noise bounds allow the unweighted convention. -/
def observationGramian (A : ℕ → Mat n n) (C : ℕ → Mat p n) (t : ℕ) : ℕ → Mat n n
  | 0 => 0
  | j + 1 =>
    let H := C (t+j) * transition A t j
    observationGramian A C t j + Hᵀ * H

/-- Reachability Gramian at the end of a window with process covariance Q.
Individual process covariances may be singular. -/
def processGramian (A Q : ℕ → Mat n n) (t : ℕ) : ℕ → Mat n n
  | 0 => 0
  | j + 1 => A (t+j) * processGramian A Q t j * (A (t+j))ᵀ + Q (t+j)

/-- Bound on the norm of a process Gramian for coefficient norms at most M. -/
def processBound (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => M ^ 2 * processBound M j + M

/-- Upper bound on the loss of information from comparing the open-loop
process Gramian to the optimal covariance, with R bounded below by r I. -/
def comparisonFactor (M r : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => 2 * comparisonFactor M r j + 2 * (M ^ 2 * processBound M j / r) + 1

/-- Accumulated noise cost of backward substitution. The arguments d and z
bound the norms of the terminal projection and reconstruction multiplier. -/
def projectionCost (M z : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, d =>
    let l := z * M ^ j * M
    projectionCost M z j (d * M + l * M) + d ^ 2 * M + l ^ 2 * M

variable {A P Q : ℕ → Mat n n} {C : ℕ → Mat p n} {R : ℕ → Mat p p}
  {M r α β : ℝ} {N : ℕ}

private theorem norm_trans (D : Mat p n) : ‖Dᵀ‖ = ‖D‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private theorem norm_id : ‖(1 : Mat n n)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (1 : Mat n n)
  rw [conjTranspose_one, Matrix.one_mul] at h
  nlinarith only [h]

private theorem norm_product {d : ℕ} {D : Mat p n} {B : Mat n d} {a b : ℝ}
    (hd : ‖D‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖D * B‖ ≤ a * b :=
  (l2_opNorm_mul D B).trans (mul_le_mul hd hb (norm_nonneg _) ((norm_nonneg _).trans hd))

private theorem norm_sandwich {D : Mat p n} {B : Mat n n} {a b : ℝ}
    (hd : ‖D‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖D * B * Dᵀ‖ ≤ a ^ 2 * b := by
  have ht : ‖Dᵀ‖ ≤ a := (norm_trans D).trans_le hd
  exact (norm_product (norm_product hd hb) ht).trans (le_of_eq (by ring))

private theorem matrix_upper {D : Mat n n} {a : ℝ} (hD : 0 ≤ D) (hd : ‖D‖ ≤ a) :
    D ≤ a • (1 : Mat n n) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl _ => exact le_of_eq (Subsingleton.elim _ _)
  | inr _ =>
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hD)).mpr
      fun z hz => (Real.le_norm_self z).trans ((spectrum.norm_le_norm_of_mem hz).trans hd)

private theorem inverse_bound {D : Mat n n} (ha : 0 < α) (hd : α • (1 : Mat n n) ≤ D) :
    ‖D⁻¹‖ ≤ 1 / α := by
  have hinv := mul_nonsing_inv D (isUnit_iff_ne_zero.mpr (positive_of_lower ha hd).det_pos.ne')
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := D⁻¹ *ₑ x
  change ‖y‖ ≤ _
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    positivity
  have he : D *ₑ y = x := by
    change D *ₑ D⁻¹ *ₑ x = x
    rw [← apply_mul, hinv, toLpLin_one, LinearMap.id_apply]
  have h := (quad_mono hd y).trans
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [quad_one, he] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  rw [one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ ha]
  linarith only [h]

private theorem transition_bound (hA : ∀ k, ‖A k‖ ≤ M) (t j : ℕ) :
    ‖transition A t j‖ ≤ M ^ j := by
  induction j with
  | zero => rw [transition, pow_zero]; exact norm_id
  | succ j ih =>
    rw [transition, pow_succ']
    exact norm_product (hA _) ih

private theorem process_spec (hA : ∀ k, ‖A k‖ ≤ M) (hQ : ∀ k, 0 ≤ Q k)
    (hQ' : ∀ k, ‖Q k‖ ≤ M) (t j : ℕ) :
    0 ≤ processGramian A Q t j ∧ ‖processGramian A Q t j‖ ≤ processBound M j := by
  induction j with
  | zero => simp [processGramian, processBound]
  | succ j ih =>
    rw [processGramian, processBound]
    exact ⟨add_nonneg (sandwich _ ih.1) (hQ _),
      (norm_add_le _ _).trans (add_le_add (norm_sandwich (hA _) ih.2) (hQ' _))⟩

private theorem factor_pos (hM : 0 ≤ M) (hr : 0 < r) (j : ℕ) :
    0 < comparisonFactor M r j := by
  have hg (i : ℕ) : 0 ≤ processBound M i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [processBound]; positivity
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    have h := hg j
    rw [comparisonFactor]
    positivity

private theorem cost_pos (hM : 0 ≤ M) (z : ℝ) (j : ℕ) (d : ℝ) :
    0 < projectionCost M z j d := by
  induction j generalizing d with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [projectionCost]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (ih _) (by positivity)) (by positivity)

private theorem sandwich_add (D E : Mat n n) {G : Mat n n} (h : 0 ≤ G) :
    (D + E) * G * (D + E)ᵀ ≤
      (2 : ℝ) • (D * G * Dᵀ) + (2 : ℝ) • (E * G * Eᵀ) := by
  rw [← sub_nonneg]
  convert sandwich (D - E) h using 1
  simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub]
  module

-- Compare the two terms of A = (A - KC) + KC with the two corresponding
-- terms of the Joseph identity. No lower bound on Q enters this argument.
private theorem comparison_step {D G S T X : Mat n n} {H : Mat p n} {V : Mat p p}
    {d b : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hV : V.PosDef)
    (hx : X = riccatiStep D H T V S) (hg : 0 ≤ G)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hgs : G ≤ d • S) (hh : H * G * Hᵀ ≤ b • V) :
    D * G * Dᵀ + T ≤ (2 * d + 2 * b + 1) • X := by
  let K := gain D H V S
  let F := D - K * H
  obtain ⟨hf, ht, hk⟩ := joseph_bounds hS hT hV hx
  have h1 : F * G * Fᵀ ≤ d • X := by
    refine (sandwich_mono F hgs).trans ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact smul_le_smul_of_nonneg_left ((le_add_of_nonneg_right hT).trans hf) hd
  have h2 : K * H * G * (K * H)ᵀ ≤ b • X := by
    have h := sandwich_mono K hh
    rw [Matrix.mul_smul, Matrix.smul_mul] at h
    rw [transpose_mul]
    simpa only [Matrix.mul_assoc] using
      h.trans (smul_le_smul_of_nonneg_left hk hb)
  have hu := sandwich_add F (K * H) hg
  rw [show F + K * H = D from sub_add_cancel _ _] at hu
  rw [add_smul, add_smul, one_smul, mul_smul, mul_smul]
  exact add_le_add (hu.trans (add_le_add
    (smul_le_smul_of_nonneg_left h1 (by norm_num))
    (smul_le_smul_of_nonneg_left h2 (by norm_num)))) ht

private theorem compare_process (hA : ∀ k, ‖A k‖ ≤ M) (hC : ∀ k, ‖C k‖ ≤ M)
    (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, ‖Q k‖ ≤ M)
    (hr : 0 < r) (hR : ∀ k, r • (1 : Mat p p) ≤ R k)
    (hP : ∀ k, 0 ≤ P k)
    (hstep : ∀ k, P (k+1) = riccatiStep (A k) (C k) (Q k) (R k) (P k))
    (t j : ℕ) :
    processGramian A Q t j ≤ comparisonFactor M r j • P (t+j) := by
  have hM := (norm_nonneg _).trans (hA 0)
  induction j with
  | zero => simpa [processGramian, comparisonFactor] using hP t
  | succ j ih =>
    obtain ⟨hg, hgb⟩ := process_spec hA hQ hQ' t j
    have hb := (norm_nonneg _).trans hgb
    rw [processGramian, comparisonFactor, ← Nat.add_assoc]
    refine comparison_step (hP _) (hQ _) (positive_of_lower hr (hR _)) (hstep _) hg
      (factor_pos hM hr j).le (by positivity) ih ?_
    refine (matrix_upper (sandwich _ hg) (norm_sandwich (hC _) hgb)).trans ?_
    refine le_trans ?_ (smul_le_smul_of_nonneg_left (hR _) (by positivity))
    rw [smul_smul, div_mul_cancel₀ _ hr.ne']

-- A projection of the optimal covariance costs no more than any
-- measurement correction of that projection. Use the one-step,
-- certain-arrival instance of the library's gain comparison.
private theorem projected_step {D S T : Mat n n} {H : Mat p n} {V : Mat p p}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hV : V.PosDef) (E : Mat n n) (L : Mat n p) :
    E * riccatiStep D H T V S * Eᵀ ≤
      (E * D + L * H) * S * (E * D + L * H)ᵀ + E * T * Eᵀ + L * V * Lᵀ := by
  simpa [expectedCov, add_assoc] using
    expectedCov_gain_bound (A := D) (C := H) hS hT hV
      (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) E L 0

-- Keep the projection D free in the induction. Substitution of the last
-- observation changes D but leaves Z fixed. At the full window choose
-- Z = Φ O⁻¹, which makes the coefficient of the unknown prior vanish.
private theorem project_window (hA : ∀ k, ‖A k‖ ≤ M) (hC : ∀ k, ‖C k‖ ≤ M)
    (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, ‖Q k‖ ≤ M)
    (hR : ∀ k, (R k).PosDef) (hR' : ∀ k, ‖R k‖ ≤ M)
    (hP : ∀ k, 0 ≤ P k)
    (hstep : ∀ k, P (k+1) = riccatiStep (A k) (C k) (Q k) (R k) (P k))
    (t j : ℕ) {Z D : Mat n n} {z d : ℝ} (hz : ‖Z‖ ≤ z) (hd : ‖D‖ ≤ d) :
    let E := D * transition A t j - Z * observationGramian A C t j
    D * P (t+j) * Dᵀ ≤ E * P t * Eᵀ + projectionCost M z j d • (1 : Mat n n) := by
  induction j generalizing D d with
  | zero =>
    simp only [transition, observationGramian, Nat.add_zero, Matrix.mul_one,
      Matrix.mul_zero, sub_zero, projectionCost, one_smul]
    exact le_add_of_nonneg_right PosSemidef.one.nonneg
  | succ j ih =>
    let L := -(Z * (transition A t j)ᵀ * (C (t+j))ᵀ)
    let B := D * A (t+j) + L * C (t+j)
    let l := z * M ^ j * M
    have hl : ‖L‖ ≤ l := by
      unfold L
      rw [norm_neg]
      exact norm_product (norm_product hz
        ((norm_trans _).trans_le (transition_bound hA t j))) ((norm_trans _).trans_le (hC _))
    have hb : ‖B‖ ≤ d * M + l * M :=
      (norm_add_le _ _).trans (add_le_add (norm_product hd (hA _)) (norm_product hl (hC _)))
    have hprior : B * transition A t j - Z * observationGramian A C t j =
        D * transition A t (j+1) - Z * observationGramian A C t (j+1) := by
      simp only [transition, observationGramian, B, L, transpose_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    have hu := ih hb
    dsimp only at hu ⊢
    rw [hprior] at hu
    have hq := matrix_upper (sandwich D (hQ (t+j))) (norm_sandwich hd (hQ' _))
    have hr := matrix_upper (sandwich L (hR (t+j)).posSemidef.nonneg)
      (norm_sandwich hl (hR' _))
    rw [← Nat.add_assoc, hstep, projectionCost, add_smul, add_smul, ← add_assoc, ← add_assoc]
    exact (projected_step (hS := hP _) (hT := hQ _) (hV := hR _) D L).trans
      (add_le_add (add_le_add hu hq) hr)

private theorem window_upper (hA : ∀ k, ‖A k‖ ≤ M) (hC : ∀ k, ‖C k‖ ≤ M)
    (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, ‖Q k‖ ≤ M)
    (hR : ∀ k, (R k).PosDef) (hR' : ∀ k, ‖R k‖ ≤ M)
    (hP : ∀ k, 0 ≤ P k)
    (hstep : ∀ k, P (k+1) = riccatiStep (A k) (C k) (Q k) (R k) (P k))
    (t : ℕ) (ha : 0 < α) (ho : α • (1 : Mat n n) ≤ observationGramian A C t N) :
    P (t+N) ≤ projectionCost M (M ^ N / α) N 1 • (1 : Mat n n) := by
  let O := observationGramian A C t N
  let Z := transition A t N * O⁻¹
  have hz : ‖Z‖ ≤ M ^ N / α := by
    simpa only [div_eq_mul_inv, one_mul] using
      norm_product (transition_bound hA t N) (inverse_bound ha ho)
  have he : Z * observationGramian A C t N = transition A t N :=
    nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (positive_of_lower ha ho).det_pos.ne')
  have hu := project_window hA hC hQ hQ' hR hR' hP hstep t N hz norm_id
  simpa only [Matrix.one_mul, transpose_one, Matrix.mul_one, he, sub_self, Matrix.zero_mul,
    zero_add] using hu

/-- Uniform Deyst–Price type bounds for the time-varying predictor.
For bounded coefficients, uniform complete observability and controllability
are expressed by the two positive Gramian lower bounds on every N-step
window. The upper Gramian bounds follow from the coefficient bounds.
No inverse of the transition, rank condition on an individual measurement,
or positive definite process noise at each step is required. Both constants
are independent of the (arbitrary positive semidefinite) initial covariance. -/
theorem riccati_covariance_bounds
    (hA : ∀ k, ‖A k‖ ≤ M) (hC : ∀ k, ‖C k‖ ≤ M)
    (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, ‖Q k‖ ≤ M)
    (hr : 0 < r) (hR : ∀ k, r • (1 : Mat p p) ≤ R k) (hR' : ∀ k, ‖R k‖ ≤ M)
    (ha : 0 < α) (ho : ∀ t, α • (1 : Mat n n) ≤ observationGramian A C t N)
    (hb : 0 < β) (hc : ∀ t, β • (1 : Mat n n) ≤ processGramian A Q t N)
    (hinit : 0 ≤ P 0)
    (hstep : ∀ k, P (k+1) = riccatiStep (A k) (C k) (Q k) (R k) (P k)) :
    let lo := β / comparisonFactor M r N
    let hi := projectionCost M (M ^ N / α) N 1
    0 < lo ∧ 0 < hi ∧ ∀ k ≥ N, lo • (1 : Mat n n) ≤ P k ∧ P k ≤ hi • (1 : Mat n n) := by
  have hM := (norm_nonneg _).trans (hA 0)
  have hpd (k : ℕ) := positive_of_lower hr (hR k)
  have hp (k : ℕ) : 0 ≤ P k := by
    induction k with
    | zero => exact hinit
    | succ k ih =>
      rw [hstep]
      exact riccatiStep_nonneg ih (hQ _) (hpd _)
  have hd := factor_pos hM hr N
  refine ⟨div_pos hb hd, cost_pos hM _ _ _, ?_⟩
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm N t]
  refine ⟨?_, window_upper hA hC hQ hQ' hpd hR' hp hstep t ha (ho t)⟩
  have h := (hc t).trans (compare_process hA hC hQ hQ' hr hR hp hstep t N)
  have hl := smul_le_smul_of_nonneg_left h (inv_pos.mpr hd).le
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, ← div_eq_inv_mul] at hl

-- For the initial incomplete windows we need excitation in each output
-- direction of [A, Q^(1/2)]. This holds, for example, for nonsingular A
-- or positive definite Q on that finite prefix.
private theorem prefix_lower {D S T X : Mat n n} {H : Mat p n} {V : Mat p p}
    {s u : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hS : s • (1 : Mat n n) ≤ S)
    (hT : 0 ≤ T) (hH : ‖H‖ ≤ M) (hr : 0 < r) (hV : r • (1 : Mat p p) ≤ V)
    (hu : u • (1 : Mat n n) ≤ D * Dᵀ + T) (hx : X = riccatiStep D H T V S) :
    (s * (u / (3 + 2 * (M ^ 2 / r)))) • (1 : Mat n n) ≤ X := by
  have hI : (0 : Mat n n) ≤ 1 := PosSemidef.one.nonneg
  have hg := smul_nonneg hs.le hI
  have hsmall : s • (1 : Mat n n) ≤ 1 := by
    simpa using smul_le_smul_of_nonneg_right hs1 hI
  have hh : H * (s • (1 : Mat n n)) * Hᵀ ≤ (M ^ 2 / r) • V := by
    refine (sandwich_mono H hsmall).trans ?_
    have h := matrix_upper (sandwich H hI) (norm_sandwich hH norm_id)
    rw [mul_one (M ^ 2)] at h
    refine h.trans (le_trans ?_ (smul_le_smul_of_nonneg_left hV (by positivity)))
    rw [smul_smul, div_mul_cancel₀ _ hr.ne']
  have hcomp := comparison_step (hg.trans hS) hT (positive_of_lower hr hV) hx hg
    (d := 1) zero_le_one (by positivity) (by simpa using hS) hh
  have hlu : (s * u) • (1 : Mat n n) ≤ (3 + 2 * (M ^ 2 / r)) • X := by
    rw [← smul_smul]
    refine (smul_le_smul_of_nonneg_left hu hs.le).trans ?_
    rw [smul_add]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      show (2 : ℝ) * 1 + 2 * (M ^ 2 / r) + 1 = 3 + 2 * (M ^ 2 / r) by ring] at hcomp
    exact (add_le_add le_rfl (show s • T ≤ T by
      simpa using smul_le_smul_of_nonneg_right hs1 hT)).trans hcomp
  have hd : 0 < 3 + 2 * (M ^ 2 / r) := by positivity
  have h := smul_le_smul_of_nonneg_left hlu (inv_pos.mpr hd).le
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul,
    ← div_eq_inv_mul, mul_div_assoc] at h
  exact h

private theorem prefix_upper {D S T : Mat n n} {H : Mat p n} {V : Mat p p}
    {b : ℝ} (hb : M ≤ b) (hS : 0 ≤ S) (hs : S ≤ b • (1 : Mat n n))
    (hT : 0 ≤ T) (ht : ‖T‖ ≤ M) (hD : ‖D‖ ≤ M) (hV : V.PosDef) :
    riccatiStep D H T V S ≤ (b * (1 + M ^ 2)) • (1 : Mat n n) := by
  have hb0 := (norm_nonneg _).trans (ht.trans hb)
  have hi := matrix_upper (sandwich D PosSemidef.one.nonneg) (norm_sandwich hD norm_id)
  rw [mul_one (M ^ 2)] at hi
  refine (riccatiStep_le_openLoopStep hS hV).trans ?_
  rw [openLoopStep, mul_add, mul_one, add_smul, add_comm (b • (1 : Mat n n))]
  refine add_le_add ((sandwich_mono D hs).trans ?_)
    ((matrix_upper hT ht).trans (smul_le_smul_of_nonneg_right hb PosSemidef.one.nonneg))
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_smul]
  exact smul_le_smul_of_nonneg_left hi hb0

/-- Bounds from time zero. In addition to bounds on P₀, assume a common
positive lower bound for A Aᵀ + Q on the initial incomplete windows.
This is necessary in general in the sense that a common null direction of
Aᵀ and Q would make the very next prediction singular even for P₀ > 0.
The constants u and M may always be decreased to at most one and increased
to at least one respectively. -/
theorem riccati_covariance_bounds_from_start {u : ℝ}
    (hM : 1 ≤ M) (hA : ∀ k, ‖A k‖ ≤ M) (hC : ∀ k, ‖C k‖ ≤ M)
    (hQ : ∀ k, 0 ≤ Q k) (hQ' : ∀ k, ‖Q k‖ ≤ M)
    (hr : 0 < r) (hR : ∀ k, r • (1 : Mat p p) ≤ R k) (hR' : ∀ k, ‖R k‖ ≤ M)
    (ha : 0 < α) (ho : ∀ t, α • (1 : Mat n n) ≤ observationGramian A C t N)
    (hb : 0 < β) (hc : ∀ t, β • (1 : Mat n n) ≤ processGramian A Q t N)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hl : u • (1 : Mat n n) ≤ P 0) (hh : P 0 ≤ M • (1 : Mat n n))
    (he : ∀ k < N, u • (1 : Mat n n) ≤ A k * (A k)ᵀ + Q k)
    (hstep : ∀ k, P (k+1) = riccatiStep (A k) (C k) (Q k) (R k) (P k)) :
    let lo := min (β / comparisonFactor M r N) (u * (u / (3 + 2 * (M ^ 2 / r))) ^ N)
    let hi := max (projectionCost M (M ^ N / α) N 1) (M * (1 + M ^ 2) ^ N)
    0 < lo ∧ 0 < hi ∧ ∀ k, lo • (1 : Mat n n) ≤ P k ∧ P k ≤ hi • (1 : Mat n n) := by
  have hM0 := zero_lt_one.trans_le hM
  have hi : (0 : Mat n n) ≤ 1 := PosSemidef.one.nonneg
  have hp := (smul_nonneg hu.le hi).trans hl
  obtain ⟨hlow, hhigh, hwindow⟩ :=
    riccati_covariance_bounds hA hC hQ hQ' hr hR hR' ha ho hb hc hp hstep
  let a := u / (3 + 2 * (M ^ 2 / r))
  have ha0 : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := by
    have hnn : 0 ≤ M ^ 2 / r := by positivity
    exact (div_le_one (by positivity)).mpr (by linarith only [hu1, hnn])
  have hb1 : 1 ≤ 1 + M ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hpre (k : ℕ) (hk : k ≤ N) :
      (u * a ^ k) • (1 : Mat n n) ≤ P k ∧ P k ≤ (M * (1 + M ^ 2) ^ k) • (1 : Mat n n) := by
    induction k with
    | zero => simpa using And.intro hl hh
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
      have hs : 0 < u * a ^ k := by positivity
      have hs1 := (mul_le_of_le_one_right hu.le (pow_le_one₀ ha0.le ha1 (n := k))).trans hu1
      have hb' := le_mul_of_one_le_right hM0.le (one_le_pow₀ (n := k) hb1)
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      refine ⟨prefix_lower hs hs1 h1 (hQ _) (hC _) hr (hR _) (he k hk) (hstep k), ?_⟩
      rw [hstep]
      exact prefix_upper hb' ((smul_nonneg hs.le hi).trans h1) h2 (hQ _) (hQ' _) (hA _)
        (positive_of_lower hr (hR _))
  refine ⟨lt_min hlow (by positivity), hhigh.trans_le (le_max_left _ _), ?_⟩
  intro k
  rcases le_total N k with hk | hk
  · exact ⟨(smul_le_smul_of_nonneg_right (min_le_left _ _) hi).trans (hwindow k hk).1,
      (hwindow k hk).2.trans (smul_le_smul_of_nonneg_right (le_max_left _ _) hi)⟩
  obtain ⟨h1, h2⟩ := hpre k hk
  refine ⟨(smul_le_smul_of_nonneg_right ((min_le_right _ _).trans ?_) hi).trans h1,
    h2.trans (smul_le_smul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hi)⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0.le ha1 hk) hu.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 hk) hM0.le

end TimeVarying

end

end ControlPaperLib.Estimation.EKF
