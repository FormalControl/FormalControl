import ControlPaperLib.Estimation.ObserversAndSeparation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Tactic.Module

/-! # Kalman prediction with intermittent observations

Following Sinopoli et al., "Kalman Filtering With Intermittent Observations"
(IEEE TAC 49, 2004, 1453–1464), the filter knows which packets arrived. The
expectation branches on the first independent Bernoulli trial, so it uses the
full distribution of the covariance, including for nonlinear observation steps.
All inequalities between matrices are in the Loewner order.
-/

set_option autoImplicit false

namespace ControlPaperLib.Estimation

open Matrix ControlPaperLib.Foundations Filter Set
open scoped MatrixOrder Matrix.Norms.L2Operator

noncomputable section

local notation "Mat" d:arg => Matrix (Fin d) (Fin d) ℝ

variable {n p : ℕ}

section Steps

variable (A : Mat n) (C : Matrix (Fin p) (Fin n) ℝ) (Q : Mat n) (R : Mat p)

/-- Prediction without a measurement. -/
def openLoopStep (P : Mat n) : Mat n := A * P * Aᵀ + Q

/-- Optimal prediction after a measurement. The innovation covariance is
invertible on the positive semidefinite cone when the sensor noise is positive definite. -/
def riccatiStep (P : Mat n) : Mat n :=
  A * P * Aᵀ + Q - A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹ * C * P * Aᵀ

/-- Prediction along a specified sequence of packet indicators. -/
def covariancePath (P : Mat n) (γ : ℕ → Bool) : ℕ → Mat n
  | 0 => P
  | k + 1 =>
    let X := covariancePath P γ k
    if γ k then riccatiStep A C Q R X else openLoopStep A Q X

/-- Exact finite Bernoulli expectation. Each leaf has the product of its
arrival and loss probabilities as weight. -/
def expectedCov (lam : ℝ) (P : Mat n) : ℕ → Mat n
  | 0 => P
  | k + 1 =>
    (1 - lam) • expectedCov lam (openLoopStep A Q P) k +
      lam • expectedCov lam (riccatiStep A C Q R P) k

variable {A C Q R} {P X : Mat n} {lam : ℝ}

private theorem sand_nonneg {m : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (h : 0 ≤ P) :
    0 ≤ D * P * Dᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (h.posSemidef.mul_mul_conjTranspose_same D).nonneg

private theorem sand_mono {m : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (h : P ≤ X) :
    D * P * Dᵀ ≤ D * X * Dᵀ := by
  simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] using sand_nonneg D (sub_nonneg.mpr h)

private def gain (A : Mat n) (C : Matrix (Fin p) (Fin n) ℝ) (R : Mat p) (P : Mat n) :=
  A * P * Cᵀ * (C * P * Cᵀ + R)⁻¹

private theorem completion (D : Mat n) (L : Matrix (Fin n) (Fin p) ℝ)
    (hP : 0 ≤ P) (hR : R.PosDef) :
    D * riccatiStep A C Q R P * Dᵀ +
        (L + D * gain A C R P) * (C * P * Cᵀ + R) * (L + D * gain A C R P)ᵀ =
      (D * A + L * C) * P * (D * A + L * C)ᵀ + D * Q * Dᵀ + L * R * Lᵀ := by
  let S := C * P * Cᵀ + R
  let T := gain A C R P
  have hs : S.PosDef := PosDef.posSemidef_add (sand_nonneg C hP).posSemidef hR
  have ht : T * S = A * P * Cᵀ :=
    nonsing_inv_mul_cancel_right S _ (isUnit_iff_ne_zero.mpr hs.det_pos.ne')
  have hp : Pᵀ = P := by simpa using hP.posSemidef.isHermitian.eq
  have hs' : Sᵀ = S := by simpa using hs.isHermitian.eq
  have ht' : S * Tᵀ = C * P * Aᵀ := by
    simpa only [transpose_mul, transpose_transpose, hp, hs', Matrix.mul_assoc]
      using congrArg Matrix.transpose ht
  change D * (A * P * Aᵀ + Q - T * C * P * Aᵀ) * Dᵀ +
    (L + D * T) * S * (L + D * T)ᵀ = _
  rw [transpose_add, transpose_mul D T, Matrix.mul_add, Matrix.mul_assoc _ S,
    Matrix.mul_assoc (L + D * T) S, ← Matrix.mul_assoc S, ht']
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_assoc D T, ht]
  simp only [S, transpose_add, transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private theorem observed_le (D : Mat n) (L : Matrix (Fin n) (Fin p) ℝ)
    (hP : 0 ≤ P) (hR : R.PosDef) :
    D * riccatiStep A C Q R P * Dᵀ ≤
      (D * A + L * C) * P * (D * A + L * C)ᵀ + D * Q * Dᵀ + L * R * Lᵀ := by
  rw [← completion D L hP hR]
  exact le_add_of_nonneg_right (sand_nonneg _ (add_nonneg (sand_nonneg C hP) hR.posSemidef.nonneg))

private theorem optimal (hP : 0 ≤ P) (hR : R.PosDef) :
    let L := -gain A C R P
    riccatiStep A C Q R P = (A + L * C) * P * (A + L * C)ᵀ + Q + L * R * Lᵀ := by
  simpa using completion (A := A) (C := C) (Q := Q) 1 (-gain A C R P) hP hR

private theorem open_nonneg (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ openLoopStep A Q P :=
  add_nonneg (sand_nonneg A hP) hQ

theorem riccatiStep_nonneg (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef) :
    0 ≤ riccatiStep A C Q R P := by
  rw [optimal hP hR]
  exact add_nonneg (add_nonneg (sand_nonneg _ hP) hQ) (sand_nonneg _ hR.posSemidef.nonneg)

theorem riccatiStep_le_openLoopStep (hP : 0 ≤ P) (hR : R.PosDef) :
    riccatiStep A C Q R P ≤ openLoopStep A Q P := by
  simpa [openLoopStep] using observed_le (A := A) (C := C) (Q := Q) 1 (0 : Matrix (Fin n) (Fin p) ℝ) hP hR

theorem riccatiStep_mono (hP : 0 ≤ P) (hPX : P ≤ X) (hR : R.PosDef) :
    riccatiStep A C Q R P ≤ riccatiStep A C Q R X := by
  let L := -gain A C R X
  rw [optimal (hP.trans hPX) hR]
  have h : riccatiStep A C Q R P ≤ (A + L * C) * P * (A + L * C)ᵀ + Q + L * R * Lᵀ := by
    simpa using observed_le (A := A) (C := C) (Q := Q) 1 L hP hR
  exact h.trans (add_le_add (add_le_add (sand_mono _ hPX) le_rfl) le_rfl)

/-- Every packet history preserves the covariance cone. -/
theorem covariancePath_nonneg (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef)
    (γ : ℕ → Bool) (k : ℕ) : 0 ≤ covariancePath A C Q R P γ k := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [covariancePath]
    split
    · exact riccatiStep_nonneg ih hQ hR
    · exact open_nonneg ih hQ

/-- Pathwise comparison for any coupling in which each packet received by the
second filter is also received by the first. -/
theorem covariancePath_order (hP : 0 ≤ P) (hPX : P ≤ X) (hQ : 0 ≤ Q) (hR : R.PosDef)
    {γ δ : ℕ → Bool} (h : ∀ j, δ j = true → γ j = true) (k : ℕ) :
    covariancePath A C Q R P γ k ≤ covariancePath A C Q R X δ k := by
  induction k with
  | zero => exact hPX
  | succ k ih =>
    have hn := covariancePath_nonneg (A := A) (C := C) hP hQ hR γ k
    rw [covariancePath, covariancePath]
    by_cases hd : δ k = true
    · rw [ite_eq_left hd, ite_eq_left (h k hd)]
      exact riccatiStep_mono hn ih hR
    · rw [ite_eq_right hd]
      have ho : openLoopStep A Q (covariancePath A C Q R P γ k) ≤
          openLoopStep A Q (covariancePath A C Q R X δ k) := add_le_add_left (sand_mono A ih) Q
      split
      · exact (riccatiStep_le_openLoopStep hn hR).trans ho
      · exact ho

theorem expectedCov_nonneg (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Icc (0 : ℝ) 1) (k : ℕ) : 0 ≤ expectedCov A C Q R lam P k := by
  induction k generalizing P with
  | zero => exact hP
  | succ k ih =>
    rw [expectedCov]
    exact add_nonneg (smul_nonneg (sub_nonneg.mpr hl.2) (ih (open_nonneg hP hQ)))
      (smul_nonneg hl.1 (ih (riccatiStep_nonneg hP hQ hR)))

private theorem mix_mono {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hb : b ≤ 1)
    {U V W Z : Mat n} (hu : U ≤ W) (hv : V ≤ Z) (hz : Z ≤ W) :
    (1 - b) • U + b • V ≤ (1 - a) • W + a • Z := by
  refine (add_le_add (smul_le_smul_of_nonneg_left hu (sub_nonneg.mpr hb))
    (smul_le_smul_of_nonneg_left hv (ha.1.trans hab))).trans ?_
  rw [← sub_nonneg, show (1 - a) • W + a • Z - ((1 - b) • W + b • Z) =
    (b - a) • (W - Z) by module]
  exact smul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hz)

/-- Ordered coupling. The common loss and arrival masses are `1 - b` and
`a`. The remaining mass `b - a` pairs an arrival with a loss. -/
theorem expectedCov_order {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hb : b ≤ 1)
    (hQ : 0 ≤ Q) (hR : R.PosDef) (hP : 0 ≤ P) (hPX : P ≤ X) (k : ℕ) :
    expectedCov A C Q R b P k ≤ expectedCov A C Q R a X k := by
  induction k generalizing P X b with
  | zero => exact hPX
  | succ k ih =>
    rw [expectedCov, expectedCov]
    exact mix_mono ha hab hb
      (ih hab hb (open_nonneg hP hQ) (add_le_add_left (sand_mono _ hPX) _))
      (ih hab hb (riccatiStep_nonneg hP hQ hR) (riccatiStep_mono hP hPX hR))
      (ih le_rfl ha.2 (riccatiStep_nonneg (hP.trans hPX) hQ hR)
        (riccatiStep_le_openLoopStep (hP.trans hPX) hR))

private theorem path_shift (γ : ℕ → Bool) (k : ℕ) :
    covariancePath A C Q R P γ (k + 1) =
      covariancePath A C Q R
        (if γ 0 then riccatiStep A C Q R P else openLoopStep A Q P) (fun j => γ (j + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [covariancePath, ih]
    rfl

/-- Expansion over all `2^k` histories. The extension by losses beyond the
horizon is unused by the recursion. -/
theorem expectedCov_eq_path_sum (k : ℕ) :
    expectedCov A C Q R lam P k =
      ∑ γ : Fin k → Bool, (∏ i, if γ i then lam else 1 - lam) •
        covariancePath A C Q R P (fun j => if h : j < k then γ ⟨j, h⟩ else false) k := by
  induction k generalizing P with
  | zero => simp [expectedCov, covariancePath]
  | succ k ih =>
    have shift (b : Bool) (γ : Fin k → Bool) :
        (fun j : ℕ => if h : j + 1 < k + 1 then
          Fin.cons (α := fun _ => Bool) b γ ⟨j + 1, h⟩ else false) =
          fun j => if h : j < k then γ ⟨j, h⟩ else false := by
      funext j
      by_cases hj : j < k
      · rw [dite_eq_left (Nat.succ_lt_succ hj), dite_eq_left hj]
        exact Fin.cons_succ (α := fun _ => Bool) b γ ⟨j, hj⟩
      · simp [hj]
    have head (b : Bool) (γ : Fin k → Bool) :
        Fin.cons (α := fun _ => Bool) b γ ⟨0, Nat.zero_lt_succ k⟩ = b := rfl
    rw [expectedCov, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      path_shift, shift, head, Nat.zero_lt_succ, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      Finset.smul_sum, mul_smul]

end Steps

/-- Spectral norm after scalar extension to the complex Euclidean space. -/
def covarianceNorm (P : Mat n) : ℝ := ‖P.map Complex.ofRealHom‖

/-- Radius of the entire complex spectrum, including nonreal modes. -/
def transitionRadius (A : Mat n) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal

/-- Uniformity is in time. The bound may depend on the initial covariance. -/
def CovarianceBounded (A : Mat n) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Mat n) (R : Mat p) (lam : ℝ) : Prop :=
  ∀ P : Mat n, 0 ≤ P → ∃ b : ℝ, ∀ k, covarianceNorm (expectedCov A C Q R lam P k) ≤ b

/-- The infimum is taken within the physical interval of arrival probabilities. -/
def criticalProbability (A : Mat n) (C : Matrix (Fin p) (Fin n) ℝ) (Q : Mat n) (R : Mat p) :=
  sInf {l ∈ Icc (0 : ℝ) 1 | CovarianceBounded A C Q R l}

variable {A Q P X : Mat n} {C : Matrix (Fin p) (Fin n) ℝ} {R : Mat p} {lam : ℝ}

private theorem complex_transpose (P : Mat n) :
    Pᵀ.map Complex.ofRealHom = star (P.map Complex.ofRealHom) := by
  ext i j
  simp

private theorem complex_nonneg (h : 0 ≤ P) : 0 ≤ P.map Complex.ofRealHom := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [Matrix.map_mul, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    complex_transpose]
  exact star_mul_self_nonneg _

private theorem cov_mono (hP : 0 ≤ P) (h : P ≤ X) : covarianceNorm P ≤ covarianceNorm X := by
  apply CStarAlgebra.norm_le_norm_of_le_of_nonneg _ (complex_nonneg hP)
  simpa only [Matrix.map_sub _ (map_sub Complex.ofRealHom), sub_nonneg]
    using complex_nonneg (sub_nonneg.mpr h)

private theorem cov_add (P X : Mat n) :
    covarianceNorm (P + X) ≤ covarianceNorm P + covarianceNorm X := by
  unfold covarianceNorm
  rw [Matrix.map_add _ (map_add Complex.ofRealHom)]
  exact norm_add_le _ _

private theorem cov_smul {r : ℝ} (hr : 0 ≤ r) (P : Mat n) :
    covarianceNorm (r • P) = r * covarianceNorm P := by
  have h : (r • P).map Complex.ofRealHom = r • P.map Complex.ofRealHom := by
    ext i j
    simp [Complex.real_smul]
  rw [covarianceNorm, h, norm_smul, Real.norm_of_nonneg hr]
  rfl

private theorem cov_sand (D P : Mat n) :
    covarianceNorm (D * P * Dᵀ) ≤ covarianceNorm D ^ 2 * covarianceNorm P := by
  unfold covarianceNorm
  rw [Matrix.map_mul, Matrix.map_mul, complex_transpose]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  rw [norm_star]
  exact le_of_eq (by ring)

private theorem cov_ge_zero (P : Mat n) : 0 ≤ covarianceNorm P := norm_nonneg _

private theorem sandwich_mix (D U V : Mat n) (l : ℝ) :
    D * ((1 - l) • U + l • V) * Dᵀ =
      (1 - l) • (D * U * Dᵀ) + l • (D * V * Dᵀ) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- An arbitrary linear estimate for a projection of the state bounds the
optimal prediction. With `D = 1` this gives the fixed observer gain comparison. -/
theorem expectedCov_gain_bound (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Icc (0 : ℝ) 1) (D : Mat n) (L : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    let E := expectedCov A C Q R lam P
    D * E (k + 1) * Dᵀ ≤
      (1 - lam) • (D * A * E k * (D * A)ᵀ) +
      lam • ((D * A + L * C) * E k * (D * A + L * C)ᵀ) +
      (D * Q * Dᵀ + lam • (L * R * Lᵀ)) := by
  induction k generalizing P with
  | zero =>
    dsimp only [expectedCov]
    rw [sandwich_mix]
    refine (add_le_add_right (smul_le_smul_of_nonneg_left
      (observed_le (A := A) (C := C) (Q := Q) D L hP hR) hl.1) _).trans ?_
    simp only [openLoopStep, Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
    exact le_of_eq (by module)
  | succ k ih =>
    dsimp only
    rw [expectedCov, sandwich_mix]
    conv_rhs => rw [expectedCov]
    refine (add_le_add
      (smul_le_smul_of_nonneg_left (ih (open_nonneg hP hQ)) (sub_nonneg.mpr hl.2))
      (smul_le_smul_of_nonneg_left (ih (riccatiStep_nonneg hP hQ hR)) hl.1)).trans ?_
    rw [sandwich_mix, sandwich_mix]
    exact le_of_eq (by module)

section Observability

-- The coefficient of the past maximum is proportional to the loss probability.
-- This permits back substitution along a finite observability identity.
private def projectedBound (A : Mat n) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Mat n) (R : Mat p) (D : Mat n) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ P : Mat n, 0 ≤ P → ∃ d : ℝ, 0 ≤ d ∧
    ∀ l ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, ∀ M : ℝ, 0 ≤ M →
      (∀ j < k, covarianceNorm (expectedCov A C Q R l P j) ≤ M) →
      covarianceNorm (D * expectedCov A C Q R l P k * Dᵀ) ≤ (1 - l) * b * M + d

private theorem projected_step (hQ : 0 ≤ Q) (hR : R.PosDef)
    (D : Mat n) (L : Matrix (Fin n) (Fin p) ℝ)
    (h : projectedBound A C Q R (D * A + L * C)) : projectedBound A C Q R D := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨covarianceNorm (D * A) ^ 2 + b, by positivity, fun P hP => ?_⟩
  obtain ⟨d, hd, h⟩ := h P hP
  let d₀ := covarianceNorm (D * P * Dᵀ)
  let d₁ := covarianceNorm (D * Q * Dᵀ)
  let d₂ := covarianceNorm (L * R * Lᵀ)
  have h₀ : 0 ≤ d₀ := cov_ge_zero _
  have h₁ : 0 ≤ d₁ := cov_ge_zero _
  have h₂ : 0 ≤ d₂ := cov_ge_zero _
  refine ⟨d₀ + d + d₁ + d₂, by positivity, fun l hl k M hM hpast => ?_⟩
  have hml := sub_nonneg.mpr hl.2
  cases k with
  | zero =>
    change d₀ ≤ _
    exact le_add_of_nonneg_of_le (by positivity) (by linarith only [hd, h₁, h₂])
  | succ k =>
    have he := expectedCov_gain_bound (A := A) (C := C) hP hQ hR hl D L k
    have hn := expectedCov_nonneg (A := A) (C := C) hP hQ hR hl (k + 1)
    refine (cov_mono (sand_nonneg D hn) he).trans ((cov_add _ _).trans
      ((add_le_add (cov_add _ _) (cov_add _ _)).trans ?_))
    rw [cov_smul hml, cov_smul hl.1, cov_smul hl.1]
    have ho := (cov_sand (D * A) _).trans (mul_le_mul_of_nonneg_left
      (hpast k (Nat.lt_succ_self k)) (sq_nonneg _))
    have hc := h l hl k M hM (fun j hj => hpast j (Nat.lt_succ_of_lt hj))
    have hlc := (mul_le_of_le_one_left (cov_ge_zero _) hl.2).trans hc
    have hlr := mul_le_of_le_one_left h₂ hl.2
    dsimp [d₁, d₂] at *
    linarith only [h₀, mul_le_mul_of_nonneg_left ho hml, hlc, hlr]

private theorem projected_of_identity (hQ : 0 ≤ Q) (hR : R.PosDef)
    (L : ℕ → Matrix (Fin n) (Fin p) ℝ) (N : ℕ) (D : Mat n)
    (hid : D * A ^ N + ∑ i ∈ Finset.range N, L i * (C * A ^ i) = 0) :
    projectedBound A C Q R D := by
  induction N generalizing D with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at hid
    subst D
    refine ⟨0, le_rfl, fun _ _ => ⟨0, le_rfl, fun _ _ _ _ _ _ => ?_⟩⟩
    simp [covarianceNorm]
  | succ N ih =>
    apply projected_step hQ hR D (L N)
    apply ih
    rw [pow_succ', Finset.sum_range_succ] at hid
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc, add_comm (L N * _)]
    exact hid

private theorem gramian_pd {N : ℕ}
    (ho : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < N, C *ᵥ (A ^ i *ᵥ v) ≠ 0) :
    (observabilityGramian A C N).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, observabilityGramian_transpose]
  · intro x hx
    simpa only [star_trivial] using
      (observabilityGramian_posDef_iff_observable A C N).mp ho x hx

/-- A full-rank finite observation stack eliminates the initial condition.
This gives boundedness on a nontrivial left neighborhood of full arrival
without assuming that a stabilizing observer gain has been supplied. -/
theorem bounded_near_full_arrival (hQ : 0 ≤ Q) (hR : R.PosDef) {N : ℕ}
    (ho : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < N, C *ᵥ (A ^ i *ᵥ v) ≠ 0) :
    ∃ s ∈ Ico (0 : ℝ) 1, ∀ l ∈ Icc s 1, CovarianceBounded A C Q R l := by
  let G := observabilityGramian A C N
  let L := fun i : ℕ => -(A ^ N * G⁻¹) * (C * A ^ i)ᵀ
  have hG : G.PosDef := gramian_pd ho
  have hid : (1 : Mat n) * A ^ N + ∑ i ∈ Finset.range N, L i * (C * A ^ i) = 0 := by
    simp only [L, Matrix.one_mul, Matrix.mul_assoc, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Matrix.neg_mul]
    change A ^ N + -(A ^ N * (G⁻¹ * G)) = 0
    rw [nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.mul_one, add_neg_cancel]
  obtain ⟨b, hb, hp⟩ := projected_of_identity hQ hR L N 1 hid
  let s := 1 - 1 / (b + 1)
  have hb' : 0 < b + 1 := by positivity
  have hs : s ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff₀ hb').mpr (by linarith)), sub_lt_self _ (by positivity)⟩
  refine ⟨s, hs, fun l hl P hP => ?_⟩
  obtain ⟨d, hd, h⟩ := hp P hP
  have hl' : l ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hl.1, hl.2⟩
  have hlt : (1 - l) * b < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left hl.1 1) hb) ?_
    rw [show 1 - s = 1 / (b + 1) by dsimp [s]; ring, div_mul_eq_mul_div]
    exact (div_lt_iff₀ hb').mpr (by linarith)
  let M := d / (1 - (1 - l) * b)
  have hm : 0 ≤ M := div_nonneg hd (sub_nonneg.mpr hlt.le)
  refine ⟨M, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hstep := h l hl' k M hm ih
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one] at hstep
    have hM : M * (1 - (1 - l) * b) = d := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    linarith only [hstep, hM]

end Observability

section Divergence

-- Retain the contribution of every history beginning with N consecutive losses.
private theorem loss_prefix (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Icc (0 : ℝ) 1) (N k : ℕ) :
    (1 - lam) ^ N • expectedCov A C Q R lam ((openLoopStep A Q)^[N] P) k ≤
      expectedCov A C Q R lam P (k + N) := by
  induction N generalizing P with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_smul, Nat.add_succ]
    conv_rhs => rw [expectedCov]
    exact le_add_of_le_of_nonneg
      (smul_le_smul_of_nonneg_left (ih (open_nonneg hP hQ)) (sub_nonneg.mpr hl.2))
      (smul_nonneg hl.1 (expectedCov_nonneg (riccatiStep_nonneg hP hQ hR) hQ hR hl _))

private theorem scaled_sand {t : ℝ} (D : Mat n) (h : P ≤ t • X) :
    D * P * Dᵀ ≤ t • (D * X * Dᵀ) := by
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using sand_mono D h

private theorem scaled_noise {t : ℝ} (ht : 1 ≤ t) (hQ : 0 ≤ Q) : Q ≤ t • Q := by
  simpa only [one_smul] using smul_le_smul_of_nonneg_right ht hQ

private theorem scaled_expected {t : ℝ} (ht : 1 ≤ t) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (h : P ≤ t • X) (hQ : 0 ≤ Q) (hR : R.PosDef) (hl : lam ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    expectedCov A C Q R lam P k ≤ t • expectedCov A C Q R lam X k := by
  induction k generalizing P X with
  | zero => exact h
  | succ k ih =>
    have ho : openLoopStep A Q P ≤ t • openLoopStep A Q X := by
      unfold openLoopStep
      rw [smul_add]
      exact add_le_add (scaled_sand A h) (scaled_noise ht hQ)
    have hr : riccatiStep A C Q R P ≤ t • riccatiStep A C Q R X := by
      let L := -gain A C R X
      have hp : riccatiStep A C Q R P ≤ (A + L * C) * P * (A + L * C)ᵀ + Q + L * R * Lᵀ := by
        simpa using observed_le (A := A) (C := C) (Q := Q) 1 L hP hR
      rw [optimal hX hR, smul_add, smul_add]
      exact hp.trans (add_le_add (add_le_add (scaled_sand _ h) (scaled_noise ht hQ))
        (scaled_noise ht (sand_nonneg _ hR.posSemidef.nonneg)))
    rw [expectedCov, expectedCov, smul_add, smul_comm t (1 - lam), smul_comm t lam]
    exact add_le_add
      (smul_le_smul_of_nonneg_left (ih (open_nonneg hP hQ) (open_nonneg hX hQ) ho)
        (sub_nonneg.mpr hl.2))
      (smul_le_smul_of_nonneg_left (ih (riccatiStep_nonneg hP hQ hR)
        (riccatiStep_nonneg hX hQ hR) hr) hl.1)

private theorem dominated_by_pd (hP : 0 ≤ P) (hX : X.PosDef) :
    ∃ t : ℝ, 1 ≤ t ∧ P ≤ t • X := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl hempty => exact ⟨1, le_rfl, le_of_eq (Subsingleton.elim _ _)⟩
  | inr hne =>
    obtain ⟨ε, he, heX⟩ := (CFC.exists_pos_algebraMap_le_iff X
      (.of_nonneg hX.posSemidef.nonneg)).mpr (fun _ hx => hX.isStrictlyPositive.spectrum_pos hx)
    have hp : P ≤ algebraMap ℝ (Mat n) ‖P‖ :=
      (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hP)).mpr
        fun z hz => (Real.le_norm_self z).trans (spectrum.norm_le_norm_of_mem hz)
    rw [Algebra.algebraMap_eq_smul_one] at hp heX
    let t := max 1 (‖P‖ / ε)
    have ht : 1 ≤ t := le_max_left _ _
    refine ⟨t, ht, hp.trans ?_⟩
    refine le_trans ?_ (smul_le_smul_of_nonneg_left heX (zero_le_one.trans ht))
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right ((div_le_iff₀ he).mp (le_max_right _ _))
      PosSemidef.one.nonneg

private theorem gramian_from_losses (hQ : 0 ≤ Q) (N : ℕ) :
    (openLoopStep A Q)^[N] 0 = controllabilityGramian A (CFC.sqrt Q) N := by
  have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
    simpa using (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  induction N with
  | zero => simp [controllabilityGramian]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, openLoopStep]
    have h := discrete_gramian_stein_identity A (CFC.sqrt Q) N
    rw [hs, CFC.sqrt_mul_sqrt_self Q hQ] at h
    rw [sub_eq_sub_iff_add_eq_add.mp h]
    simp only [controllabilityGramian, Finset.sum_range_succ, add_comm]

private theorem zero_time_mono (hQ : 0 ≤ Q) (hR : R.PosDef) (hl : lam ∈ Icc (0 : ℝ) 1) :
    Monotone (fun k => covarianceNorm (expectedCov A C Q R lam 0 k)) := by
  apply monotone_nat_of_le_succ
  intro k
  apply cov_mono (expectedCov_nonneg le_rfl hQ hR hl k)
  rw [expectedCov]
  have ho := expectedCov_order (A := A) (C := C) hl le_rfl hl.2 hQ hR le_rfl
    (open_nonneg (A := A) le_rfl hQ) k
  have hr := expectedCov_order (A := A) (C := C) hl le_rfl hl.2 hQ hR le_rfl
    (riccatiStep_nonneg (A := A) (C := C) le_rfl hQ hR) k
  refine le_trans (le_of_eq ?_) (add_le_add
    (smul_le_smul_of_nonneg_left ho (sub_nonneg.mpr hl.2)) (smul_le_smul_of_nonneg_left hr hl.1))
  rw [← add_smul, sub_add_cancel, one_smul]

private theorem divergence_from_zero (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Ico (0 : ℝ) 1) {N : ℕ}
    (hc : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < N, (CFC.sqrt Q)ᵀ *ᵥ (Aᵀ ^ i *ᵥ v) ≠ 0)
    (hu : ¬ CovarianceBounded A C Q R lam) :
    Tendsto (fun k => covarianceNorm (expectedCov A C Q R lam 0 k)) atTop atTop := by
  have hl' : lam ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.le⟩
  have hg : ((openLoopStep A Q)^[N] 0).PosDef := by
    rw [gramian_from_losses hQ, ← transpose_transpose A, ← transpose_transpose (CFC.sqrt Q),
      ← observabilityGramian_eq_dual_controllabilityGramian]
    exact gramian_pd hc
  apply (zero_time_mono hQ hR hl').tendsto_atTop_atTop
  intro b
  by_contra! hb
  apply hu
  intro P hP
  obtain ⟨t, ht, h⟩ := dominated_by_pd hP hg
  have ht' := zero_le_one.trans ht
  have hpow := pow_pos (sub_pos.mpr hl.2) N
  refine ⟨t * (b / (1 - lam) ^ N), fun k => ?_⟩
  have hG := hg.posSemidef.nonneg
  have hp := cov_mono (expectedCov_nonneg hP hQ hR hl' k)
    (scaled_expected (A := A) (C := C) ht hP hG h hQ hR hl' k)
  have hgk := cov_mono (smul_nonneg hpow.le (expectedCov_nonneg hG hQ hR hl' k))
    (loss_prefix (A := A) (C := C) le_rfl hQ hR hl' N k)
  rw [cov_smul ht'] at hp
  rw [cov_smul hpow.le, mul_comm] at hgk
  exact hp.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hpow).mpr
    (hgk.trans (hb (k + N)).le)) ht')

end Divergence

private theorem critical_le (hl : lam ∈ Icc (0 : ℝ) 1) (hb : CovarianceBounded A C Q R lam) :
    criticalProbability A C Q R ≤ lam :=
  csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨hl, hb⟩

private theorem bounded_of_higher_rate (hQ : 0 ≤ Q) (hR : R.PosDef)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hb : b ≤ 1)
    (h : CovarianceBounded A C Q R a) : CovarianceBounded A C Q R b := by
  intro P hP
  obtain ⟨B, hB⟩ := h P hP
  exact ⟨B, fun k => (cov_mono (expectedCov_nonneg hP hQ hR ⟨ha.1.trans hab, hb⟩ k)
    (expectedCov_order ha hab hb hQ hR hP le_rfl k)).trans (hB k)⟩

/-- Critical arrival probability. Finite-horizon controllability of the process
noise and observability are expressed by absence of invisible directions.
Below the critical probability even the zero initial covariance diverges,
and hence so does every positive semidefinite initial covariance. -/
theorem criticalProbability_phase_transition (hQ : 0 ≤ Q) (hR : R.PosDef) {N T : ℕ}
    (hc : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < T, (CFC.sqrt Q)ᵀ *ᵥ (Aᵀ ^ i *ᵥ v) ≠ 0)
    (ho : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < N, C *ᵥ (A ^ i *ᵥ v) ≠ 0) :
    criticalProbability A C Q R ∈ Ico (0 : ℝ) 1 ∧ CovarianceBounded A C Q R 1 ∧
    (∀ l ∈ Icc (0 : ℝ) 1, criticalProbability A C Q R < l → CovarianceBounded A C Q R l) ∧
    ∀ l ∈ Icc (0 : ℝ) 1, l < criticalProbability A C Q R → ∀ P : Mat n, 0 ≤ P →
      Tendsto (fun k => covarianceNorm (expectedCov A C Q R l P k)) atTop atTop := by
  obtain ⟨s, hs, hb⟩ := bounded_near_full_arrival hQ hR ho
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hbs := hb s ⟨le_rfl, hs.2.le⟩
  have ne : {l ∈ Icc (0 : ℝ) 1 | CovarianceBounded A C Q R l}.Nonempty :=
    ⟨s, hs', hbs⟩
  have hlt := (critical_le hs' hbs).trans_lt hs.2
  refine ⟨⟨le_csInf ne fun _ h => h.1.1, hlt⟩, hb 1 ⟨hs.2.le, le_rfl⟩, ?_, ?_⟩
  · intro l hl he
    obtain ⟨a, ha, hal⟩ := exists_lt_of_csInf_lt ne he
    exact bounded_of_higher_rate hQ hR ha.1 hal.le hl.2 ha.2
  · intro l hl he P hP
    have hu : ¬ CovarianceBounded A C Q R l := fun h => he.not_ge (critical_le hl h)
    exact tendsto_atTop_mono (fun k => cov_mono (expectedCov_nonneg le_rfl hQ hR hl k)
      (expectedCov_order hl le_rfl hl.2 hQ hR le_rfl hP k))
      (divergence_from_zero hQ hR ⟨hl.1, he.trans hlt⟩ hc hu)

section Spectrum

/-- The all-loss path alone gives this lower bound for every horizon. -/
theorem expectedCov_open_lower (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (1 - lam) ^ k • (A ^ k * P * (A ^ k)ᵀ) ≤ expectedCov A C Q R lam P k := by
  have h : A ^ k * P * (A ^ k)ᵀ ≤ (openLoopStep A Q)^[k] P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', openLoopStep, pow_succ', transpose_mul]
      apply le_add_of_le_of_nonneg _ hQ
      simpa only [Matrix.mul_assoc] using sand_mono A ih
  have hp := loss_prefix (A := A) (C := C) hP hQ hR hl k 0
  rw [Nat.zero_add, expectedCov] at hp
  exact (smul_le_smul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hl.2) k)).trans hp

private theorem spectral_power (A : Mat n) {k : ℕ} (hk : k ≠ 0) :
    (transitionRadius A ^ 2) ^ k ≤ covarianceNorm (A ^ k * (A ^ k)ᵀ) := by
  rw [transitionRadius, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _), covarianceNorm,
    Matrix.map_mul, complex_transpose, CStarRing.norm_self_mul_star, Matrix.map_pow,
    ← pow_mul, Nat.mul_comm, pow_mul, sq]
  exact mul_self_le_mul_self (pow_nonneg (gelfandRadius_nonneg _) k)
    (gelfandRadius_pow_le_norm_pow _ hk)

/-- Exponential lower bound for the identity initial covariance. The spectral
norm sees every mode of the complexification, without a real-eigenvalue assumption. -/
theorem expectedCov_exponential_lower (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : k ≠ 0) :
    ((1 - lam) * transitionRadius A ^ 2) ^ k ≤
      covarianceNorm (expectedCov A C Q R lam 1 k) := by
  have hp := expectedCov_open_lower (A := A) (C := C) PosSemidef.one.nonneg hQ hR hl k
  have ht := pow_nonneg (sub_nonneg.mpr hl.2) k
  have hn := cov_mono (smul_nonneg ht (sand_nonneg _ PosSemidef.one.nonneg)) hp
  rw [cov_smul ht, Matrix.mul_one] at hn
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (spectral_power A hk) ht).trans hn

theorem expectedCov_exponential_divergence (hQ : 0 ≤ Q) (hR : R.PosDef)
    (hl : lam ∈ Icc (0 : ℝ) 1) (hg : 1 < (1 - lam) * transitionRadius A ^ 2) :
    Tendsto (fun k => covarianceNorm (expectedCov A C Q R lam 1 k)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hg)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact expectedCov_exponential_lower hQ hR hl hk.ne'

private theorem critical_lower_of_bounded {x : ℝ}
    (hne : ∃ l ∈ Icc (0 : ℝ) 1, CovarianceBounded A C Q R l)
    (h : ∀ l ∈ Icc (0 : ℝ) 1, CovarianceBounded A C Q R l → x ≤ l) :
    x ≤ criticalProbability A C Q R :=
  le_csInf hne fun l hl => h l hl.1 hl.2

/-- Universal spectral obstruction in a form also valid at radius zero. -/
theorem criticalProbability_spectral_inequality (hQ : 0 ≤ Q) (hR : R.PosDef) {N : ℕ}
    (ho : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < N, C *ᵥ (A ^ i *ᵥ v) ≠ 0) :
    (1 - criticalProbability A C Q R) * transitionRadius A ^ 2 ≤ 1 := by
  obtain ⟨s, hs, hb⟩ := bounded_near_full_arrival hQ hR ho
  have ne : {l ∈ Icc (0 : ℝ) 1 | CovarianceBounded A C Q R l}.Nonempty :=
    ⟨s, ⟨hs.1, hs.2.le⟩, hb s ⟨le_rfl, hs.2.le⟩⟩
  by_cases hz : transitionRadius A = 0
  · simp [hz]
  have hr := sq_pos_of_ne_zero hz
  rw [← le_div_iff₀ hr, sub_le_comm]
  apply critical_lower_of_bounded ne
  intro l hl h
  rw [sub_le_comm, le_div_iff₀ hr]
  by_contra! hg
  obtain ⟨B, hB⟩ := h 1 PosSemidef.one.nonneg
  obtain ⟨k, hk⟩ := ((expectedCov_exponential_divergence (C := C) hQ hR hl hg).eventually
    (eventually_gt_atTop B)).exists
  exact (hB k).not_gt hk

/-- The nonzero-radius form of the universal lower bound. -/
theorem criticalProbability_lower_bound (hQ : 0 ≤ Q) (hR : R.PosDef) {N : ℕ}
    (ho : ∀ v : Fin n → ℝ, v ≠ 0 → ∃ i < N, C *ᵥ (A ^ i *ᵥ v) ≠ 0)
    (hr : transitionRadius A ≠ 0) :
    1 - 1 / transitionRadius A ^ 2 ≤ criticalProbability A C Q R := by
  rw [sub_le_comm, le_div_iff₀ (sq_pos_of_ne_zero hr)]
  exact criticalProbability_spectral_inequality hQ hR ho

end Spectrum

section Scalar

/-- The scalar system is the one-dimensional instance of the matrix model. -/
def scalarMatrix (a : ℝ) : Mat 1 := a • (1 : Mat 1)

variable {a c q r : ℝ} {Y : Mat 1}

private theorem scalar_pos (hq : 0 < q) : (scalarMatrix q).PosDef := by
  rw [scalarMatrix, smul_one_eq_diagonal, posDef_diagonal_iff]
  exact fun _ => hq

private theorem scalar_norm (hY : 0 ≤ Y) : covarianceNorm Y = Y 0 0 := by
  have he : Y = Y 0 0 • (1 : Mat 1) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  conv_lhs => rw [he, cov_smul hY.posSemidef.diag_nonneg]
  simp [covarianceNorm, Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)]

private theorem entry_mono {U V : Mat 1} (h : U ≤ V) : U 0 0 ≤ V 0 0 :=
  sub_nonneg.mp (show 0 ≤ (V - U) 0 0 from (Matrix.le_iff.mp h).diag_nonneg)

private theorem scalar_open (Y : Mat 1) :
    openLoopStep (scalarMatrix a) (scalarMatrix q) Y 0 0 = a ^ 2 * Y 0 0 + q := by
  simp [openLoopStep, scalarMatrix]
  ring

/-- The gain `-a/c` cancels the state completely on an arrival. -/
theorem scalar_riccati_bounds (hc : c ≠ 0) (hr : 0 < r) (hY : 0 ≤ Y) :
    let Z := riccatiStep (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) Y
    q ≤ Z 0 0 ∧ Z 0 0 ≤ a ^ 2 * r / c ^ 2 + q := by
  let A := scalarMatrix a
  let C := scalarMatrix c
  let Q := scalarMatrix q
  let R := scalarMatrix r
  let L := scalarMatrix (-a / c)
  have hR := scalar_pos hr
  have low : Q ≤ riccatiStep A C Q R Y := by
    rw [optimal hY hR]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sand_nonneg _ hY))
      (sand_nonneg _ hR.posSemidef.nonneg)
  have high : riccatiStep A C Q R Y ≤ (A + L * C) * Y * (A + L * C)ᵀ + Q + L * R * Lᵀ := by
    simpa using observed_le (A := A) (C := C) (Q := Q) 1 L hY hR
  have cancel : A + L * C = 0 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [A, L, C, scalarMatrix]
    rw [mul_comm c, div_mul_cancel₀ _ hc, add_neg_cancel]
  have noise : (L * R * Lᵀ) 0 0 = a ^ 2 * r / c ^ 2 := by
    simp [L, R, scalarMatrix]
    ring
  rw [cancel, Matrix.zero_mul, Matrix.zero_mul, zero_add] at high
  have hu := entry_mono high
  rw [Matrix.add_apply, noise, add_comm] at hu
  constructor
  · simpa [A, C, Q, R, scalarMatrix] using entry_mono low
  · simpa [A, C, Q, R, scalarMatrix] using hu

/-- Two-sided affine recursion for the actual mean, with an arrival-weighted
noise term in the upper bound. -/
theorem scalar_expectedCov_bounds (hc : c ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hl : lam ∈ Icc (0 : ℝ) 1) (hY : 0 ≤ Y) (k : ℕ) :
    let E := fun j => expectedCov (scalarMatrix a) (scalarMatrix c)
      (scalarMatrix q) (scalarMatrix r) lam Y j 0 0
    (1 - lam) * a ^ 2 * E k + q ≤ E (k + 1) ∧
      E (k + 1) ≤ (1 - lam) * a ^ 2 * E k + (lam * (a ^ 2 * r / c ^ 2) + q) := by
  have hQ := (scalar_pos hq).posSemidef.nonneg
  have hR := scalar_pos hr
  have hm := sub_nonneg.mpr hl.2
  induction k generalizing Y with
  | zero =>
    have hz := scalar_riccati_bounds (a := a) (q := q) hc hr hY
    simp only [expectedCov, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, scalar_open]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hz.1 hl.1]
    · linarith only [mul_le_mul_of_nonneg_left hz.2 hl.1]
  | succ k ih =>
    have ho := ih (open_nonneg (A := scalarMatrix a) hY hQ)
    have hz := ih (riccatiStep_nonneg (A := scalarMatrix a) (C := scalarMatrix c) hY hQ hR)
    dsimp only
    have step (j : ℕ) : expectedCov (scalarMatrix a) (scalarMatrix c)
        (scalarMatrix q) (scalarMatrix r) lam Y (j + 1) 0 0 =
        (1 - lam) * expectedCov (scalarMatrix a) (scalarMatrix c) (scalarMatrix q)
          (scalarMatrix r) lam (openLoopStep (scalarMatrix a) (scalarMatrix q) Y) j 0 0 +
        lam * expectedCov (scalarMatrix a) (scalarMatrix c) (scalarMatrix q)
          (scalarMatrix r) lam (riccatiStep (scalarMatrix a) (scalarMatrix c)
            (scalarMatrix q) (scalarMatrix r) Y) j 0 0 := by
      rw [expectedCov, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        smul_eq_mul]
    rw [step (k + 1), step k]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ho.1 hm, mul_le_mul_of_nonneg_left hz.1 hl.1]
    · linarith only [mul_le_mul_of_nonneg_left ho.2 hm, mul_le_mul_of_nonneg_left hz.2 hl.1]

/-- Exact boundedness criterion, including failure at equality when the process
noise is positive. -/
theorem scalar_covariance_bounded_iff (hc : c ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hl : lam ∈ Icc (0 : ℝ) 1) :
    CovarianceBounded (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) lam ↔
      (1 - lam) * a ^ 2 < 1 := by
  let E := expectedCov (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) lam
  let ρ := (1 - lam) * a ^ 2
  have hn (Y : Mat 1) (hY : 0 ≤ Y) (k : ℕ) : 0 ≤ E Y k :=
    expectedCov_nonneg hY (scalar_pos hq).posSemidef.nonneg (scalar_pos hr) hl k
  constructor
  · intro hb
    by_contra! h
    obtain ⟨B, hB⟩ := hb 0 le_rfl
    have lower (k : ℕ) : k * q ≤ E 0 k 0 0 := by
      induction k with
      | zero => simp [E, expectedCov]
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        refine le_trans ?_ (scalar_expectedCov_bounds (a := a) hc hq hr hl le_rfl k).1
        exact add_le_add_left (ih.trans
          (le_mul_of_one_le_left (hn 0 le_rfl k).posSemidef.diag_nonneg h)) _
    obtain ⟨k, hk⟩ := exists_nat_gt (B / q)
    have hb' := hB k
    rw [scalar_norm (hn 0 le_rfl k)] at hb'
    exact (not_lt.mpr ((lower k).trans hb')) ((div_lt_iff₀ hq).mp hk)
  · intro h Y hY
    let d := lam * (a ^ 2 * r / c ^ 2) + q
    let B := max (Y 0 0) (d / (1 - ρ))
    have hρ : 0 ≤ ρ := mul_nonneg (sub_nonneg.mpr hl.2) (sq_nonneg _)
    have hB : d ≤ B * (1 - ρ) := (div_le_iff₀ (sub_pos.mpr h)).mp (le_max_right _ _)
    refine ⟨B, fun k => ?_⟩
    rw [scalar_norm (hn Y hY k)]
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      refine (scalar_expectedCov_bounds (a := a) hc hq hr hl hY k).2.trans ?_
      change ρ * E Y k 0 0 + d ≤ B
      linarith only [mul_le_mul_of_nonneg_left ih hρ, hB]

/-- Exact unstable scalar critical probability for nonzero sensor gain. -/
theorem scalar_criticalProbability_of_unstable (ha : 1 < |a|) (hc : c ≠ 0)
    (hq : 0 < q) (hr : 0 < r) :
    criticalProbability (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) =
      1 - 1 / a ^ 2 := by
  have ha' := (one_lt_sq_iff_one_lt_abs a).mpr ha
  have hp : 0 < a ^ 2 := zero_lt_one.trans ha'
  let s := 1 - 1 / a ^ 2
  have hs : 0 ≤ s := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using ha'.le))
  have hs' : s < 1 := sub_lt_self _ (by positivity)
  have crit (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      CovarianceBounded (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) l ↔
        s < l := by
    rw [scalar_covariance_bounded_iff hc hq hr hl, ← lt_div_iff₀ hp, sub_lt_comm]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨l, hsl, hlt'⟩ := exists_between (lt_min hlt hs')
    have hl : l ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hsl.le, (lt_min_iff.mp hlt').2.le⟩
    exact (lt_min_iff.mp hlt').1.not_ge (critical_le hl ((crit l hl).mpr hsl))
  · exact critical_lower_of_bounded ⟨1, h1, (crit 1 h1).mpr hs'⟩
      fun l hl h => ((crit l hl).mp h).le

/-- A stable scalar plant tolerates every loss rate, including no arrivals. -/
theorem scalar_criticalProbability_of_stable (ha : |a| < 1) (hc : c ≠ 0)
    (hq : 0 < q) (hr : 0 < r) :
    criticalProbability (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) = 0 ∧
      ∀ l ∈ Icc (0 : ℝ) 1,
        CovarianceBounded (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) l := by
  have hb (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      CovarianceBounded (scalarMatrix a) (scalarMatrix c) (scalarMatrix q) (scalarMatrix r) l := by
    apply (scalar_covariance_bounded_iff hc hq hr hl).mpr
    exact (mul_le_of_le_one_left (sq_nonneg a) (sub_le_self _ hl.1)).trans_lt
      ((sq_lt_one_iff_abs_lt_one a).mpr ha)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact ⟨le_antisymm (critical_le h0 (hb 0 h0))
    (critical_lower_of_bounded ⟨0, h0, hb 0 h0⟩ fun _ hl _ => hl.1), hb⟩

end Scalar

end

end ControlPaperLib.Estimation
