import Mathlib
import ControlPaperLib.Foundations.ContinuousDependence
import ControlPaperLib.Foundations.PoleAssignment
import ControlPaperLib.Foundations.RouthHurwitzGeneral
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.Estimation.ObserversAndSeparation
import ControlPaperLib.DigitalImplementation.PredictorL2Feedback

/-! # High-gain observers for the integrator chain

The order is `n + 1`. Coordinates are stored in reverse, so that index `0` is
the last state, `Fin.last n` is the measured state and `p.coeff i` multiplies
the innovation at index `i`. This makes the fast matrix exactly the transpose
of the controllable companion matrix. Norms of states are sup norms.

References: Khalil and Praly (2014), Khalil and Esfandiari (1993).
-/

set_option autoImplicit false

namespace ControlPaperLib.Estimation.HighGain

open ControlPaperLib.Foundations ControlPaperLib.DigitalImplementation
open Matrix Polynomial Set Filter
open scoped Topology

noncomputable section

/-- State of an integrator chain of order `n + 1`, in reverse order. -/
abbrev State (n : ℕ) := Fin (n + 1) → ℝ

variable {n : ℕ} {U : Type*} {p : ℝ[X]} {ε L : ℝ}
  {φ : State n → U → ℝ} {x xhat : ℝ → State n} {u : ℝ → U}

/-- The shift with the nonlinear input in the last physical coordinate. -/
def chain (z : State n) (b : ℝ) : State n := Fin.cons b (fun i : Fin n => z i.castSucc)

/-- Gain in coordinate i is the coefficient of X^i divided by ε^(n+1-i). -/
def gain (n : ℕ) (p : ℝ[X]) (ε : ℝ) : State n :=
  fun i => p.coeff i.val / ε ^ (n + 1 - i.val)

/-- The observer uses the same input as the plant and measures only its first state. -/
def IsObserver (p : ℝ[X]) (ε : ℝ) (φ : State n → U → ℝ)
    (x xhat : ℝ → State n) (u : ℝ → U) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (chain (x t) (φ (x t) (u t))) (Ici 0) t ∧
    HasDerivWithinAt xhat (chain (xhat t) (φ (xhat t) (u t)) +
      (x t (Fin.last n) - xhat t (Fin.last n)) • gain n p ε) (Ici 0) t

/-- Uniform global Lipschitz bound in the state variable. -/
def UniformLipschitz (φ : State n → U → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ z w u, |φ z u - φ w u| ≤ L * ‖z - w‖

/-- In physical coordinates ηᵢ = (xᵢ - x̂ᵢ) / ε^(order-i). -/
def scaled (ε : ℝ) (z : State n) : State n := fun i => z i / ε ^ i.val

/-- Fast error matrix in the scaled coordinates. -/
def fastMatrix (n : ℕ) (p : ℝ[X]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (companionMatrix p)ᵀ

private theorem fast_apply (p : ℝ[X]) (z : State n) (i : Fin (n + 1)) :
    (fastMatrix n p *ᵥ z) i = chain z 0 i - p.coeff i.val * z (Fin.last n) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  have h (j : Fin n) : fastMatrix n p i j.castSucc = if j.succ = i then 1 else 0 := by
    simp [fastMatrix, companionMatrix, j.isLt, Pi.single_apply, Fin.ext_iff, eq_comm]
  simp only [h, ite_mul, one_mul, zero_mul]
  have hlast : fastMatrix n p i (Fin.last n) = -p.coeff i.val := by
    simp [fastMatrix, companionMatrix]
  rw [hlast, neg_mul, sub_eq_add_neg]
  congr 1
  cases i using Fin.cases with
  | zero => simp [chain]
  | succ i => simp [chain]

/-- The scaled dynamics have a fixed linear part and one unscaled forcing term. -/
theorem scaled_dynamics (he : 0 < ε) (h : IsObserver p ε φ x xhat u)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => scaled ε (x s - xhat s))
      (ε⁻¹ • (fastMatrix n p *ᵥ scaled ε (x t - xhat t)) +
        Pi.single 0 (φ (x t) (u t) - φ (xhat t) (u t))) (Ici 0) t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  convert (hasDerivWithinAt_pi.mp ((h t ht).1.sub (h t ht).2) i).div_const
    (ε ^ i.val) using 1
  · rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, fast_apply, gain]
  cases i using Fin.cases with
  | zero =>
    simp [chain, scaled, pow_succ]
    field_simp
    ring
  | succ j =>
    simp [chain, scaled]
    have hpow : ε ^ (n - j.val) * ε ^ j.val = ε ^ n := by
      rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
    rw [← hpow, pow_succ]
    field_simp
    ring

private theorem component_le (z : State n) (i : Fin (n + 1)) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i

private theorem scaling_bounds (he : 0 < ε) (hu : ε ≤ 1) (z : State n) :
    ‖z‖ ≤ ‖scaled ε z‖ ∧ ‖scaled ε z‖ ≤ ‖z‖ / ε ^ n := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (component_le (scaled ε z) i)
    rw [scaled, abs_div, abs_of_pos (pow_pos he _)]
    exact le_div_self (abs_nonneg _) (pow_pos he _) (pow_le_one₀ he.le hu)
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖z‖ / ε ^ n)).mpr
    intro i
    rw [Real.norm_eq_abs, scaled, abs_div, abs_of_pos (pow_pos he _)]
    exact div_le_div₀ (norm_nonneg _) (component_le z i) (pow_pos he _)
      (pow_le_pow_of_le_one he.le hu (Nat.le_of_lt_succ i.isLt))

variable {ι : Type*} [Fintype ι]

private theorem continuous_quad (P : Matrix ι ι ℝ) :
    Continuous (fun z : ι → ℝ => z ⬝ᵥ (P *ᵥ z)) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private theorem quad_bounds {P : Matrix ι ι ℝ} (hp : P.PosDef) :
    ∃ a > 0, ∃ b > 0, ∀ z : ι → ℝ,
      a * ‖z‖ ^ 2 ≤ z ⬝ᵥ (P *ᵥ z) ∧ z ⬝ᵥ (P *ᵥ z) ≤ b * ‖z‖ ^ 2 := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  let F (z : ι → ℝ) := z ⬝ᵥ (P *ᵥ z)
  have hpos (z : ι → ℝ) (hz : z ∈ S) : 0 < F z := by
    have hn : z ≠ 0 := by
      intro he
      have h := Metric.mem_sphere.mp hz
      simp [he] at h
    simpa only [F, star_trivial] using hp.dotProduct_mulVec_pos hn
  have hext : ∃ a > 0, ∃ b > 0, ∀ z ∈ S, a ≤ F z ∧ F z ≤ b := by
    by_cases hs : S.Nonempty
    · obtain ⟨x, hx, hl⟩ := (isCompact_sphere _ _).exists_isMinOn hs
        (continuous_quad P).continuousOn
      obtain ⟨y, hy, hu⟩ := (isCompact_sphere _ _).exists_isMaxOn hs
        (continuous_quad P).continuousOn
      exact ⟨F x, hpos x hx, F y, hpos y hy, fun _ hz => ⟨hl hz, hu hz⟩⟩
    · exact ⟨1, one_pos, 1, one_pos, fun z hz => (hs ⟨z, hz⟩).elim⟩
  obtain ⟨a, ha, b, hb, he⟩ := hext
  refine ⟨a, ha, b, hb, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hs : ‖z‖⁻¹ • z ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
      (norm_nonneg _), inv_mul_cancel₀ hn.ne']
  have heq : F (‖z‖⁻¹ • z) * ‖z‖ ^ 2 = F z := by
    simp only [F, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  exact ⟨(mul_le_mul_of_nonneg_right (he _ hs).1 (sq_nonneg _)).trans_eq heq,
    heq.ge.trans (mul_le_mul_of_nonneg_right (he _ hs).2 (sq_nonneg _))⟩

variable {P M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

private theorem energy_derivative {e : ℝ → State n} {s : ℝ} {v : State n}
    (hsym : Pᵀ = P) (he : HasDerivWithinAt e v (Ici 0) s) :
    HasDerivWithinAt (fun t => quadraticEnergy P (e t))
      (2 * (e s ⬝ᵥ (P *ᵥ v))) (Ici 0) s := by
  have hi := hasDerivWithinAt_pi.mp he
  have hp (i : Fin (n + 1)) : HasDerivWithinAt (fun t => (P *ᵥ e t) i) ((P *ᵥ v) i) (Ici 0) s :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hi j).const_mul (P i j)
  have hcross := dotProduct_transpose_mulVec P v (e s)
  rw [hsym] at hcross
  rw [two_mul]
  conv in (e s ⬝ᵥ (P *ᵥ v)) + _ => lhs; rw [← hcross]
  unfold quadraticEnergy dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => (hi i).mul (hp i)

private theorem fast_dissipation {a b q : ℝ} (he : 0 < ε)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hP : ∀ z : State n, a * ‖z‖ ^ 2 ≤ quadraticEnergy P z ∧
      quadraticEnergy P z ≤ b * ‖z‖ ^ 2)
    (hQ : ∀ z : State n, q * ‖z‖ ^ 2 ≤ z ⬝ᵥ z)
    (hly : SatisfiesContinuousLyapunov M P 1)
    (hsmall : ε * (b * (1 + L ^ 2)) ≤ q / 2)
    (z w : State n) (hw : ‖w‖ ≤ L * ‖z‖) :
    2 * (z ⬝ᵥ (P *ᵥ (ε⁻¹ • (M *ᵥ z) + w))) ≤
      -(q / (2 * b) / ε) * quadraticEnergy P z := by
  have hs := dotProduct_transpose_mulVec P (M *ᵥ z) z
  rw [hly.1] at hs
  have hlin : 2 * (z ⬝ᵥ (P *ᵥ (M *ᵥ z))) = -(z ⬝ᵥ z) := by
    have h := congrArg (fun Q => z ⬝ᵥ (Q *ᵥ z)) hly.2
    simp only [neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm (P *ᵥ z) (M *ᵥ z), one_mulVec, hs] at h
    linarith only [h]
  have hcross : 2 * (z ⬝ᵥ (P *ᵥ w)) ≤ b * (1 + L ^ 2) * ‖z‖ ^ 2 := by
    have hn := (mul_nonneg ha.le (sq_nonneg _)).trans (hP (z - w)).1
    have hw' := (hP w).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw 2) hb.le)
    have hsym := dotProduct_transpose_mulVec P w z
    rw [hly.1] at hsym
    have hz := (hP z).2
    simp only [quadraticEnergy, mulVec_sub, sub_dotProduct, dotProduct_sub, hsym] at hn hz hw'
    linarith only [hn, hz, hw']
  rw [mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_add, mul_left_comm, hlin]
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul,
    ← mul_assoc ε _ (quadraticEnergy P z),
    show ε * -(q / (2 * b) / ε) = -(q / (2 * b)) by field_simp]
  have hr := mul_le_mul_of_nonneg_left (hP z).2 (by positivity : 0 ≤ q / (2 * b))
  rw [← mul_assoc, show q / (2 * b) * b = q / 2 by field_simp] at hr
  linarith only [hr, hQ z, mul_le_mul_of_nonneg_left hcross he.le,
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖z‖)]

private theorem fast_hurwitz (hm : p.Monic) (hd : p.natDegree = n + 1)
    (hp : IsHurwitzPoly p) : IsHurwitzPoly (fastMatrix n p).charpoly := by
  rwa [fastMatrix, charpoly_transpose, companionMatrix_charpoly p hm hd]

/-- The Gramian constructed from the fast matrix solves the Lyapunov
equation with identity dissipation, independently of ε and the nonlinearity. -/
theorem fast_lyapunov (hm : p.Monic) (hd : p.natDegree = n + 1)
    (hp : IsHurwitzPoly p) :
    (hurwitzGramian (fastMatrix n p)).PosDef ∧
    SatisfiesContinuousLyapunov (fastMatrix n p) (hurwitzGramian (fastMatrix n p)) 1 := by
  obtain ⟨_, hpos, _, hly, _⟩ := hurwitz_lyapunov_bridge _ (fast_hurwitz hm hd hp)
  exact ⟨hpos, hly⟩

/-- The constants are uniform in the input, initial states and gain parameter.
The prefactor in physical coordinates accounts for peaking. -/
theorem exponential_decay (hm : p.Monic) (hd : p.natDegree = n + 1)
    (hp : IsHurwitzPoly p) (hφ : UniformLipschitz φ L) :
    ∃ ε₀ > 0, ∃ D > 0, ∃ r > 0, ∀ ε ∈ Ioc 0 ε₀,
      ∀ (x xhat : ℝ → State n) (u : ℝ → U), IsObserver p ε φ x xhat u →
      ∀ t ≥ 0, ‖x t - xhat t‖ ≤
        D * (‖x 0 - xhat 0‖ / ε ^ n) * Real.exp (-(r / ε) * t) := by
  obtain ⟨hpos, hly⟩ := fast_lyapunov hm hd hp
  obtain ⟨a, ha, b, hb, hP⟩ := quad_bounds hpos
  obtain ⟨q, hq, _, _, hI⟩ := quad_bounds
    (PosDef.one : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef)
  let P := hurwitzGramian (fastMatrix n p)
  let r := q / (2 * b) / 2
  let D := Real.sqrt (b / a)
  have hD : 0 < D := by unfold D; positivity
  have hr : 0 < r := by unfold r; positivity
  have hQ (z : State n) : q * ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by simpa using (hI z).1
  refine ⟨min 1 (q / 2 / (b * (1 + L ^ 2))), by positivity, D, hD, r, hr, ?_⟩
  rintro ε ⟨he, hε⟩ x xhat u h t ht
  obtain ⟨hu, hs⟩ := le_min_iff.mp hε
  have hsmall := (le_div_iff₀ (by positivity : 0 < b * (1 + L ^ 2))).mp hs
  let z := fun s => scaled ε (x s - xhat s)
  have hder s (hs : s ∈ Ici (0 : ℝ)) := energy_derivative hly.1 (scaled_dynamics he h s hs)
  have hdec : quadraticEnergy P (z t) ≤
      Real.exp (-(q / (2 * b) / ε) * t) * quadraticEnergy P (z 0) := by
    refine exp_decay_on_Ici hder (fun s _ => ?_) t ht
    apply fast_dissipation he ha hb hq hP hQ hly hsmall
    rw [Pi.norm_single, Real.norm_eq_abs]
    exact (hφ.2 _ _ _).trans (mul_le_mul_of_nonneg_left (scaling_bounds he hu _).1 hφ.1)
  have haux := ((hP (z t)).1.trans hdec).trans
    (mul_le_mul_of_nonneg_left (hP (z 0)).2 (Real.exp_pos _).le)
  refine (scaling_bounds he hu _).1.trans (le_trans
    (b := D * ‖z 0‖ * Real.exp (-(r / ε) * t)) ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_right₀ ha).mp
    refine haux.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ b / a),
      sq (Real.exp _), ← Real.exp_add, show -(r / ε) * t + -(r / ε) * t =
        -(q / (2 * b) / ε) * t by unfold r; ring]
    field_simp
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scaling_bounds he hu _).2 hD.le) (Real.exp_pos _).le

section Peaking

open scoped Matrix.Norms.Operator

private theorem flow_derivative (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (z : State n) (t : ℝ) :
    HasDerivAt (fun s => zohMatrixA M s *ᵥ z) (M *ᵥ (zohMatrixA M t *ᵥ z)) t := by
  rw [mulVec_mulVec]
  let F := ((mulVecBilin (m := Fin (n + 1)) ℝ ℝ).flip z).toContinuousLinearMap
  exact F.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_zohMatrixA_left M t)

private theorem linear_flow (he : 0 < ε)
    (h : IsObserver p ε (fun _ _ => 0) x xhat u) (s : ℝ) (hs : 0 ≤ s) :
    scaled ε (x (ε * s) - xhat (ε * s)) =
      zohMatrixA (fastMatrix n p) s *ᵥ scaled ε (x 0 - xhat 0) := by
  let A := fastMatrix n p
  let f := fun r => scaled ε (x (ε * r) - xhat (ε * r))
  let v := scaled ε (x 0 - xhat 0)
  let g := fun r => zohMatrixA A r *ᵥ v
  have hf (r : ℝ) (hr : 0 ≤ r) : HasDerivWithinAt f (A *ᵥ f r) (Ici 0) r := by
    have hd := scaled_dynamics he h (ε * r) (mul_nonneg he.le hr)
    have hd' := hd.scomp r ((hasDerivWithinAt_id r (Ici 0)).const_mul ε)
      (fun t ht => mul_nonneg he.le ht)
    simpa only [Function.comp_def, id_eq, mul_one, sub_self, Pi.single_zero, add_zero,
      smul_smul, mul_inv_cancel₀ he.ne', one_smul] using hd'
  have hg (r : ℝ) : HasDerivAt g (A *ᵥ g r) r := flow_derivative _ _ _
  have hu : EqOn f g (Icc 0 s) :=
    ODE_solution_unique (v := fun _ => A.mulVecLin.toContinuousLinearMap)
      (fun _ => A.mulVecLin.toContinuousLinearMap.lipschitzWith)
      (fun t ht => ((hf t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun t ht => (hf t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt) (by simp [f, g, v])
  exact hu (right_mem_Icc.mpr hs)

-- Observing the last physical coordinate throughout forward time determines
-- the whole initial state. Its first derivative reveals the measured coordinate.
private theorem detectable (hp : p.coeff 0 ≠ 0) (z : State n) (hz : z ≠ 0) :
    ∃ s ≥ 0, 0 < |(zohMatrixA (fastMatrix n p) s *ᵥ z) 0| := by
  by_contra! h
  let f := fun s => zohMatrixA (fastMatrix n p) s *ᵥ z
  have hzero (i : Fin (n + 1)) (hi : ∀ s ≥ 0, f s i = 0) (s : ℝ) (hs : 0 ≤ s) :
      chain (f s) 0 i - p.coeff i.val * f s (Fin.last n) = 0 := by
    rw [← fast_apply]
    have hd := hasDerivWithinAt_pi.mp
      ((flow_derivative (fastMatrix n p) z s).hasDerivWithinAt (s := Ici 0)) i
    have hc := (hasDerivWithinAt_const s (Ici 0) (0 : ℝ)).congr
      (f₁ := fun r => f r i) hi (hi s hs)
    have hu := uniqueDiffOn_Ici (0 : ℝ) s hs
    exact (hd.derivWithin hu).symm.trans (hc.derivWithin hu)
  have hlast (s : ℝ) (hs : 0 ≤ s) : f s (Fin.last n) = 0 := by
    have h0 := hzero 0 (fun t ht => abs_nonpos_iff.mp (h t ht)) s hs
    simpa [chain, hp] using h0
  have hall (i : Fin (n + 1)) : ∀ s ≥ 0, f s i = 0 := by
    induction i using Fin.reverseInduction with
    | last => exact hlast
    | cast j ih =>
      intro s hs
      simpa [chain, hlast s hs] using hzero j.succ ih s hs
  exact hz (funext fun i => by simpa [f] using hall i 0 le_rfl)

private theorem peak_constant (n : ℕ) (hp : p.coeff 0 ≠ 0) :
    ∃ c > 0, ∀ z : State n, ∃ s ≥ 0, c * ‖z‖ ≤ |(zohMatrixA (fastMatrix n p) s *ᵥ z) 0| := by
  let F := fun s (z : State n) => |(zohMatrixA (fastMatrix n p) s *ᵥ z) 0|
  let V := fun c : Ioi (0 : ℝ) => {z : State n | ∃ s ≥ 0, c.val < F s z}
  have ho (c : Ioi (0 : ℝ)) : IsOpen (V c) := by
    simp only [V, ofPred_exists]
    apply isOpen_iUnion
    intro s
    by_cases hs : 0 ≤ s
    · simp only [hs, true_and]
      have hf : Continuous (F s) := ((continuous_apply 0).comp
        (continuous_const.matrix_mulVec continuous_id)).abs
      exact isOpen_lt continuous_const hf
    · simp [hs]
  have hd : Directed (· ⊆ ·) V := by
    intro c d
    refine ⟨min c d, ?_, ?_⟩
    · rintro z ⟨s, hs, h⟩
      exact ⟨s, hs, lt_of_le_of_lt (min_le_left c.val d.val) h⟩
    · rintro z ⟨s, hs, h⟩
      exact ⟨s, hs, lt_of_le_of_lt (min_le_right c.val d.val) h⟩
  have hc : Metric.sphere (0 : State n) 1 ⊆ ⋃ c, V c := by
    intro z hz
    have hn : z ≠ 0 := by intro h; simp [h] at hz
    obtain ⟨s, hs, hf⟩ := detectable hp z hn
    exact mem_iUnion.mpr ⟨⟨F s z / 2, half_pos hf⟩, s, hs, half_lt_self hf⟩
  obtain ⟨c, hb⟩ := (isCompact_sphere _ _).elim_directed_cover V ho hc hd
  refine ⟨c.val, c.property, fun z => ?_⟩
  by_cases hz : z = 0
  · exact ⟨0, le_rfl, by simp [hz]⟩
  have hn := norm_pos_iff.mpr hz
  have hs : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : State n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn.ne']
  obtain ⟨s, ht, h⟩ := hb hs
  refine ⟨s, ht, ?_⟩
  simp only [F, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul,
    abs_div, abs_of_pos hn] at h
  exact ((lt_div_iff₀ hn).mp h).le

/-- Uniform peaking for chains of order at least two. Even allowing the other
initial errors to depend on ε cannot cancel the whole last-coordinate trace.
The supremum is finite, and the same c works for every ε > 0. -/
theorem linear_peaking (n : ℕ) (_hn : 1 ≤ n) (hm : p.Monic) (hd : p.natDegree = n + 1)
    (hp : IsHurwitzPoly p) :
    ∃ c > 0, ∀ ε > 0, ∀ (x xhat : ℝ → State n) (u : ℝ → U),
      IsObserver p ε (fun _ _ => 0) x xhat u →
      let peaks := (fun t => |(x t - xhat t) 0|) '' Ici (0 : ℝ)
      BddAbove peaks ∧ c * (|(x 0 - xhat 0) (Fin.last n)| / ε ^ n) ≤ sSup peaks := by
  obtain ⟨c, hc, hpeak⟩ := peak_constant n
    (isHurwitzPoly_coeff_pos_of_monic hm hp (Nat.zero_le _)).ne'
  obtain ⟨α, D, ha, hD, hflow⟩ :=
    (hurwitz_lyapunov_bridge _ (fast_hurwitz hm hd hp)).2.2.2.2.2
  refine ⟨c, hc, fun ε he x xhat u h => ?_⟩
  intro peaks
  let z := scaled ε (x 0 - xhat 0)
  have htrace (s : ℝ) (hs : 0 ≤ s) :
      (x (ε * s) - xhat (ε * s)) 0 = (zohMatrixA (fastMatrix n p) s *ᵥ z) 0 := by
    simpa [scaled, z] using congrFun (linear_flow he h s hs) 0
  have hb : BddAbove peaks := by
    refine ⟨D * ‖z‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hs : 0 ≤ t / ε := div_nonneg ht he.le
    have ht' := htrace (t / ε) hs
    rw [mul_div_cancel₀ _ he.ne'] at ht'
    change |(x t - xhat t) 0| ≤ _
    rw [ht']
    have hle := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hs)
    exact (component_le _ _).trans ((hflow _ hs z).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD.le hle) (norm_nonneg _)))
  obtain ⟨s, hs, hpeak'⟩ := hpeak z
  have hz : |(x 0 - xhat 0) (Fin.last n)| / ε ^ n ≤ ‖z‖ := by
    simpa only [z, scaled, Fin.val_last, abs_div, abs_of_pos (pow_pos he _)] using
      component_le z (Fin.last n)
  rw [← htrace s hs] at hpeak'
  exact ⟨hb, (mul_le_mul_of_nonneg_left hz hc.le).trans
    (hpeak'.trans (le_csSup hb ⟨ε * s, mul_nonneg he.le hs, rfl⟩))⟩

end Peaking

section Comparison

variable {v d : ℝ → ℝ} {a b s t : ℝ}

private theorem slope_on (hv : ∀ r ≥ 0, HasDerivWithinAt v (d r) (Ici 0) r)
    (hs : 0 ≤ s) (hst : s < t) :
    ∃ r ∈ Ioo s t, d r = (v t - v s) / (t - s) :=
  exists_hasDerivAt_eq_slope v d hst
    (fun r hr => (hv r (hs.trans hr.1)).continuousWithinAt.mono
      (fun _ hu => hs.trans hu.1))
    (fun r hr => (hv r (hs.trans hr.1.le)).hasDerivAt (Ici_mem_nhds (hs.trans_lt hr.1)))

private theorem first_crossing (hv : ∀ r ≥ 0, HasDerivWithinAt v (d r) (Ici 0) r)
    (hs : 0 ≤ s) (hst : s ≤ t) (hl : v s < b) (hu : b ≤ v t) :
    ∃ r ∈ Ioc s t, b ≤ v r ∧ ∀ q ∈ Ico s r, v q < b := by
  have hc : ContinuousOn v (Icc s t) := fun r hr =>
    (hv r (hs.trans hr.1)).continuousWithinAt.mono (fun _ h => hs.trans h.1)
  have hk := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (f := fun _ => b) continuousOn_const hc) (fun _ h => h.1)
  obtain ⟨r, hr, hmin⟩ := hk.exists_isLeast ⟨t, right_mem_Icc.mpr hst, hu⟩
  have hsr : s < r := hr.1.1.lt_of_ne fun he => hl.not_ge (he.symm ▸ hr.2)
  exact ⟨r, ⟨hsr, hr.1.2⟩, hr.2, fun q hq => lt_of_not_ge fun h =>
    hq.2.not_ge (hmin ⟨⟨hq.1, hq.2.le.trans hr.1.2⟩, h⟩)⟩

-- Saturation limits motion before the error has become small.
private theorem initial_layer {T B : ℝ} (hv : ∀ r ≥ 0, HasDerivWithinAt v (d r) (Ici 0) r)
    (hB : 0 ≤ B) (h0 : v 0 + B * T < a) (hT : 0 ≤ T)
    (hd : ∀ r ≥ 0, v r < a → d r ≤ B) : ∀ r ∈ Icc 0 T, v r < a := by
  intro r hr
  by_contra! h
  obtain ⟨q, hq, hhit, hpre⟩ := first_crossing hv le_rfl hr.1
    ((le_add_of_nonneg_right (mul_nonneg hB hT)).trans_lt h0) h
  obtain ⟨u, hu, he⟩ := slope_on hv le_rfl hq.1
  have hle := hd u hu.1.le (hpre u ⟨hu.1.le, hu.2⟩)
  rw [he, sub_zero, div_le_iff₀ hq.1] at hle
  linarith only [h0, hhit, hle, mul_le_mul_of_nonneg_left (hq.2.trans hr.2) hB]

-- A nonpositive derivative on an energy band prevents upward crossings.
private theorem trap (hv : ∀ r ≥ 0, HasDerivWithinAt v (d r) (Ici 0) r)
    (hs : 0 ≤ s) (ha : v s < a) (hab : a < b)
    (hd : ∀ r ≥ s, a ≤ v r → v r ≤ b → d r ≤ 0) : ∀ t ≥ s, v t < b := by
  intro t ht
  by_contra! h
  obtain ⟨r, hr, hh, hpre⟩ := first_crossing hv hs ht (ha.trans hab) h
  have hc : ContinuousOn v (Icc s r) := fun u hu =>
    (hv u (hs.trans hu.1)).continuousWithinAt.mono (fun _ h => hs.trans h.1)
  have hk := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (g := fun _ => a) hc continuousOn_const) (fun _ h => h.1)
  obtain ⟨q, hq, hmax⟩ := hk.exists_isGreatest ⟨s, left_mem_Icc.mpr hr.1.le, ha.le⟩
  have hqr : q < r := hq.1.2.lt_of_ne fun he => (hq.2.trans_lt hab).not_ge (he.symm ▸ hh)
  obtain ⟨u, hu, he⟩ := slope_on hv (hs.trans hq.1.1) hqr
  have hsu := hq.1.1.trans hu.1.le
  have hau : a < v u := lt_of_not_ge fun h => hu.1.not_ge (hmax ⟨⟨hsu, hu.2.le⟩, h⟩)
  have hd' := hd u hsu hau.le (hpre u ⟨hsu, hu.2⟩).le
  rw [he] at hd'
  exact (div_pos (sub_pos.mpr (hq.2.trans_lt (hab.trans_le hh))) (sub_pos.mpr hqr)).not_ge hd'

private theorem eventually_small (hv : ∀ r ≥ 0, HasDerivWithinAt v (d r) (Ici 0) r)
    (hab : a < b) {m : ℝ} (hm : 0 < m)
    (hd : ∀ᶠ r in atTop, a ≤ v r → d r ≤ -m) :
    ∀ᶠ r in atTop, v r < b := by
  obtain ⟨s, hs⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and hd)
  have hs0 := (hs s le_rfl).1
  have hex : ∃ r ≥ s, v r < a := by
    by_contra! h
    obtain ⟨t, ht⟩ := exists_gt (max s (s + (v s - a) / m))
    have hst := (le_max_left _ _).trans_lt ht
    obtain ⟨u, hu, he⟩ := slope_on hv hs0 hst
    have hle := (hs u hu.1.le).2 (h u hu.1.le)
    rw [he, div_le_iff₀ (sub_pos.mpr hst)] at hle
    have hlt := (div_lt_iff₀ hm).mp
      (show (v s - a) / m < t - s by linarith only [(le_max_right _ _).trans_lt ht])
    linarith only [hlt, hle, h t hst.le]
  obtain ⟨r, hr, hlow⟩ := hex
  exact eventually_atTop.2 ⟨r, trap hv (hs0.trans hr) hlow hab
    (fun u hu h _ => ((hs u (hr.trans hu)).2 h).trans (neg_nonpos.mpr hm.le))⟩

end Comparison

section Continuation

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {z : E}

private theorem segment_unique (hf : LocallyLipschitz f) {x y : ℝ → E} {t : ℝ}
    (hx : IsForwardSolutionOn f z (Icc 0 t) x)
    (hy : IsForwardSolutionOn f z (Icc 0 t) y) : EqOn x y (Icc 0 t) := by
  have cx : ContinuousOn x (Icc 0 t) := fun r hr => (hx.2 r hr).continuousWithinAt
  have cy : ContinuousOn y (Icc 0 t) := fun r hr => (hy.2 r hr).continuousWithinAt
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cx).union (isCompact_Icc.image_of_continuousOn cy))
    hf.locallyLipschitzOn
  exact forward_solution_unique hK hx hy
    (fun _ hr => Or.inl (mem_image_of_mem x hr)) (fun _ hr => Or.inr (mem_image_of_mem y hr))

-- Assemble all local solutions by uniqueness. A finite right endpoint would
-- contradict the continuation theorem, since Gronwall bounds every segment.
private theorem complete_of_growth [ProperSpace E] (hf : LocallyLipschitz f)
    {A B : ℝ} (hg : ∀ w, ‖f w‖ ≤ A * ‖w‖ + B) (z : E) :
    ∃ x, IsForwardSolutionOn f z (Ici 0) x := by
  let S := {t : ℝ | ∃ x, IsForwardSolutionOn f z (Icc 0 t) x}
  have hstart : ∃ t ∈ S, 0 < t := by
    have hc := isCompact_closedBall z 1
    obtain ⟨K, hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
      hf.locallyLipschitzOn
    obtain ⟨C, hc'⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
    let M := C.toNNReal + 1
    have hm : 0 < (M : ℝ) := by positivity
    let δ := (M : ℝ)⁻¹
    have hδ : 0 < δ := inv_pos.mpr hm
    let t₀ : Icc 0 δ := ⟨0, left_mem_Icc.mpr hδ.le⟩
    have hpic : IsPicardLindelof (fun _ => f) t₀ z 1 0 M K := by
      apply IsPicardLindelof.of_time_independent _ (by simpa using hk)
      · change (M : ℝ) * max (δ - 0) (0 - 0) ≤ _
        simp [max_eq_left hδ.le, show (M : ℝ) * δ = 1 from mul_inv_cancel₀ hm.ne']
      · intro w hw
        exact (hc' w (by simpa using hw)).trans
          ((Real.le_coe_toNNReal C).trans
            (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)))
    obtain ⟨x, hx, hd⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨δ, ⟨x, hx, hd⟩, hδ⟩
  let D := {r : ℝ | ∃ t ∈ S, r < t}
  have hloc (r : ℝ) : ∃ x : ℝ → E, r ∈ D →
      ∃ t > r, IsForwardSolutionOn f z (Icc 0 t) x := by
    by_cases hr : r ∈ D
    · obtain ⟨t, ⟨x, hx⟩, ht⟩ := hr
      exact ⟨x, fun _ => ⟨t, ht, hx⟩⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose y hy using hloc
  let x := fun r => y r r
  have agree {t : ℝ} {w : ℝ → E} (hw : IsForwardSolutionOn f z (Icc 0 t) w) :
      EqOn x w (Ico 0 t) := by
    intro r hr
    obtain ⟨u, hu, hsol⟩ := hy r ⟨t, ⟨w, hw⟩, hr.2⟩
    have sub {a : ℝ} {v : ℝ → E} (h : IsForwardSolutionOn f z (Icc 0 a) v) (ha : r < a) :
        IsForwardSolutionOn f z (Icc 0 r) v :=
      ⟨h.1, fun b hb => (h.2 b ⟨hb.1, hb.2.trans ha.le⟩).mono (Icc_subset_Icc le_rfl ha.le)⟩
    exact segment_unique hf (sub hsol hu) (sub hw hr.2) (right_mem_Icc.mpr hr.1)
  have hx0 : x 0 = z := by
    obtain ⟨_, _, h⟩ := hy 0 hstart
    exact h.1
  have dx (r : ℝ) (hr : 0 ≤ r) (hr' : r ∈ D) :
      HasDerivWithinAt x (f (x r)) (Ici 0) r := by
    obtain ⟨t, ht, h⟩ := hy r hr'
    have he := agree h
    have hm : r ∈ Ico 0 t := ⟨hr, ht⟩
    rw [he hm]
    exact (((h.2 r (Ico_subset_Icc_self hm)).mono Ico_subset_Icc_self).congr_of_mem
      (fun _ ha => he ha) hm).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio t, Iio_mem_nhds ht,
          fun _ h => ⟨h.2, h.1⟩⟩)
  refine ⟨x, hx0, fun r hr => dx r hr ?_⟩
  by_contra h
  have hb : BddAbove S := ⟨r, fun _ ht => le_of_not_gt fun hl => h ⟨_, ht, hl⟩⟩
  let T := sSup S
  obtain ⟨t, ht, ht0⟩ := hstart
  have hT : 0 < T := ht0.trans_le (le_csSup hb ht)
  have hsol : IsForwardSolutionOn f z (Ico 0 T) x := by
    refine ⟨hx0, fun s hs => (dx s hs.1 ?_).mono Ico_subset_Ici_self⟩
    exact exists_lt_of_lt_csSup ⟨t, ht⟩ hs.2
  have hc : Continuous (gronwallBound ‖z‖ A B) :=
    continuous_iff_continuousAt.mpr fun _ => (hasDerivAt_gronwallBound _ _ _ _).continuousAt
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  have hbound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖x s‖ ≤ R := by
    have sub : Icc 0 s ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt hs.2⟩
    have hd u (hu : u ∈ Icc 0 s) := (hsol.2 u (sub hu)).mono sub
    have hle := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)) (le_of_eq (congrArg norm hx0))
      (fun _ _ => hg _) s (right_mem_Icc.mpr hs.1)
    rw [sub_zero] at hle
    exact hle.trans ((le_abs_self _).trans (hR s (Ico_subset_Icc_self hs)))
  obtain ⟨u, hu, w, hw, _⟩ := exists_extension_of_frequently_bounded hf hT hsol
    (eventually_of_mem (Ico_mem_nhdsLT hT) hbound).frequently
  exact hu.not_ge (le_csSup hb (show u ∈ S from ⟨w, hw⟩))

end Continuation

section Feedback

variable [PseudoMetricSpace U] {k : State n → U} {R : ℝ}

/-- Saturate the arguments of the state feedback outside the box of radius R.
The resulting control ranges over the compact image of that box. -/
def saturated (k : State n → U) (R : ℝ) (z : State n) : U :=
  k (fun i => max (-R) (min R (z i)))

private def clip (R : ℝ) (z : State n) : State n := fun i => max (-R) (min R (z i))

private theorem clip_mem (hR : 0 < R) (z : State n) :
    clip R z ∈ Metric.closedBall (0 : State n) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hR.le).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_lipschitz (hR : 0 < R) : LipschitzWith 1 (clip (n := n) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := (LipschitzWith.projIcc (show -R ≤ R by linarith)).dist_le_mul (z i) (w i)
  rw [Subtype.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
  exact h.trans (norm_le_pi_norm (z - w) i)

private theorem clip_eq {z : State n} (hz : ‖z‖ ≤ R) : clip R z = z := by
  funext i
  obtain ⟨hl, hu⟩ := abs_le.mp ((component_le z i).trans hz)
  simp only [clip, min_eq_right hu, max_eq_right hl]

private def linearPart (n : ℕ) (p : ℝ[X]) (ε : ℝ) :
    ((State n × State n) × (ℝ × ℝ)) →L[ℝ] State n × State n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (chain z.1.1 z.2.1, chain z.1.2 z.2.2 +
        (z.1.1 (Fin.last n) - z.1.2 (Fin.last n)) • gain n p ε)
      map_add' := by
        intro z w
        ext i <;> cases i using Fin.cases <;> simp [chain] <;> ring
      map_smul' := by
        intro r z
        ext i <;> cases i using Fin.cases <;> simp [chain] <;> ring }

private def system (p : ℝ[X]) (ε : ℝ) (φ : State n → U → ℝ) (κ : State n → U)
    (z : State n × State n) : State n × State n :=
  linearPart n p ε (z, φ z.1 (κ z.2), φ z.2 (κ z.2))

private theorem system_lipschitz (hφ : LocallyLipschitz (Function.uncurry φ))
    (hk : LocallyLipschitz k) (hR : 0 < R) :
    LocallyLipschitz (system p ε φ (saturated k R)) := by
  have h1 : LocallyLipschitz (@Prod.fst (State n) (State n)) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have h2 : LocallyLipschitz (@Prod.snd (State n) (State n)) :=
    LipschitzWith.prod_snd.locallyLipschitz
  have hc := hk.comp ((clip_lipschitz hR).locallyLipschitz.comp h2)
  exact (linearPart n p ε).lipschitzWith.locallyLipschitz.comp (LocallyLipschitz.id.prodMk
    ((hφ.comp (h1.prodMk hc)).prodMk (hφ.comp (h2.prodMk hc))))

private theorem system_growth (hφ : UniformLipschitz φ L)
    (hf : LocallyLipschitz (Function.uncurry φ)) (hk : LocallyLipschitz k) (hR : 0 < R)
    (p : ℝ[X]) (ε : ℝ) :
    ∃ A B : ℝ, ∀ z, ‖system p ε φ (saturated k R) z‖ ≤ A * ‖z‖ + B := by
  have hc : Continuous (fun z => φ 0 (k z)) :=
    hf.continuous.comp (continuous_const.prodMk hk.continuous)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : State n) R).exists_bound_of_continuousOn
    hc.continuousOn
  let F := linearPart n p ε
  refine ⟨‖F‖ * (1 + L), ‖F‖ * |B|, fun z => ?_⟩
  let u := saturated k R z.2
  have hb : ‖φ 0 u‖ ≤ |B| := (hB _ (clip_mem hR z.2)).trans (le_abs_self _)
  have hL := hφ.1
  have h (w : State n) (hw : ‖w‖ ≤ ‖z‖) : ‖φ w u‖ ≤ (1 + L) * ‖z‖ + |B| := by
    have hd := hφ.2 w 0 u
    rw [sub_zero, ← Real.norm_eq_abs] at hd
    linarith only [norm_le_norm_sub_add (φ w u) (φ 0 u), hd, hb,
      mul_le_mul_of_nonneg_left hw hL, norm_nonneg z]
  refine (F.le_opNorm (z, φ z.1 u, φ z.2 u)).trans ?_
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Prod.norm_def, Prod.norm_def (φ z.1 u, φ z.2 u)]
  exact max_le (by nlinarith [norm_nonneg z, abs_nonneg B])
    (max_le (h z.1 (norm_fst_le _)) (h z.2 (norm_snd_le _)))

/-- Every pair of initial states has a forward solution, including during
peaking. Local Lipschitz regularity gives uniqueness on the whole half-line. -/
theorem saturated_well_posed (p : ℝ[X]) (ε : ℝ) (hφ : UniformLipschitz φ L)
    (hf : LocallyLipschitz (Function.uncurry φ)) (hk : LocallyLipschitz k)
    (hR : 0 < R) (a b : State n) :
    ∃ x xhat : ℝ → State n, x 0 = a ∧ xhat 0 = b ∧
      IsObserver p ε φ x xhat (saturated k R ∘ xhat) ∧
      ∀ y yhat : ℝ → State n, y 0 = a → yhat 0 = b →
        IsObserver p ε φ y yhat (saturated k R ∘ yhat) →
          EqOn y x (Ici 0) ∧ EqOn yhat xhat (Ici 0) := by
  obtain ⟨A, B, hg⟩ := system_growth hφ hf hk hR p ε
  have hl := system_lipschitz (p := p) (ε := ε) hf hk hR
  obtain ⟨z, hz, hd⟩ := complete_of_growth hl hg (a, b)
  refine ⟨fun t => (z t).1, fun t => (z t).2, congrArg Prod.fst hz, congrArg Prod.snd hz,
    fun t ht => ⟨(hd t ht).fst, (hd t ht).snd⟩, ?_⟩
  intro y yhat hy hyhat h
  have heq (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : (y t, yhat t) = z t := by
    have hsol : IsForwardSolutionOn (system p ε φ (saturated k R)) (a, b) (Icc 0 t)
        (fun s => (y s, yhat s)) :=
      ⟨Prod.ext hy hyhat, fun s hs => ((h s hs.1).1.prodMk (h s hs.1).2).mono
        Icc_subset_Ici_self⟩
    exact segment_unique hl hsol ⟨hz, fun s hs => (hd s hs.1).mono Icc_subset_Ici_self⟩
      (right_mem_Icc.mpr ht)
  exact ⟨fun t ht => congrArg Prod.fst (heq t ht), fun t ht => congrArg Prod.snd (heq t ht)⟩

variable {V : State n → ℝ} {D : State n → State n →L[ℝ] ℝ} {c : ℝ}

/-- A compact strict Lyapunov sublevel for the nominal full-state feedback. -/
def StrictSublevel (φ : State n → U → ℝ) (k : State n → U)
    (V : State n → ℝ) (D : State n → State n →L[ℝ] ℝ) (c : ℝ) : Prop :=
  0 < c ∧ V 0 = 0 ∧ chain 0 (φ 0 (k 0)) = (0 : State n) ∧
  (∀ z, HasFDerivAt V (D z) z) ∧ Continuous D ∧ IsCompact {z | V z ≤ c} ∧
  ∀ z, V z ≤ c → z ≠ 0 → 0 < V z ∧ D z (chain z (φ z (k z))) < 0

private def drift (φ : State n → U → ℝ) (k : State n → U)
    (D : State n → State n →L[ℝ] ℝ) (z e : State n) : ℝ :=
  D z (chain z (φ z (k (z - e))))

private theorem cont_velocity (hf : Continuous (Function.uncurry φ)) (hD : Continuous D) :
    Continuous (fun w : State n × U => D w.1 (chain w.1 (φ w.1 w.2))) := by
  apply (hD.comp continuous_fst).clm_apply
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [chain, Fin.cons_zero] using! hf
  | succ j =>
    simpa only [chain, Fin.cons_succ] using!
      (continuous_apply j.castSucc).comp (continuous_fst (Y := U))

omit [PseudoMetricSpace U] in
private theorem drift_derivative (hd : ∀ z, HasFDerivAt V (D z) z)
    (h : IsObserver p ε φ x xhat (k ∘ xhat)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => V (x s)) (drift φ k D (x t) (x t - xhat t)) (Ici 0) t := by
  rw [drift, sub_sub_cancel]
  exact (hd _).comp_hasDerivWithinAt t (h t ht).1

private theorem continuous_V (hd : ∀ z, HasFDerivAt V (D z) z) : Continuous V :=
  continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt

-- Uniform strict descent persists on each compact annulus for small errors.
private theorem robust_descent (h : StrictSublevel φ k V D c)
    (hf : Continuous (Function.uncurry φ)) (hk : Continuous k)
    {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∃ m > 0, ∀ z e, a ≤ V z → V z ≤ c → ‖e‖ < δ → drift φ k D z e ≤ -m := by
  obtain ⟨_, hzero, _, hd, hD, hc, hs⟩ := h
  let S := {z | V z ≤ c} ∩ {z | a ≤ V z}
  have hS : IsCompact S := hc.inter_right (isClosed_le continuous_const (continuous_V hd))
  let g := fun w : State n × State n => -drift φ k D w.1 w.2
  have hg : Continuous g := ((cont_velocity hf hD).comp
    (continuous_fst.prodMk (hk.comp (continuous_fst.sub continuous_snd)))).neg
  have hpos (w : State n × State n) (hw : w ∈ S ×ˢ {0}) : 0 < g w := by
    obtain ⟨z, e⟩ := w
    have he : e = 0 := hw.2
    have hz : z ≠ 0 := by
      intro heq
      have hza : a ≤ V z := hw.1.2
      rw [heq, hzero] at hza
      exact ha.not_ge hza
    simpa only [g, drift, he, sub_zero, neg_pos] using (hs z hw.1.1 hz).2
  obtain ⟨b, hb, hm⟩ := (hS.prod isCompact_singleton).exists_forall_le' hg.continuousOn hpos
  obtain ⟨A, B, _, hB, hA, h0, ht⟩ := generalized_tube_lemma hS
    (isCompact_singleton (x := (0 : State n)))
    (isOpen_lt (continuous_const (y := b / 2)) hg)
    (fun w hw => (half_lt_self hb).trans_le (hm w hw))
  obtain ⟨δ, hδ, hd'⟩ := Metric.isOpen_iff.mp hB 0 (h0 rfl)
  refine ⟨δ, hδ, b / 2, half_pos hb, fun z e hz hc he => ?_⟩
  have hlt : b / 2 < -drift φ k D z e :=
    ht (show (z, e) ∈ A ×ˢ B from ⟨hA ⟨hc, hz⟩, hd' (by simpa using he)⟩)
  linarith only [hlt]

omit [PseudoMetricSpace U] in
private theorem small_level (h : StrictSublevel φ k V D c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a > 0, a ≤ c ∧ ∀ z, V z < a → ‖z‖ < ρ := by
  obtain ⟨hc, _, _, hd, _, hcompact, hs⟩ := h
  obtain ⟨b, hb, hmin⟩ := (hcompact.inter_right
    (isClosed_le (continuous_const (y := ρ)) continuous_norm)).exists_forall_le'
      (continuous_V hd).continuousOn (a := 0)
      (fun z hz => (hs z hz.1 (norm_pos_iff.mp (hρ.trans_le hz.2))).1)
  refine ⟨min c b, lt_min hc hb, min_le_left _ _, fun z hz => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hz
  exact lt_of_not_ge fun hn => h₂.not_ge (hmin z ⟨h₁.le, hn⟩)

private theorem drift_bound (h : StrictSublevel φ k V D c)
    (hf : Continuous (Function.uncurry φ)) (hk : Continuous k) (hR : 0 < R) :
    ∃ M > 0, ∀ z e, V z ≤ c → drift φ (saturated k R) D z e ≤ M := by
  obtain ⟨_, _, _, _, hD, hc, _⟩ := h
  have hs := (isCompact_closedBall (0 : State n) R).image hk
  obtain ⟨B, hb⟩ := (hc.prod hs).exists_bound_of_continuousOn (cont_velocity hf hD).continuousOn
  refine ⟨|B| + 1, by positivity, fun z e hz => ?_⟩
  have hu := hb (z, saturated k R (z - e)) ⟨hz, clip R (z - e), clip_mem hR _, rfl⟩
  exact (le_abs_self _).trans (hu.trans ((le_abs_self B).trans (le_add_of_nonneg_right one_pos.le)))

private theorem attraction (h : StrictSublevel φ k V D c)
    (hf : Continuous (Function.uncurry φ)) (hk : Continuous k)
    (hx : IsObserver p ε φ x xhat (k ∘ xhat)) (hin : ∀ t ≥ 0, V (x t) < c)
    (he : Tendsto (fun t => x t - xhat t) atTop (𝓝 0)) :
    Tendsto (fun t => (x t, xhat t)) atTop (𝓝 0) := by
  have hd := drift_derivative h.2.2.2.1 hx
  have hlim : Tendsto x atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ρ hρ
    obtain ⟨a, ha, _, hsmall⟩ := small_level h hρ
    obtain ⟨δ, hδ, m, hm, hdrop⟩ := robust_descent h hf hk (half_pos ha)
    have hdec : ∀ᶠ t in atTop, a / 2 ≤ V (x t) →
        drift φ k D (x t) (x t - xhat t) ≤ -m := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), Metric.tendsto_nhds.mp he δ hδ] with t ht ht'
      rw [dist_zero_right] at ht'
      exact fun hv => hdrop _ _ hv (hin t ht).le ht'
    filter_upwards [eventually_small hd (half_lt_self ha) hm hdec] with t ht
    rw [dist_zero_right]
    exact hsmall _ ht
  have hhat : Tendsto xhat atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using hlim.sub he
  exact hlim.prodMk_nhds hhat

/-- Stability and local attraction of the pair (plant state, estimate).
The stability radius may depend on ε. -/
def AsymptoticallyStable (p : ℝ[X]) (ε : ℝ) (φ : State n → U → ℝ) (k : State n → U) : Prop :=
  IsObserver p ε φ 0 0 (fun _ => k 0) ∧
  (∀ ρ > 0, ∃ δ > 0, ∀ x xhat : ℝ → State n,
    IsObserver p ε φ x xhat (k ∘ xhat) → ‖(x 0, xhat 0)‖ < δ →
      ∀ t ≥ 0, ‖(x t, xhat t)‖ < ρ) ∧
  ∃ δ > 0, ∀ x xhat : ℝ → State n,
    IsObserver p ε φ x xhat (k ∘ xhat) → ‖(x 0, xhat 0)‖ < δ →
      Tendsto (fun t => (x t, xhat t)) atTop (𝓝 0)

omit [PseudoMetricSpace U] in
private theorem near_origin (h : StrictSublevel φ k V D c) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ z, ‖z‖ < δ → V z < a := by
  have hopen := isOpen_lt (continuous_V h.2.2.2.1) (continuous_const (y := a))
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa [h.2.1] using ha)
  exact ⟨δ, hδ, fun z hz => hb (by simpa using hz : z ∈ Metric.ball 0 δ)⟩

private theorem local_stability (h : StrictSublevel φ k V D c)
    (hf : Continuous (Function.uncurry φ)) (hk : Continuous k) {C : ℝ} (hC : 0 < C)
    (he : ∀ x xhat : ℝ → State n, IsObserver p ε φ x xhat (k ∘ xhat) →
      (∀ t ≥ 0, ‖x t - xhat t‖ ≤ C * ‖x 0 - xhat 0‖) ∧
      Tendsto (fun t => x t - xhat t) atTop (𝓝 0)) :
    AsymptoticallyStable p ε φ k := by
  have hstable (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ δ > 0, ∀ x xhat : ℝ → State n, IsObserver p ε φ x xhat (k ∘ xhat) →
        ‖(x 0, xhat 0)‖ < δ → ∀ t ≥ 0, ‖(x t, xhat t)‖ < ρ := by
    obtain ⟨a, ha, hac, hrad⟩ := small_level h (half_pos hρ)
    obtain ⟨δ, hδ, m, hm, hdrop⟩ := robust_descent h hf hk (half_pos ha)
    obtain ⟨d, hd, hv⟩ := near_origin h (half_pos ha)
    refine ⟨min d (min δ (ρ / 2) / (2 * C)), by positivity, ?_⟩
    intro x xhat hx hinit
    obtain ⟨hd', hr⟩ := lt_min_iff.mp hinit
    have hlow := hv _ ((norm_fst_le (x 0, xhat 0)).trans_lt hd')
    have herr (t : ℝ) (ht : 0 ≤ t) : ‖x t - xhat t‖ < δ ∧ ‖x t - xhat t‖ < ρ / 2 := by
      apply lt_min_iff.mp
      refine ((he x xhat hx).1 t ht).trans_lt (lt_of_le_of_lt ?_
        ((lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hr))
      have hsum := (norm_sub_le (x 0) (xhat 0)).trans
        (add_le_add (norm_fst_le (x 0, xhat 0)) (norm_snd_le (x 0, xhat 0)))
      linarith only [mul_le_mul_of_nonneg_left hsum hC.le]
    have htrap := trap (drift_derivative h.2.2.2.1 hx) le_rfl hlow (half_lt_self ha)
      (fun t ht hl hu => (hdrop _ _ hl (hu.trans hac) (herr t ht).1).trans
        (neg_nonpos.mpr hm.le))
    intro t ht
    have hxt := hrad _ (htrap t ht)
    rw [Prod.norm_def]
    refine max_lt (hxt.trans (half_lt_self hρ)) ?_
    have hhat := norm_le_norm_sub_add (xhat t) (x t)
    rw [norm_sub_rev] at hhat
    change ‖xhat t‖ < ρ
    linarith only [hhat, (herr t ht).2, hxt]
  obtain ⟨ρ, hρ, hnear⟩ := near_origin h h.1
  obtain ⟨δ, hδ, hstay⟩ := hstable ρ hρ
  refine ⟨?_, hstable, δ, hδ, fun x xhat hx h0 => ?_⟩
  · intro t _
    simp only [Pi.zero_apply, h.2.2.1, sub_self, zero_smul, add_zero]
    exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
  · exact attraction h hf hk hx (fun t ht => hnear _
      ((norm_fst_le (x t, xhat t)).trans_lt (hstay x xhat hx h0 t ht))) (he x xhat hx).2

-- At any fixed positive time, the fast exponential beats the entire peaking factor.
private theorem layer_time (n : ℕ) {r T δ : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hδ : 0 < δ) (C B : ℝ) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₁, C * (B / ε ^ n) * Real.exp (-(r / ε) * T) < δ := by
  have ht : Tendsto (fun ε : ℝ => C * (B / ε ^ n) * Real.exp (-(r / ε) * T))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (r * T) (mul_pos hr hT)).comp
      tendsto_inv_nhdsGT_zero).const_mul (C * B)
    rw [mul_zero] at h
    refine h.congr fun ε => ?_
    simp only [Function.comp_apply, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
    ring_nf
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually_lt_const hδ)

private theorem saturation_radius (h : StrictSublevel φ k V D c) (hk : LocallyLipschitz k) :
    ∃ R > 0, EqOn (saturated k R) k {z | V z ≤ c} ∧ IsCompact (range (saturated k R)) ∧
      StrictSublevel φ (saturated k R) V D c := by
  obtain ⟨hc, h0, heq, hd, hD, hcompact, hstrict⟩ := h
  obtain ⟨B, hb⟩ := hcompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := |B| + 1
  have hR : 0 < R := by unfold R; positivity
  have hsame : EqOn (saturated k R) k {z | V z ≤ c} := by
    intro z hz
    have hz' : ‖z‖ ≤ R :=
      (hb z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
    exact congrArg k (clip_eq hz')
  have hran : range (saturated k R) = k '' Metric.closedBall 0 R := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨clip R z, clip_mem hR _, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact ⟨z, congrArg k (clip_eq hz)⟩
  refine ⟨R, hR, hsame, hran.symm ▸ (isCompact_closedBall _ _).image hk.continuous,
    hc, h0, ?_, hd, hD, hcompact, ?_⟩
  · rw [hsame (show (0 : State n) ∈ {z | V z ≤ c} by simpa [h0] using hc.le)]
    exact heq
  · intro z hz hn
    rw [hsame (show z ∈ {z | V z ≤ c} from hz)]
    exact hstrict z hz hn

omit [PseudoMetricSpace U] in
private theorem compact_margin (h : StrictSublevel φ k V D c)
    {K : Set (State n)} (hK : IsCompact K) (hi : K ⊆ {z | V z < c})
    {M : ℝ} (hM : 0 < M) :
    ∃ a ∈ Ioo 0 c, ∃ T > 0, ∀ z ∈ K, V z + M * T < a := by
  obtain ⟨d, hd, hm⟩ := hK.exists_forall_le'
    ((continuous_const (y := c)).sub (continuous_V h.2.2.2.1)).continuousOn (a := 0)
    (fun z hz => sub_pos.mpr (hi hz))
  obtain ⟨a, ha, hac⟩ := exists_between (max_lt h.1 (show c - d < c by linarith))
  obtain ⟨ha0, hda⟩ := max_lt_iff.mp ha
  refine ⟨a, ⟨ha0, hac⟩, (a - (c - d)) / 2 / M, by positivity, fun z hz => ?_⟩
  rw [mul_div_cancel₀ _ hM.ne']
  have hgap : d ≤ c - V z := hm z hz
  linarith only [hgap, hda]

/-- Semiglobal recovery with an explicit plant confinement set. For each
permitted ε the closed loop is forward complete, the origin is asymptotically
stable and every trajectory from K × Kobs converges without leaving the plant
sublevel. Only the plant is required to stay inside the sublevel. -/
def RecoversOn (p : ℝ[X]) (φ : State n → U → ℝ) (k : State n → U)
    (K Kobs Ω : Set (State n)) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    AsymptoticallyStable p ε φ k ∧
    (∀ a b, ∃ x xhat : ℝ → State n, x 0 = a ∧ xhat 0 = b ∧
      IsObserver p ε φ x xhat (k ∘ xhat)) ∧
    ∀ x xhat : ℝ → State n, IsObserver p ε φ x xhat (k ∘ xhat) →
      x 0 ∈ K → xhat 0 ∈ Kobs →
      (∀ t ≥ 0, x t ∈ Ω) ∧ Tendsto (fun t => (x t, xhat t)) atTop (𝓝 0)

/-- Khalil–Esfandiari recovery on a compact strict sublevel. Choose the
saturation box before ε. A finite bound on the saturated drift gives a common
time T > 0 during which the plant stays strictly below the outer level.
After T the fast error is small enough to prevent any upward crossing. -/
theorem semiglobal_recovery (hm : p.Monic) (hd : p.natDegree = n + 1)
    (hp : IsHurwitzPoly p) (hφ : UniformLipschitz φ L)
    (hf : LocallyLipschitz (Function.uncurry φ)) (hk : LocallyLipschitz k)
    (h : StrictSublevel φ k V D c) {K Kobs : Set (State n)}
    (hK : IsCompact K) (hobs : IsCompact Kobs) (hi : K ⊆ {z | V z < c}) :
    ∃ R > 0, EqOn (saturated k R) k {z | V z ≤ c} ∧ IsCompact (range (saturated k R)) ∧
      RecoversOn p φ (saturated k R) K Kobs {z | V z < c} := by
  obtain ⟨R, hR, hsame, hcompact, hsat⟩ := saturation_radius h hk
  have hκ : Continuous (saturated k R) := hk.continuous.comp (clip_lipschitz hR).continuous
  obtain ⟨M, hM, hbound⟩ := drift_bound h hf.continuous hk.continuous hR
  obtain ⟨a, ha, T, hT, hmargin⟩ := compact_margin h hK hi hM
  obtain ⟨δ, hδ, m, hm', hdrop⟩ := robust_descent hsat hf.continuous hκ ha.1
  obtain ⟨ε₀, hε₀, C, hC, r, hr, hest⟩ := exponential_decay hm hd hp hφ
  obtain ⟨B, hB⟩ := (hK.prod hobs).exists_bound_of_continuousOn
    (continuous_fst.sub continuous_snd).continuousOn
  obtain ⟨ε₁, hε₁, hsmall⟩ := layer_time n hr hT hδ C B
  refine ⟨R, hR, hsame, hcompact, min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
  rintro ε ⟨he, hε⟩
  obtain ⟨he₀, he₁⟩ := le_min_iff.mp hε
  have hdec := hest ε ⟨he, he₀⟩
  have hrate : 0 < r / ε := div_pos hr he
  have hlim (x xhat : ℝ → State n) (hx : IsObserver p ε φ x xhat (saturated k R ∘ xhat)) :
      Tendsto (fun t => x t - xhat t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono (hdec x xhat _ hx)) ?_
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))).const_mul
        (C * (‖x 0 - xhat 0‖ / ε ^ n))
  refine ⟨local_stability hsat hf.continuous hκ (C := C / ε ^ n) (by positivity) ?_, ?_, ?_⟩
  · intro x xhat hx
    refine ⟨fun t ht => (hdec x xhat _ hx t ht).trans ?_, hlim x xhat hx⟩
    have hle := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht)
    exact (mul_le_of_le_one_right (by positivity) hle).trans_eq (by ring)
  · intro z w
    obtain ⟨x, xhat, hx, hh, hsol, _⟩ := saturated_well_posed p ε hφ hf hk hR z w
    exact ⟨x, xhat, hx, hh, hsol⟩
  · intro x xhat hx h0 hh
    have hdv := drift_derivative hsat.2.2.2.1 hx
    have hfast := initial_layer hdv hM.le (hmargin _ h0) hT.le
      (fun _ _ hv => hbound _ _ (hv.trans ha.2).le)
    have herr (t : ℝ) (ht : T ≤ t) : ‖x t - xhat t‖ < δ := by
      refine (hdec x xhat _ hx t (hT.le.trans ht)).trans_lt (lt_of_le_of_lt ?_
        (hsmall ε ⟨he, he₁⟩))
      have hb : ‖x 0 - xhat 0‖ ≤ B := hB (x 0, xhat 0) ⟨h0, hh⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb
        (pow_pos he _).le) hC.le) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hrate.le)))
        (Real.exp_pos _).le (mul_nonneg hC.le (div_nonneg ((norm_nonneg _).trans hb)
          (pow_pos he _).le))
    have hlate := trap hdv hT.le (hfast T (right_mem_Icc.mpr hT.le)) ha.2
      (fun t ht hl hu => (hdrop _ _ hl hu (herr t ht)).trans (neg_nonpos.mpr hm'.le))
    have hin (t : ℝ) (ht : 0 ≤ t) : V (x t) < c := by
      rcases le_total t T with h' | h'
      · exact (hfast t ⟨ht, h'⟩).trans ha.2
      · exact hlate t h'
    exact ⟨hin, attraction hsat hf.continuous hκ hx hin (hlim x xhat hx)⟩

/-- Region formulation. A nominal Lyapunov function exhausts the region by
compact strict sublevels. Maximizing V on K ∪ {0} selects one level before
the saturation radius and the gain threshold are chosen. -/
theorem semiglobal_recovery_in_region (hm : p.Monic) (hd : p.natDegree = n + 1)
    (hp : IsHurwitzPoly p) (hφ : UniformLipschitz φ L)
    (hf : LocallyLipschitz (Function.uncurry φ)) (hk : LocallyLipschitz k)
    {basin : Set (State n)} (h0 : 0 ∈ basin)
    (hex : ∀ z ∈ basin, ∃ c, V z < c ∧ StrictSublevel φ k V D c ∧ {w | V w ≤ c} ⊆ basin)
    {K Kobs : Set (State n)} (hK : IsCompact K) (hobs : IsCompact Kobs) (hi : K ⊆ basin) :
    ∃ c, K ⊆ {z | V z < c} ∧ {z | V z ≤ c} ⊆ basin ∧
      ∃ R > 0, EqOn (saturated k R) k {z | V z ≤ c} ∧ IsCompact (range (saturated k R)) ∧
        RecoversOn p φ (saturated k R) K Kobs {z | V z < c} := by
  obtain ⟨_, _, h, _⟩ := hex 0 h0
  obtain ⟨z, hz, hmax⟩ := (hK.insert 0).exists_isMaxOn (insert_nonempty _ _)
    (continuous_V h.2.2.2.1).continuousOn
  obtain ⟨c, hc, hstrict, hsub⟩ := hex z (insert_subset h0 hi hz)
  have hlevel : K ⊆ {w | V w < c} := fun w hw =>
    (isMaxOn_iff.mp hmax w (mem_insert_of_mem _ hw)).trans_lt hc
  exact ⟨c, hlevel, hsub, semiglobal_recovery hm hd hp hφ hf hk hstrict hK hobs hlevel⟩

end Feedback

end

end ControlPaperLib.Estimation.HighGain
