import Mathlib
import ControlPaperLib.Foundations.WonhamMultiInput
import ControlPaperLib.Foundations.ContinuousDependence
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.DigitalImplementation.Assumptions
import ControlPaperLib.DigitalImplementation.PredictorL2Feedback

/-! # Bounded stabilization of continuous-time linear systems

Each layer damps one zero mode or a conjugate pair of imaginary modes.
A smaller inner feedback acts as a disturbance until the layer is linear.
The trace decreases by one per step, while all new poles have real part
at least -1. This bounds the recursion even for defective eigenvalues.

References: A. R. Teel, Systems & Control Letters 18 (1992), 165–171.
H. J. Sussmann, E. D. Sontag and Y. Yang, IEEE TAC 39 (1994), 2411–2425.
-/

set_option autoImplicit false

namespace ControlPaperLib.DigitalImplementation
noncomputable section

open Matrix Set Filter ControlPaperLib.Foundations ControlPaperLib.Stability
open scoped NNReal Topology

variable {n m : ℕ}

local notation "ι" => (algebraMap ℝ ℂ)
local notation "X" n:max => (Fin n → ℝ)
local notation "Mat" n:max m:max => Matrix (Fin n) (Fin m) ℝ

/-- Global asymptotic stability with forward completeness and uniqueness on
the nonnegative time axis. -/
def IsGloballyAsymptoticallyStable (f : X n → X n) : Prop :=
  f 0 = 0 ∧ IsLyapunovStable f ∧
  (∀ a, ∃ x, IsGlobalForwardSolution f a x ∧
    ∀ y, IsForwardSolutionIci f a y → EqOn y x (Ici 0)) ∧
  ∀ a x, IsForwardSolutionIci f a x → Tendsto x atTop (𝓝 0)

/-- Gains and symmetric actuator limits, from the outermost to the innermost. -/
def nestedSatFeedback : List (ℝ≥0 × Mat m n) → X n → X m
  | [], _ => 0
  | (r, K) :: ks, x =>
    clampSatVec (fun _ => InputSaturationSpec.symmetric r r.coe_nonneg)
      (nestedSatFeedback ks x - K *ᵥ x)

private theorem unique_forward {f : X n → X n} {L : ℝ≥0} (hf : LipschitzWith L f)
    {a : X n} {x y : ℝ → X n} (hx : IsForwardSolutionIci f a x)
    (hy : IsForwardSolutionIci f a y) : EqOn x y (Ici 0) := by
  intro t ht
  have sub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  exact forward_solution_unique (hf.lipschitzOnWith (s := univ))
    (x := x) (y := y) (T := t) ⟨hx.1, fun s hs => (hx.2 s (sub hs)).mono sub⟩
    ⟨hy.1, fun s hs => (hy.2 s (sub hs)).mono sub⟩
    (fun _ _ => trivial) (fun _ _ => trivial) (right_mem_Icc.mpr ht)

/-- Uniform time steps are possible because the radius of the Picard ball
can grow with the norm of the vector field at the centre. -/
private theorem complete_forward {f : X n → X n} {L : ℝ≥0} (hf : LipschitzWith L f)
    (a : X n) : ∃ x, IsGlobalForwardSolution f a x ∧
      ∀ y, IsForwardSolutionIci f a y → EqOn y x (Ici 0) := by
  let δ := ((L : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have step (t : ℝ) (b : X n) : ∃ y : ℝ → X n, y t = b ∧
      ∀ s ∈ Icc t (t + δ), HasDerivWithinAt y (f (y s)) (Icc t (t + δ)) s := by
    let t₀ : Icc t (t + δ) := ⟨t, left_mem_Icc.mpr (by linarith)⟩
    have hp : IsPicardLindelof (fun _ => f) t₀ b ‖f b‖₊ 0 ((L + 1) * ‖f b‖₊) L := by
      apply IsPicardLindelof.of_time_independent _ hf.lipschitzOnWith
      · change _ * max (t + δ - t) (t - t) ≤ _
        rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le]
        simp only [NNReal.coe_zero, sub_zero, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
        rw [mul_right_comm, show ((L : ℝ) + 1) * δ = 1 from mul_inv_cancel₀ (by positivity),
          one_mul]
      · intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        calc
          ‖f z‖ ≤ ‖f z - f b‖ + ‖f b‖ := norm_le_norm_sub_add _ _
          _ ≤ L * ‖f b‖ + ‖f b‖ := add_le_add_left
            ((hf.norm_sub_le z b).trans (mul_le_mul_of_nonneg_left hz L.coe_nonneg)) _
          _ = _ := by simp [add_mul]
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have seg (k : ℕ) : ∃ x, IsForwardSolutionOn f a (Icc 0 (k * δ)) x := by
    induction k with
    | zero =>
      obtain ⟨x, hx, dx⟩ := step 0 a
      simp only [Nat.cast_zero, zero_mul]
      have sub : Icc 0 0 ⊆ Icc 0 (0 + δ) := Icc_subset_Icc le_rfl (by linarith)
      exact ⟨x, hx, fun s hs => (dx s (sub hs)).mono sub⟩
    | succ k ih =>
      obtain ⟨x, hx, dx⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      let t := k * δ
      have ht : 0 ≤ t := by unfold t; positivity
      obtain ⟨y, hy, dy⟩ := step t (x t)
      let z (s : ℝ) := if s ≤ t then x s else y s
      have zx : EqOn z x (Icc 0 t) := fun _ hs => ite_eq_left hs.2
      have zy : EqOn z y (Icc t (t + δ)) := by
        intro s hs
        rcases hs.1.eq_or_lt with h | h
        · subst s; simp [z, hy]
        · exact ite_eq_right h.not_ge
      have d₁ (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt z (f (z s)) (Icc 0 t) s := by
        rw [zx hs]
        exact (dx s hs).congr_of_mem (fun _ hu => zx hu) hs
      have d₂ (s) (hs : s ∈ Icc t (t + δ)) : HasDerivWithinAt z (f (z s)) (Icc t (t+δ)) s := by
        rw [zy hs]
        exact (dy s hs).congr_of_mem (fun _ hu => zy hu) hs
      refine ⟨z, (zx (left_mem_Icc.mpr ht)).trans hx, fun s hs => ?_⟩
      rcases lt_trichotomy s t with h | h | h
      · exact (d₁ s ⟨hs.1, h.le⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Iio t, Iio_mem_nhds h, fun _ hu => ⟨hu.2.1, le_of_lt hu.1⟩⟩)
      · subst s
        exact ((d₁ t ⟨ht, le_rfl⟩).union (d₂ t ⟨le_rfl, hs.2⟩)).mono
          (fun u hu => (le_total u t).imp (fun l => ⟨hu.1, l⟩) (fun l => ⟨l, hu.2⟩))
      · exact (d₂ s ⟨h.le, hs.2⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Ioi t, Ioi_mem_nhds h, fun _ hu => ⟨le_of_lt hu.1, hu.2.2⟩⟩)
  choose x hx using seg
  have cover (t : ℝ) : ∃ k : ℕ, t < k * δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
    exact ⟨k, (div_lt_iff₀ hδ).mp hk⟩
  choose k hk using cover
  let y (t : ℝ) := x (k t) t
  have agree (j : ℕ) : EqOn y (x j) (Icc 0 (j * δ)) := by
    intro t ht
    have sub (i : ℕ) (hi : t ≤ i * δ) : IsForwardSolutionOn f a (Icc 0 t) (x i) :=
      ⟨(hx i).1, fun s hs => ((hx i).2 s ⟨hs.1, hs.2.trans hi⟩).mono
        (Icc_subset_Icc le_rfl hi)⟩
    exact forward_solution_unique (hf.lipschitzOnWith (s := univ))
      (sub (k t) (hk t).le) (sub j ht.2) (fun _ _ => trivial) (fun _ _ => trivial)
      (right_mem_Icc.mpr ht.1)
  have hy : IsForwardSolutionIci f a y := by
    refine ⟨(hx (k 0)).1, fun t ht => ?_⟩
    have mem : t ∈ Icc 0 (k t * δ) := ⟨ht, (hk t).le⟩
    rw [agree _ mem]
    exact (((hx _).2 t mem).congr_of_mem (fun _ hu => agree _ hu) mem).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio _, Iio_mem_nhds (hk t), fun _ hu => ⟨hu.2, le_of_lt hu.1⟩⟩)
  exact ⟨y, isGlobalForwardSolution_iff_ici.mpr hy, fun _ h => unique_forward hf h hy⟩

section Obstruction

variable {A : Mat n n} {B : Mat n m} {z : ℂ}

private theorem left_row (hz : (A.charpoly.map ι).IsRoot z) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ w ᵥ* A.map ι = z • w := by
  rw [← Matrix.charpoly_map, ← charpoly_transpose, ← charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  exact ⟨w, hw.2, by simpa only [toLin'_apply, mulVec_transpose] using hw.apply_eq_smul⟩

private def projection (w : Fin n → ℂ) : X n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => w ⬝ᵥ (ι ∘ x)
      map_add' := by
        intro x y
        change w ⬝ᵥ (ι ∘ (x + y)) = _ + _
        rw [show ι ∘ (x + y) = ι ∘ x + ι ∘ y by ext i; simp, dotProduct_add]
      map_smul' := by
        intro r x
        change w ⬝ᵥ (ι ∘ (r • x)) = r • (w ⬝ᵥ (ι ∘ x))
        rw [show ι ∘ (r • x) = (r : ℂ) • (ι ∘ x) by ext i; simp,
          dotProduct_smul, Complex.real_smul, smul_eq_mul] }

private theorem project_action (w : Fin n → ℂ) (x : X m) :
    projection w (B *ᵥ x) = projection (w ᵥ* B.map ι) x := by
  change w ⬝ᵥ (ι ∘ (B *ᵥ x)) = _
  rw [show ι ∘ (B *ᵥ x) = B.map ι *ᵥ (ι ∘ x) from funext (RingHom.map_mulVec ι B x),
    dotProduct_mulVec]
  rfl

private theorem projection_growth (v u z : ℂ) (hz : 0 < z.re) {R : ℝ} (hu : ‖u‖ ≤ R) :
    -(2 * inner ℝ v (z * v + u)) ≤ z.re * ((R / z.re) ^ 2 - ‖v‖ ^ 2) := by
  have he : inner ℝ v (z * v) = z.re * ‖v‖ ^ 2 := by
    rw [real_inner_eq_re_inner ℂ, ← smul_eq_mul, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h := norm_inner_le_norm (𝕜 := ℝ) v u
  rw [Real.norm_eq_abs] at h
  have h' := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg v)))).1
  rw [inner_add_right, he]
  have hr : z.re * (R / z.re) = R := mul_div_cancel₀ R hz.ne'
  linarith only [h', mul_nonneg hz.le (sq_nonneg (‖v‖ - R / z.re)),
    congrArg (fun x => ‖v‖ * x) hr]

/-- A single initial condition defeats every admissible input. No regularity
of the input is used beyond the stated forward differential equation. -/
theorem unstable_eigenvalue_obstruction (A : Mat n n) (B : Mat n m)
    (hz : (A.charpoly.map ι).IsRoot z) (hp : 0 < z.re) (M : ℝ) (hM : 0 ≤ M) :
    ∃ a : X n, ∀ (u : ℝ → X m) (x : ℝ → X n),
      (∀ t ≥ 0, ∀ i, IsWithinSaturation (InputSaturationSpec.symmetric M hM) (u t i)) →
      IsControlledSolutionIci (fun y v => A *ᵥ y + B *ᵥ v) u a x →
      ¬ Tendsto x atTop (𝓝 0) := by
  obtain ⟨w, hw, he⟩ := left_row hz
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  let P := projection w
  let Q := projection (w ᵥ* B.map ι)
  let R := ‖Q‖ * M
  let r := R / z.re
  have hr : 0 ≤ r := by unfold r R; positivity
  let b : X n := Pi.single i 1
  have hb : P b ≠ 0 := by
    change w ⬝ᵥ (ι ∘ b) ≠ 0
    rw [show ι ∘ b = Pi.single i (1 : ℂ) by
      funext j; by_cases h : j = i <;> simp [b, h], dotProduct_single, mul_one]
    exact hi
  let a := ((r + 1) / ‖P b‖) • b
  have ha : ‖P a‖ = r + 1 := by
    unfold a
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb)]
  refine ⟨a, fun u x hu hx ht => ?_⟩
  have lim : Tendsto (fun t => ‖P (x t)‖) atTop (𝓝 0) := by
    simpa using ((P.continuous.tendsto _).comp ht).norm
  obtain ⟨t, ht₀, ht₁⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim.eventually_lt_const (show 0 < r + 1 by positivity))).exists
  let V (s : ℝ) := r ^ 2 - ‖P (x s)‖ ^ 2
  let d (s : ℝ) := -(2 * inner ℝ (P (x s)) (z * P (x s) + Q (u s)))
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt V (d s) (Icc 0 t) s := by
    have hs' : HasDerivWithinAt (fun l => P (x l)) (z * P (x s) + Q (u s)) (Ici 0) s := by
      have h := P.hasFDerivAt.comp_hasDerivWithinAt s (hx.2 s hs.1)
      have e : P (A *ᵥ x s) = z * P (x s) := by
        rw [show P = projection w from rfl, project_action, he]
        exact smul_dotProduct z w (ι ∘ x s)
      rw [map_add, e, show P (B *ᵥ u s) = Q (u s) from project_action w _] at h
      exact h
    exact (hs'.norm_sq.const_sub _).mono Icc_subset_Ici_self
  have hbound (s) (hs : s ∈ Icc 0 t) : d s ≤ z.re * V s := by
    have us : ‖u s‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr fun j =>
      (Real.norm_eq_abs _).trans_le (abs_le.mpr (hu s hs.1 j))
    exact projection_growth _ _ _ hp ((Q.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left us (norm_nonneg _)))
  have h := exp_decay_on_Icc hd hbound t (right_mem_Icc.mpr ht₀)
  have h₀ : V 0 ≤ 0 := by unfold V; rw [hx.1, ha]; nlinarith
  have h₁ : V t ≤ V 0 := h.trans (by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ z.re * (t - 0)))) h₀])
  unfold V at h₁
  rw [hx.1, ha] at h₁
  nlinarith [norm_nonneg (P (x t))]

end Obstruction

section SpectralStep

variable {A : Mat n n} {B : Mat n m} {p q : X n} {ω D : ℝ} {j : Fin m}

private def CriticalPBH (A : Mat n n) (B : Mat n m) : Prop :=
  ∀ (z : ℂ) (w : Fin n → ℂ), z.re = 0 → w ≠ 0 →
    w ᵥ* A.map ι = z • w → w ᵥ* B.map ι ≠ 0

private def InStrip (A : Mat n n) (D : ℝ) : Prop :=
  ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → -D ≤ z.re ∧ z.re ≤ 0

private theorem pbh_feedback (h : CriticalPBH A B) (K : Mat m n) :
    CriticalPBH (A - B * K) B := by
  intro z w hz hw he hb
  rw [Matrix.map_sub _ (map_sub ι), Matrix.map_mul, vecMul_sub, ← vecMul_vecMul, hb,
    zero_vecMul, sub_zero] at he
  exact h z w hz hw he hb

private theorem trace_floor (h : InStrip A D) (hd : 1 ≤ D) :
    -(n : ℝ) * D ≤ A.trace := by
  let s := (A.map ι).charpoly.roots
  have hc : s.card ≤ n := by simpa [s] using (A.map ι).charpoly.card_roots'
  have he : A.trace = (s.map Complex.reAddGroupHom).sum := by
    rw [← map_multiset_sum]
    change _ = Complex.reAddGroupHom (A.map ι).charpoly.roots.sum
    rw [← Matrix.trace_eq_sum_roots_charpoly]
    simp [Matrix.trace]
  have hb : ∀ x ∈ s.map Complex.reAddGroupHom, -D ≤ x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact (h z (by rw [← Matrix.charpoly_map]; exact Polynomial.isRoot_of_mem_roots hz)).1
  rw [he]
  apply le_trans _ (Multiset.card_nsmul_le_sum hb)
  rw [Multiset.card_map, nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (s.card : ℝ) ≤ n)
    (show 0 ≤ D by linarith)]

private structure Mode (A : Mat n n) (B : Mat n m) (j : Fin m) (ω : ℝ) (p q : X n) : Prop where
  first : p ᵥ* A = (-ω) • q
  second : q ᵥ* A = ω • p
  realAxis : ω = 0 → q = 0
  unit : p ⬝ᵥ B.col j = 1
  zero : q ⬝ᵥ B.col j = 0

private theorem find_mode (hc : CriticalPBH A B) (hs : InStrip A D)
    (ha : ¬ IsHurwitzPoly A.charpoly) :
    ∃ j ω p q, Mode A B j ω p q := by
  obtain ⟨z, hz, hz₀⟩ : ∃ z, (A.charpoly.map ι).IsRoot z ∧ z.re = 0 := by
    by_contra! h
    exact ha ⟨A.charpoly_monic.ne_zero, fun z hz => lt_of_le_of_ne (hs z hz).2 (h z hz)⟩
  obtain ⟨w, hw, he⟩ := left_row hz
  obtain ⟨j, hj⟩ : ∃ j, (w ᵥ* B.map ι) j ≠ 0 :=
    Function.ne_iff.mp (hc z w hz₀ hw he)
  let v := ((w ᵥ* B.map ι) j)⁻¹
  let u := v • w
  have hu : u ᵥ* A.map ι = z • u := by rw [show u = v • w from rfl, smul_vecMul, he, smul_comm]
  have hb : (u ᵥ* B.map ι) j = 1 := by
    rw [show u = v • w from rfl, smul_vecMul, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hj
  let r := Complex.re ∘ u
  let s := Complex.im ∘ u
  have hr : r ᵥ* A = (-z.im) • s := by
    funext i
    have e := congrArg Complex.re (congrFun hu i)
    simpa [vecMul_apply, dotProduct, Complex.re_sum, Matrix.col, hz₀, r, s] using e
  have hi : s ᵥ* A = z.im • r := by
    funext i
    have e := congrArg Complex.im (congrFun hu i)
    simpa [vecMul_apply, dotProduct, Complex.im_sum, Matrix.col, hz₀, r, s] using e
  have hrb : r ⬝ᵥ B.col j = 1 := by
    simpa [vecMul_apply, dotProduct, Complex.re_sum, Matrix.col, r] using congrArg Complex.re hb
  have hib : s ⬝ᵥ B.col j = 0 := by
    simpa [vecMul_apply, dotProduct, Complex.im_sum, Matrix.col, s] using congrArg Complex.im hb
  by_cases h : z.im = 0
  · exact ⟨j, 0, r, 0, by simpa [h] using hr, by simp, fun _ => rfl, hrb, by simp⟩
  · exact ⟨j, z.im, r, s, hr, hi, fun e => (h e).elim, hrb, hib⟩

private def gain (j : Fin m) (p : X n) : Mat m n := vecMulVec (Pi.single j 1) p

private theorem gain_action (x : X n) : gain j p *ᵥ x = Pi.single j (p ⬝ᵥ x) := by
  rw [gain, vecMulVec_mulVec]
  funext i
  by_cases h : i = j <;> simp [h]

private theorem Mode.trace_drop (h : Mode A B j ω p q) :
    (A - B * gain j p).trace = A.trace - 1 := by
  rw [gain, mul_vecMulVec, mulVec_single_one, trace_sub, trace_vecMulVec, dotProduct_comm, h.unit]

private theorem oscillator_roots {z : ℂ} (h : z*z + z + (ω : ℂ)*(ω : ℂ) = 0) :
    -1 ≤ z.re ∧ z.re ≤ 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hr hi
  have e : z.im * (2 * z.re + 1) = 0 := by linarith
  rcases mul_eq_zero.mp e with e | e
  · rw [e] at hr
    constructor <;> nlinarith [sq_nonneg ω]
  · constructor <;> linarith

private theorem mapped_pair (M : Mat n n) (r : X n) (v : Fin n → ℂ) :
    (ι ∘ r) ⬝ᵥ (M.map ι *ᵥ v) = (ι ∘ (r ᵥ* M)) ⬝ᵥ v := by
  rw [dotProduct_mulVec, show ι ∘ (r ᵥ* M) = (ι ∘ r) ᵥ* M.map ι from
    funext (RingHom.map_vecMul ι M r)]

/-- A new pole is either inherited or a root of the damped oscillator.
The argument uses a right eigenvector only for the pole being inspected. -/
private theorem Mode.strip (h : Mode A B j ω p q) (hs : InStrip A D) (hd : 1 ≤ D) :
    InStrip (A - B * gain j p) D := by
  intro z hz
  let M := A - B * gain j p
  have hv : Module.End.HasEigenvalue (M.map ι).toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', Matrix.charpoly_map]
    exact hz
  obtain ⟨v, hv⟩ := hv.exists_hasEigenvector
  have ev : M.map ι *ᵥ v = z • v := hv.apply_eq_smul
  let a := (ι ∘ p) ⬝ᵥ v
  let b := (ι ∘ q) ⬝ᵥ v
  by_cases ha : a = 0
  · have hmap : M.map ι = A.map ι - vecMulVec (ι ∘ (B.col j)) (ι ∘ p) := by
      unfold M gain
      rw [mul_vecMulVec, mulVec_single_one, Matrix.map_sub _ (map_sub ι)]
      congr 1
      ext i k
      simp [vecMulVec_apply]
    have ea : A.map ι *ᵥ v = z • v := by
      rw [hmap, sub_mulVec, vecMulVec_mulVec, show (ι ∘ p) ⬝ᵥ v = 0 from ha,
        MulOpposite.op_zero, zero_smul, sub_zero] at ev
      exact ev
    apply hs
    rw [← Matrix.charpoly_map, ← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr ea, hv.2⟩
  have ep : p ᵥ* M = (-ω) • q - p := by
    unfold M gain
    rw [mul_vecMulVec, mulVec_single_one, vecMul_sub, vecMul_vecMulVec, h.unit, one_smul, h.first]
  have eq : q ᵥ* M = ω • p := by
    unfold M gain
    rw [mul_vecMulVec, mulVec_single_one, vecMul_sub, vecMul_vecMulVec, h.zero, zero_smul,
      sub_zero, h.second]
  have e₁ : z * a = -(ω : ℂ) * b - a := by
    have e := mapped_pair M p v
    rw [ev, dotProduct_smul, ep,
      show ι ∘ ((-ω) • q - p) = -(ω : ℂ) • (ι ∘ q) - (ι ∘ p) by funext i; simp,
      sub_dotProduct, smul_dotProduct] at e
    exact e
  have e₂ : z * b = (ω : ℂ) * a := by
    have e := mapped_pair M q v
    rw [ev, dotProduct_smul, eq,
      show ι ∘ (ω • p) = (ω : ℂ) • (ι ∘ p) by funext i; simp, smul_dotProduct] at e
    exact e
  have e : z*z + z + (ω : ℂ)*(ω : ℂ) = 0 := by
    apply mul_right_cancel₀ ha
    linear_combination z * e₁ - (ω : ℂ) * e₂
  exact ⟨(neg_le_neg hd).trans (oscillator_roots e).1, (oscillator_roots e).2⟩

end SpectralStep

section Capture

/-- A differentiable function with uniform descent above a level eventually
stays below it. We only need derivatives at strictly positive times. -/
private theorem eventually_below {V : ℝ → ℝ} {c b : ℝ} (hc : 0 < c)
    (hd : ∀ t > 0, ∃ d, HasDerivAt V d t ∧ (b ≤ V t → d ≤ -c)) :
    ∀ᶠ t in atTop, V t < b := by
  have cV : ContinuousOn V (Ioi 0) := fun t ht => by
    obtain ⟨_, h, _⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  have hit : ∃ a > 0, V a < b := by
    by_contra! h
    let W (t : ℝ) := V t + c*t
    have hW (t : ℝ) (ht : 0 < t) : ∃ d, HasDerivAt W d t ∧ d ≤ 0 := by
      obtain ⟨d, e, l⟩ := hd t ht
      exact ⟨_, e.add ((hasDerivAt_id' t).const_mul c), by linarith [l (h t ht)]⟩
    have ant : AntitoneOn W (Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      · exact fun t ht => (hW t ht).choose_spec.1.continuousAt.continuousWithinAt
      · exact fun t ht => (hW t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨d, e, l⟩ := hW t (interior_subset ht)
        rwa [e.deriv]
    obtain ⟨t, ht, hgt⟩ := exists_gt (max 1 ((W 1 - b) / c)) |>.imp
      (fun _ hmax => (max_lt_iff.mp hmax))
    have ht₀ : 0 < t := by linarith
    have h₁ : V t + c*t ≤ W 1 := ant (show 1 ∈ Ioi (0 : ℝ) by simp) ht₀ ht.le
    linarith [(div_lt_iff₀ hc).mp hgt, h t ht₀]
  obtain ⟨a, ha, hva⟩ := hit
  filter_upwards [eventually_ge_atTop a] with t ht
  by_contra! h
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (cV.mono (show Icc a t ⊆ Ioi 0 from fun _ hs => ha.trans_le hs.1))
  have hu' := h.trans (hm (right_mem_Icc.mpr ht))
  have hau : a < u := hu.1.lt_of_ne (fun he => by subst u; linarith)
  obtain ⟨d, e, l⟩ := hd u (ha.trans hau)
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp e).1.eventually_lt_const
    ((l hu').trans_lt (neg_neg_of_pos hc))
  obtain ⟨s, hs, hs'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hau)).and he).exists
  rw [slope_def_field] at hs'
  exact hs'.not_ge (div_nonneg_of_nonpos
    (sub_nonpos.mpr (hm (show s ∈ Icc a t from ⟨hs.1.le, hs.2.le.trans hu.2⟩)))
    (sub_nonpos.mpr hs.2.le))

private def satOne (x : ℝ) := clampSat (InputSaturationSpec.symmetric 1 zero_le_one) x

private theorem satOne_bounds {x r : ℝ} (hr : 1 ≤ r) (hx : |x| ≤ r) :
    x^2 ≤ r * x * satOne x ∧ satOne x ^ 2 ≤ x^2 := by
  change x^2 ≤ r * x * max (-1) (min 1 x) ∧ max (-1) (min 1 x) ^ 2 ≤ x^2
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    constructor <;> nlinarith [(abs_le.mp hx).2]
  rw [min_eq_right h]
  rcases le_total x (-1) with l | l
  · rw [max_eq_left l]
    constructor <;> nlinarith [(abs_le.mp hx).1]
  rw [max_eq_right l]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg x)], le_rfl⟩

private def radius (x y : ℝ) := Real.sqrt (1 + (x^2 + y^2))

private theorem radius_bounds (x y : ℝ) :
    1 ≤ radius x y ∧ |x| ≤ radius x y ∧ |y| ≤ radius x y ∧
    radius x y ^ 2 = 1 + (x^2 + y^2) := by
  have hs : radius x y ^ 2 = 1 + (x^2 + y^2) := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ radius x y := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, hs⟩
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · nlinarith [sq_abs x, sq_nonneg y]
  · nlinarith [sq_abs y, sq_nonneg x]

-- The cubic radial part controls the loss of damping at large amplitude.
-- The mixed term transfers dissipation to the other oscillator coordinate.
private def energy (ω x y : ℝ) := (1 + ω^2) * radius x y ^ 3 + 2 * ω * x * y

private theorem energy_bounds (ω x y : ℝ) :
    (1 + ω^2) * (1 + (x^2 + y^2)/2) ≤ energy ω x y ∧
    (x^2 + y^2 ≤ 1/64 → energy ω x y < (1 + ω^2) * (1 + 1/8)) := by
  obtain ⟨hr, _, _, he⟩ := radius_bounds x y
  have lo : 1 + (x^2 + y^2) ≤ radius x y ^ 3 := by
    nlinarith only [he, mul_le_mul_of_nonneg_right hr (sq_nonneg (radius x y))]
  have hi : radius x y ^ 3 ≤ (1 + (x^2 + y^2))^2 := by
    rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg (by linarith : 0 ≤ radius x y) 3)]
  have hc : 0 < 1 + ω^2 := by positivity
  unfold energy
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo hc.le, sq_nonneg (ω*x+y), sq_nonneg (ω*y+x)]
  · intro hs
    have h : (1 + (x^2 + y^2))^2 + (x^2 + y^2)/2 < 1 + 1/8 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    linarith only [mul_lt_mul_of_pos_left h hc, mul_le_mul_of_nonneg_left hi hc.le,
      sq_nonneg (ω*x-y), sq_nonneg (ω*y-x)]

private def energyRate (ω x y dx dy : ℝ) :=
  3 * (1 + ω^2) * radius x y * (x*dx + y*dy) + 2 * ω * (dx*y + x*dy)

private theorem energy_deriv {ω t dx dy : ℝ} {x y : ℝ → ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => energy ω (x s) (y s)) (energyRate ω (x t) (y t) dx dy) t := by
  have h := (((hx.pow 2).add (hy.pow 2)).const_add 1).sqrt (by simp only [Pi.add_apply, Pi.pow_apply]; positivity)
  have hp : 0 < radius (x t) (y t) := lt_of_lt_of_le zero_lt_one (radius_bounds _ _).1
  unfold energyRate energy radius at *
  convert ((h.pow 3).const_mul (1 + ω^2)).add ((hx.const_mul (2*ω)).mul hy) using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

private theorem nominal_rate (ω x y : ℝ) :
    energyRate ω x y (-ω*y - satOne x) (ω*x) ≤ -(x^2 + ω^2*y^2) := by
  obtain ⟨hr, hx, _, _⟩ := radius_bounds x y
  obtain ⟨h, h'⟩ := satOne_bounds hr hx
  unfold energyRate
  linarith only [h, h', mul_le_mul_of_nonneg_left h (sq_nonneg ω),
    sq_nonneg (ω*y + satOne x), sq_nonneg x, sq_nonneg (ω*x)]

private theorem perturbed_rate {ω x y d e δ : ℝ} (hd : |d| ≤ δ) (he : |e| ≤ δ) :
    energyRate ω x y (-ω*y - satOne x + d) (ω*x + e) ≤
      -(x^2 + ω^2*y^2) + 10*(1+ω^2)*δ*(1+(x^2+y^2)) := by
  obtain ⟨hr, hx, hy, hs⟩ := radius_bounds x y
  let r := radius x y
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hw : |ω| ≤ (1+ω^2)*r := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hr)
    nlinarith [sq_nonneg (|ω|-1), sq_abs ω]
  have hb (a b : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ δ) :
      (1+ω^2)*r*(a*b) ≤ (1+ω^2)*δ*r^2 ∧ ω*(a*b) ≤ (1+ω^2)*δ*r^2 := by
    have h : |a*b| ≤ r * δ := by
      rw [abs_mul]
      exact mul_le_mul ha hb (abs_nonneg _) hr₀
    rw [show (1+ω^2)*δ*r^2 = (1+ω^2)*r*(r*δ) by ring]
    constructor
    · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul hw h (abs_nonneg _) (by positivity)
  have h := nominal_rate ω x y
  unfold energyRate at h ⊢
  rw [← hs]
  change 3 * (1 + ω^2) * r * _ + _ ≤ _ + _ * r^2
  linarith only [h, (hb x d hx hd).1, (hb y e hy he).1, (hb y d hy hd).2, (hb x e hx he).2]

private theorem capture (ω : ℝ) : ∃ δ > 0, ∀ x y : ℝ → ℝ,
    (∀ t > 0, ω = 0 → y t = 0) →
    (∀ t > 0, ∃ d e : ℝ, |d| ≤ δ ∧ |e| ≤ δ ∧
      HasDerivAt x (-ω*y t - satOne (x t) + d) t ∧ HasDerivAt y (ω*x t + e) t) →
    ∀ᶠ t in atTop, |x t| < 1/2 := by
  obtain ⟨β, hp, hb, hw⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ (ω ≠ 0 → β ≤ ω^2) := by
    by_cases h : ω = 0
    · exact ⟨1, zero_lt_one, le_rfl, fun hh => (hh h).elim⟩
    · exact ⟨min 1 (ω^2), lt_min zero_lt_one (sq_pos_of_ne_zero h), min_le_left _ _,
        fun _ => min_le_right _ _⟩
  let δ := β / (2000 * (1 + ω^2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : 10*(1+ω^2)*δ = β/200 := by unfold δ; field_simp; ring
  refine ⟨δ, hδ, fun x y hy h => ?_⟩
  let V (t : ℝ) := energy ω (x t) (y t)
  let b := (1 + ω^2) * (1 + 1/8)
  have hV : ∀ᶠ t in atTop, V t < b := by
    apply eventually_below (show 0 < β/128 by positivity)
    intro t ht
    obtain ⟨d, e, hd, he, dx, dy⟩ := h t ht
    refine ⟨_, energy_deriv (ω := ω) dx dy, fun hl => ?_⟩
    have hs := lt_of_not_ge (fun hle => ((energy_bounds ω (x t) (y t)).2 hle).not_ge hl)
    have le : β * y t ^ 2 ≤ ω^2 * y t ^ 2 := by
      by_cases hω : ω = 0
      · rw [hy t ht hω]; simp
      · exact mul_le_mul_of_nonneg_right (hw hω) (sq_nonneg _)
    apply (perturbed_rate hd he).trans
    rw [hk]
    linarith only [le, mul_le_mul_of_nonneg_right hb (sq_nonneg (x t)),
      mul_lt_mul_of_pos_left hs hp, hp]
  filter_upwards [hV] with t ht
  have hlt := (mul_lt_mul_iff_right₀ (by positivity : 0 < 1 + ω^2)).mp
    ((energy_bounds ω (x t) (y t)).1.trans_lt ht)
  nlinarith [sq_abs (x t), sq_nonneg (y t)]

end Capture

section Feedback

variable {A : Mat n n} {B : Mat n m} {p q : X n} {j : Fin m}
  {r : ℝ≥0} {ω : ℝ} {σ : X n → X m}

private theorem transfer {f g : X n → X n} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hg : IsGloballyAsymptoticallyStable g) (h₀ : f =ᶠ[𝓝 0] g)
    (hlate : ∀ a x, IsForwardSolutionIci f a x → ∀ᶠ t in atTop, f (x t) = g (x t)) :
    IsGloballyAsymptoticallyStable f := by
  refine ⟨h₀.eq_of_nhds.trans hg.1, ?_, complete_forward hf, ?_⟩
  · intro ε hε
    obtain ⟨b, hb, he⟩ := Metric.mem_nhds_iff.mp h₀
    obtain ⟨δ, hδ, hs⟩ := hg.2.1 (min b ε) (lt_min hb hε)
    refine ⟨δ, hδ, fun a x ha hx t ht => ?_⟩
    obtain ⟨y, hy, _⟩ := hg.2.2.1 a
    have hsmall := hs a y ha hy.1
    have hy' : IsForwardSolutionIci f a y := by
      refine ⟨hy.1.1, fun s h => ?_⟩
      have hmem : y s ∈ Metric.ball (0 : X n) b := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (lt_min_iff.mp (hsmall s h)).1
      rw [show f (y s) = g (y s) from he hmem]
      exact hy.1.2 s h
    rw [unique_forward hf hx hy' ht]
    exact (lt_min_iff.mp (hsmall t ht)).2
  · intro a x hx
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hlate a x hx))
    have hy : IsForwardSolutionIci g (x T) (fun t => x (t + T)) := by
      refine ⟨by simp, fun s hs => ?_⟩
      obtain ⟨hp, he⟩ := hT (s + T) (le_add_of_nonneg_left hs)
      rw [← he]
      exact (((isGlobalForwardSolution_iff_ici.mpr hx).2 (s + T) hp).comp_add_const s T).hasDerivWithinAt
    have ht := (hg.2.2.2 _ _ hy).comp
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    simpa [Function.comp_def] using ht

open scoped Matrix.Norms.Operator in
private theorem stable_base (h : IsHurwitzPoly A.charpoly) : IsGloballyAsymptoticallyStable A.mulVec := by
  obtain ⟨_, _, _, _, _, α, C, hα, hC, hb⟩ := hurwitz_lyapunov_bridge A h
  have hf : LipschitzWith ‖A.mulVecLin.toContinuousLinearMap‖₊ A.mulVec :=
    A.mulVecLin.toContinuousLinearMap.lipschitzWith
  have bound (a : X n) (x : ℝ → X n) (hx : IsForwardSolutionIci A.mulVec a x)
      (t : ℝ) (ht : 0 ≤ t) : ‖x t‖ ≤ C * Real.exp (-α * t) * ‖a‖ := by
    have hy : IsForwardSolutionIci A.mulVec a (fun s => zohMatrixA A s *ᵥ a) := by
      refine ⟨by simp only [zohMatrixA_zero, one_mulVec], fun s _ => ?_⟩
      rw [mulVec_mulVec]
      exact (((mulVecBilin (m := Fin n) ℝ ℝ).flip a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_zohMatrixA_left A s)).hasDerivWithinAt
    rw [unique_forward hf hx hy ht]
    exact hb t ht a
  refine ⟨mulVec_zero _, ?_, complete_forward hf, ?_⟩
  · intro ε hε
    refine ⟨ε / C, by positivity, fun a x ha hx t ht => ?_⟩
    apply (bound a x hx t ht).trans_lt
    calc
      _ ≤ C * 1 * ‖a‖ := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ < ε := by rw [mul_one, mul_comm]; exact (lt_div_iff₀ hC).mp ha
  · intro a x hx
    have hlim := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
      (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_ge_atTop (0 : ℝ)).mono (bound a x hx))
    simpa [Function.comp_def] using (hlim.const_mul C).mul_const ‖a‖

private def clip (r : ℝ≥0) : X m → X m :=
  clampSatVec (fun _ => InputSaturationSpec.symmetric r r.coe_nonneg)

private theorem clip_lip (r : ℝ≥0) : LipschitzWith 1 (clip (m := m) r) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (clampSat_lipschitz_one _ _ _).trans (by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u-v) i)

private theorem clip_eq {u : X m} (h : ‖u‖ ≤ r) : clip r u = u := by
  funext i
  exact clampSat_eq_self _ (abs_le.mp (by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans h))

private theorem clip_single (hr : 0 < (r : ℝ)) (j : Fin m) (a : ℝ) :
    clip r (0 - Pi.single j a) = Pi.single j (-(r : ℝ) * satOne (a/r)) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [clip, clampSatVec, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, zero_sub,
      satOne, clampSat, InputSaturationSpec.symmetric, neg_mul, mul_max_of_nonneg _ _ hr.le,
      mul_min_of_nonneg _ _ hr.le, mul_div_cancel₀ _ hr.ne', mul_one]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · simp [clip, clampSatVec, h, clampSat, InputSaturationSpec.symmetric]

private def layer (r : ℝ≥0) (K : Mat m n) (σ : X n → X m) (x : X n) :=
  clip r (σ x - K *ᵥ x)

private def loopField (A : Mat n n) (B : Mat n m) (σ : X n → X m) (x : X n) :=
  A *ᵥ x + B *ᵥ σ x

private theorem layer_lip {L : ℝ≥0} (h : LipschitzWith L σ) (r : ℝ≥0) (K : Mat m n) :
    ∃ J, LipschitzWith J (layer r K σ) :=
  ⟨_, (clip_lip r).comp (h.sub K.mulVecLin.toContinuousLinearMap.lipschitzWith)⟩

private theorem loop_lip {L : ℝ≥0} (h : LipschitzWith L σ) (A : Mat n n) (B : Mat n m) :
    ∃ J, LipschitzWith J (loopField A B σ) :=
  ⟨_, A.mulVecLin.toContinuousLinearMap.lipschitzWith.add
    (B.mulVecLin.toContinuousLinearMap.lipschitzWith.comp h)⟩

private theorem layer_linear {x : X n} (hσ : ‖σ x‖ ≤ (r : ℝ)/2)
    (hp : |p ⬝ᵥ x| ≤ (r : ℝ)/2) :
    loopField A B (layer r (gain j p) σ) x = loopField (A - B * gain j p) B σ x := by
  have hK : ‖gain j p *ᵥ x‖ ≤ (r : ℝ)/2 := by
    rw [gain_action]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    by_cases h : i = j
    · simpa [h, Real.norm_eq_abs] using hp
    · simp [h]; positivity
  have h : ‖σ x - gain j p *ᵥ x‖ ≤ (r : ℝ) :=
    (norm_sub_le _ _).trans (by linarith)
  unfold loopField layer
  rw [clip_eq h, sub_mulVec, mulVec_sub, mulVec_mulVec]
  abel

private theorem small_projection (a : X m) (r δ : ℝ) (hd : 0 < δ) :
    ∃ b > 0, ∀ v : X m, ‖v‖ ≤ b → |(a ⬝ᵥ v) / r| ≤ δ := by
  have h : Continuous (fun v => (a ⬝ᵥ v) / r) :=
    (dotProductBilin ℝ ℝ a).toContinuousLinearMap.continuous.div_const _
  obtain ⟨b, hb, he⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) δ hd
  refine ⟨b/2, by positivity, fun v hv => ?_⟩
  have hv' : dist v 0 < b := by rw [dist_zero_right]; linarith
  simpa only [dotProduct_zero, zero_div, dist_zero_right, Real.norm_eq_abs] using (he hv').le

private theorem project_deriv (p : X n) {x : ℝ → X n} {v : X n} {t : ℝ}
    (h : HasDerivAt x v t) (r : ℝ) :
    HasDerivAt (fun s => (p ⬝ᵥ x s) / r) ((p ⬝ᵥ v) / r) t :=
  ((dotProductBilin ℝ ℝ p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).div_const r

/-- The linear equation for the next step is exact after a finite time.
Until then, nonexpansiveness bounds the input error by the size of the inner control. -/
private theorem Mode.linear_tail (h : Mode A B j ω p q) (hr : 0 < (r : ℝ)) :
    ∃ b : ℝ≥0, 0 < (b : ℝ) ∧ (b : ℝ) ≤ (r : ℝ)/2 ∧
      ∀ σ : X n → X m, (∀ x, ‖σ x‖ ≤ b) → ∀ a x,
      IsForwardSolutionIci (loopField A B (layer r (gain j p) σ)) a x →
      ∀ᶠ t in atTop, |p ⬝ᵥ x t| ≤ (r : ℝ)/2 := by
  obtain ⟨δ, hd, hc⟩ := capture ω
  obtain ⟨b₁, hb₁, hd₁⟩ := small_projection (p ᵥ* B) r δ hd
  obtain ⟨b₂, hb₂, hd₂⟩ := small_projection (q ᵥ* B) r δ hd
  let b := min ((r : ℝ)/2) (min b₁ b₂)
  have hb : 0 < b := lt_min (half_pos hr) (lt_min hb₁ hb₂)
  refine ⟨⟨b, hb.le⟩, hb, min_le_left _ _, fun σ hσ a x hx => ?_⟩
  let u (t : ℝ) := (p ⬝ᵥ x t) / (r : ℝ)
  let v (t : ℝ) := (q ⬝ᵥ x t) / (r : ℝ)
  have hzero (t : ℝ) (_ : 0 < t) (he : ω = 0) : v t = 0 := by simp [v, h.realAxis he]
  suffices htail : ∀ᶠ t in atTop, |u t| < 1/2 by
    filter_upwards [htail] with t ht
    unfold u at ht
    rw [abs_div, abs_of_pos hr] at ht
    linarith [(div_lt_iff₀ hr).mp ht]
  apply hc u v hzero
  intro t ht
  let nom : X m := Pi.single j (-(r : ℝ) * satOne (u t))
  let w := layer r (gain j p) σ (x t) - nom
  have hw : ‖w‖ ≤ b := by
    have he : nom = clip r (0 - gain j p *ᵥ x t) := by rw [gain_action, clip_single hr]
    unfold w layer
    rw [he]
    apply ((clip_lip r).norm_sub_le _ _).trans
    rw [NNReal.coe_one, one_mul, sub_sub_sub_cancel_right, sub_zero]
    exact hσ _
  have hw' : ‖w‖ ≤ min b₁ b₂ := hw.trans (min_le_right _ _)
  have dx := (isGlobalForwardSolution_iff_ici.mpr hx).2 t ht
  unfold loopField at dx
  rw [show layer r (gain j p) σ (x t) = nom + w from (add_sub_cancel _ _).symm] at dx
  refine ⟨_, _, hd₁ w (le_min_iff.mp hw').1, hd₂ w (le_min_iff.mp hw').2, ?_, ?_⟩
  · have d := project_deriv p dx r
    rw [dotProduct_add, dotProduct_mulVec, h.first, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec, dotProduct_add, show (p ᵥ* B) ⬝ᵥ nom = -(r : ℝ) * satOne (u t) by
        rw [show nom = Pi.single j _ from rfl, dotProduct_single, vecMul_apply, h.unit, one_mul]] at d
    convert d using 1
    unfold v
    field_simp
    ring
  · have d := project_deriv q dx r
    rw [dotProduct_add, dotProduct_mulVec, h.second, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec, dotProduct_add, show (q ᵥ* B) ⬝ᵥ nom = 0 by
        rw [show nom = Pi.single j _ from rfl, dotProduct_single, vecMul_apply, h.zero, zero_mul]] at d
    convert d using 1
    unfold u
    ring

private theorem Mode.extend_control (h : Mode A B j ω p q) (hr : 0 < (r : ℝ)) :
    ∃ b : ℝ≥0, 0 < (b : ℝ) ∧ ∀ σ : X n → X m, (∀ x, ‖σ x‖ ≤ b) →
      (∃ L, LipschitzWith L σ) → IsGloballyAsymptoticallyStable (loopField (A - B * gain j p) B σ) →
      IsGloballyAsymptoticallyStable (loopField A B (layer r (gain j p) σ)) := by
  obtain ⟨b, hb, hbr, hc⟩ := h.linear_tail hr
  refine ⟨b, hb, fun σ hσ hl hg => ?_⟩
  obtain ⟨_, hl⟩ := hl
  obtain ⟨_, hL⟩ := layer_lip hl r (gain j p)
  obtain ⟨_, hF⟩ := loop_lip hL A B
  apply transfer hF hg
  · have he : Tendsto (fun x => |p ⬝ᵥ x|) (𝓝 0) (𝓝 0) := by
      have ct : Continuous (fun x => p ⬝ᵥ x) := (dotProductBilin ℝ ℝ p).toContinuousLinearMap.continuous
      simpa using (ct.abs.tendsto 0)
    filter_upwards [he.eventually_lt_const (half_pos hr)] with x hx
    exact layer_linear ((hσ _).trans hbr) hx.le
  · intro a x hx
    filter_upwards [hc σ hσ a x hx] with t ht
    exact layer_linear ((hσ _).trans hbr) ht

end Feedback

section Synthesis

variable {A : Mat n n} {B : Mat n m} {D : ℝ}

/-- The static feedback fixes zero, is globally Lipschitz and respects the
prescribed componentwise limit. The last clause concerns the actual closed loop. -/
def IsBoundedStabilizer (A : Mat n n) (B : Mat n m) (uBar : ℝ) (hu : 0 ≤ uBar)
    (σ : X n → X m) : Prop :=
  σ 0 = 0 ∧ (∃ L, LipschitzWith L σ) ∧
  (∀ x i, IsWithinSaturation (InputSaturationSpec.symmetric uBar hu) (σ x i)) ∧
  IsGloballyAsymptoticallyStable (fun x => A *ᵥ x + B *ᵥ σ x)

/-- In particular, even dropping the Lipschitz requirement cannot restore
global asymptotic stability in the presence of a strictly unstable pole. -/
theorem no_bounded_feedback_of_unstable (A : Mat n n) (B : Mat n m) {z : ℂ}
    (hz : (A.charpoly.map ι).IsRoot z) (hp : 0 < z.re) (M : ℝ) (hM : 0 ≤ M)
    (σ : X n → X m) (hs : ∀ x i, IsWithinSaturation (InputSaturationSpec.symmetric M hM) (σ x i)) :
    ¬ IsGloballyAsymptoticallyStable (fun x => A *ᵥ x + B *ᵥ σ x) := by
  intro hg
  obtain ⟨a, ha⟩ := unstable_eigenvalue_obstruction A B hz hp M hM
  obtain ⟨x, hx, _⟩ := hg.2.2.1 a
  exact ha (σ ∘ x) x (fun _ _ => hs _) hx.1 (hg.2.2.2 a x hx.1)

private theorem zero_stabilizer (h : IsHurwitzPoly A.charpoly) (r : ℝ≥0) :
    IsBoundedStabilizer A B r r.coe_nonneg (nestedSatFeedback []) := by
  refine ⟨rfl, ⟨0, LipschitzWith.of_dist_le_mul (by simp [nestedSatFeedback])⟩,
    fun _ _ => ⟨neg_nonpos.mpr r.coe_nonneg, r.coe_nonneg⟩, ?_⟩
  simpa only [nestedSatFeedback, mulVec_zero, add_zero] using stable_base h

private theorem synthesize (k : ℕ) (hd : 1 ≤ D) (hs : InStrip A D) (hc : CriticalPBH A B)
    (hk : A.trace + (n : ℝ)*D ≤ k) (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    ∃ ks : List (ℝ≥0 × Mat m n), ks.length ≤ k ∧
      IsBoundedStabilizer A B r r.coe_nonneg (nestedSatFeedback ks) := by
  induction k generalizing A r with
  | zero =>
      refine ⟨[], le_rfl, zero_stabilizer ?_ r⟩
      by_contra h
      obtain ⟨j, ω, p, q, hmode⟩ := find_mode hc hs h
      have hf := trace_floor (hmode.strip hs hd) hd
      rw [hmode.trace_drop] at hf
      rw [Nat.cast_zero] at hk
      linarith
  | succ k ih =>
      by_cases h : IsHurwitzPoly A.charpoly
      · exact ⟨[], Nat.zero_le _, zero_stabilizer h r⟩
      obtain ⟨j, ω, p, q, hmode⟩ := find_mode hc hs h
      have hs' := hmode.strip hs hd
      have ht := hmode.trace_drop
      obtain ⟨b, hb, step⟩ := hmode.extend_control hr
      have hk' : (A - B * gain j p).trace + (n : ℝ)*D ≤ k := by
        rw [ht]
        rw [Nat.cast_succ] at hk
        linarith
      obtain ⟨ks, hlen, hz, hl, hlim, hg⟩ := ih hs' (pbh_feedback hc _) hk' b hb
      let σ := nestedSatFeedback ks
      have hσ : ∀ x, ‖σ x‖ ≤ b := fun x =>
        (pi_norm_le_iff_of_nonneg b.coe_nonneg).mpr fun i =>
          (Real.norm_eq_abs _).trans_le (abs_le.mpr (hlim x i))
      refine ⟨(r, gain j p) :: ks, Nat.succ_le_succ hlen, ?_, ?_, ?_, step σ hσ hl hg⟩
      · change clip r (nestedSatFeedback ks 0 - gain j p *ᵥ 0) = 0
        rw [hz, mulVec_zero, sub_zero, clip_eq (by simp)]
      · obtain ⟨_, hh⟩ := hl
        exact layer_lip hh _ _
      · intro x i
        exact clampSat_mem _ _

open scoped Matrix.Norms.Operator in
private theorem bounded_strip (A : Mat n n) (h : ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → z.re ≤ 0) :
    ∃ D, 1 ≤ D ∧ InStrip A D := by
  obtain ⟨b, hb⟩ := (spectrum.isCompact (𝕜 := ℂ) (A.map ι)).exists_bound_of_continuousOn
    Complex.continuous_re.continuousOn
  refine ⟨max 1 b, le_max_left _ _, fun z hz => ⟨?_, h z hz⟩⟩
  rw [← Matrix.charpoly_map] at hz
  have hb' := hb z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
  rw [Real.norm_eq_abs] at hb'
  exact (abs_le.mp (hb'.trans (le_max_right _ _))).1

/-- Sussmann–Sontag–Yang bounded stabilization. Stabilizability is stated
as existence of a Hurwitz state feedback gain. Only imaginary-axis modes
are required to pass the PBH test, including in defective systems. -/
theorem sussmann_sontag_yang_bounded_stabilization (A : Mat n n) (B : Mat n m)
    (hst : ∃ K : Mat m n, IsHurwitzPoly (A + B * K).charpoly)
    (hs : ∀ z : ℂ, (A.charpoly.map ι).IsRoot z → z.re ≤ 0)
    (uBar : ℝ) (hu : 0 < uBar) :
    ∃ σ : X n → X m, IsBoundedStabilizer A B uBar hu.le σ := by
  obtain ⟨K, hK⟩ := hst
  have hc : CriticalPBH A B := by
    intro z w hz hw he hb
    apply hz.not_lt
    apply hK.2
    rw [← Matrix.charpoly_map, Matrix.map_add _ (map_add ι), Matrix.map_mul]
    exact (multiInput_charpoly_feedback_invariance_on_uncontrollable
      (A.map ι) (B.map ι) hw he hb (K.map ι)).2
  obtain ⟨D, hd, hs'⟩ := bounded_strip A hs
  obtain ⟨k, hk⟩ := exists_nat_gt (A.trace + (n : ℝ)*D)
  obtain ⟨ks, _, hg⟩ := synthesize k hd hs' hc hk.le ⟨uBar, hu.le⟩ hu
  exact ⟨nestedSatFeedback ks, hg⟩

end Synthesis

section Integrators

/-- Unit superdiagonal, so the derivative of each state except the last
is the next state in the chain. -/
def integratorChainA (n : ℕ) : Mat n n :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- The single input drives the last integrator. This also defines the
empty chain without choosing a last index in dimension zero. -/
def integratorChainB (n : ℕ) : Mat n 1 :=
  fun i _ => if i.val + 1 = n then 1 else 0

private theorem chain_root {z : ℂ} (hz : ((integratorChainA n).map ι).charpoly.IsRoot z) :
    z = 0 := by
  have ht : ((integratorChainA n).map ι).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [integratorChainA, show i.val + 1 ≠ j.val by omega]
  rw [Matrix.charpoly_of_isUpperTriangular _ ht] at hz
  have hp : z ^ n = 0 := by
    simpa [Polynomial.IsRoot, integratorChainA] using hz
  exact eq_zero_of_pow_eq_zero hp

private theorem chain_pbh (n : ℕ) : CriticalPBH (integratorChainA n) (integratorChainB n) := by
  intro z w _ hw he hb
  have hz := (multiInput_charpoly_feedback_invariance_on_uncontrollable
    ((integratorChainA n).map ι) ((integratorChainB n).map ι) hw he hb 0).2
  rw [Matrix.mul_zero, add_zero] at hz
  rw [chain_root hz, zero_smul] at he
  apply hw
  funext i
  by_cases h : i.val + 1 < n
  · let j : Fin n := ⟨i.val + 1, h⟩
    have e := congrFun he j
    rw [vecMul_apply, dotProduct, Finset.sum_eq_single i] at e
    · simpa [integratorChainA, Matrix.col, j] using e
    · intro k _ hk
      simp [integratorChainA, Matrix.col, j, show k.val ≠ i.val from fun heq => hk (Fin.ext heq)]
    · simp
  · have hi : i.val + 1 = n := by omega
    have e := congrFun hb 0
    rw [vecMul_apply, dotProduct, Finset.sum_eq_single i] at e
    · simpa [integratorChainB, Matrix.col, hi] using e
    · intro k _ hk
      have hne : k.val + 1 ≠ n := by omega
      simp [integratorChainB, Matrix.col, hne]
    · simp

/-- Teel's nested-saturation stabilization for any finite integrator chain.
The scalar controller is a nesting of at most `n` saturations of linear forms
plus the next inner command. The prescribed limit holds at every state. -/
theorem teel_integrator_chain_stabilization (n : ℕ) (uBar : ℝ) (hu : 0 < uBar) :
    ∃ ks : List (ℝ≥0 × Mat 1 n), ks.length ≤ n ∧
      IsBoundedStabilizer (integratorChainA n) (integratorChainB n)
        uBar hu.le (nestedSatFeedback ks) := by
  have hs : InStrip (integratorChainA n) 1 := by
    intro z hz
    rw [← Matrix.charpoly_map] at hz
    rw [chain_root hz]
    norm_num
  have ht : (integratorChainA n).trace = 0 := by simp [Matrix.trace, integratorChainA]
  exact synthesize n le_rfl hs (chain_pbh n) (by rw [ht, zero_add, mul_one]) ⟨uBar, hu.le⟩ hu

end Integrators

end
end ControlPaperLib.DigitalImplementation
