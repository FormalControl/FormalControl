import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.Stability.LyapunovAndISS
import ControlPaperLib.Stability.BarbalatLemma
import ControlPaperLib.Composition.PassivityAndSmallGain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Contracting

/-! # Rigid manipulators with PD feedback

We use joint coordinates in ℝⁿ and forward solutions on [0, ∞). The inertia
need only be positive definite pointwise. A position bound first localizes it
to a compact set. Two applications of Barbalat then give regulation.
-/

set_option autoImplicit false

namespace ControlPaperLib.Applications

open ControlPaperLib.Composition ControlPaperLib.Stability Matrix Set Filter
open scoped Topology

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev JointMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Euler–Lagrange data. The directional derivative of inertia is specified
entrywise. The skew identity holds for every test vector. -/
structure ManipulatorDynamics (n : ℕ) where
  M : Vec n → JointMatrix n
  C : Vec n → Vec n → JointMatrix n
  g : Vec n → Vec n
  U : Vec n → ℝ
  inertia : ∀ q, (M q).PosDef
  continuous_C : Continuous (Function.uncurry C)
  dM : Vec n → Vec n → JointMatrix n
  inertia_deriv : ∀ q i j, ∃ L : Vec n →L[ℝ] ℝ,
    HasFDerivAt (fun x => M x i j) L q ∧ ∀ v, L v = dM q v i j
  gravity : ∀ q, ∃ L : Vec n →L[ℝ] ℝ, HasFDerivAt U L q ∧ ∀ v, L v = v ⬝ᵥ g q
  skew : ∀ q v w, w ⬝ᵥ ((dM q v - (2 : ℝ) • C q v) *ᵥ w) = 0

variable {n : ℕ} {D : ManipulatorDynamics n} {P B : JointMatrix n} {r : Vec n}
  {q v a u : ℝ → Vec n}

/-- Position, velocity, acceleration and applied torque on the forward half-line. -/
structure ManipulatorSolution (D : ManipulatorDynamics n) (q v a u : ℝ → Vec n) : Prop where
  position : ∀ t ≥ 0, HasDerivWithinAt q (v t) (Ici 0) t
  velocity : ∀ t ≥ 0, HasDerivWithinAt v (a t) (Ici 0) t
  dynamics : ∀ t ≥ 0, D.M (q t) *ᵥ a t + D.C (q t) (v t) *ᵥ v t + D.g (q t) = u t

private theorem quad_pos (hP : P.PosDef) {x : Vec n} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (P *ᵥ x) := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx

private theorem quad_nonneg (hP : P.PosDef) (x : Vec n) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x

private theorem deriv_dot {t : ℝ} {x y : ℝ → Vec n} {dx dy : Vec n}
    (hx : HasDerivWithinAt x dx (Ici 0) t) (hy : HasDerivWithinAt y dy (Ici 0) t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ y s) (dx ⬝ᵥ y t + x t ⬝ᵥ dy) (Ici 0) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_pi.mp hx i).mul (hasDerivWithinAt_pi.mp hy i)

private theorem deriv_quad {t : ℝ} {x : ℝ → Vec n} {dx : Vec n}
    {A : ℝ → JointMatrix n} {dA : JointMatrix n} (hA : (A t).PosDef)
    (hd : ∀ i j, HasDerivWithinAt (fun s => A s i j) (dA i j) (Ici 0) t)
    (hx : HasDerivWithinAt x dx (Ici 0) t) :
    HasDerivWithinAt (fun s => 1 / 2 * (x s ⬝ᵥ (A s *ᵥ x s)))
      (dx ⬝ᵥ (A t *ᵥ x t) + 1 / 2 * (x t ⬝ᵥ (dA *ᵥ x t))) (Ici 0) t := by
  have hmul : HasDerivWithinAt (fun s => A s *ᵥ x s)
      (dA *ᵥ x t + A t *ᵥ dx) (Ici 0) t :=
    hasDerivWithinAt_pi.mpr fun i => deriv_dot (hasDerivWithinAt_pi.mpr (hd i)) hx
  have hs := dotProduct_transpose_mulVec (A t) (x t) dx
  rw [← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq] at hs
  convert (deriv_dot hx hmul).const_mul (1 / 2 : ℝ) using 1
  rw [dotProduct_add, hs]
  ring

def kineticEnergy (D : ManipulatorDynamics n) (x y : Vec n) : ℝ :=
  1 / 2 * (y ⬝ᵥ (D.M x *ᵥ y))

private theorem kinetic_deriv (h : ManipulatorSolution D q v a u) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => kineticEnergy D (q s) (v s))
      (v t ⬝ᵥ u t - v t ⬝ᵥ D.g (q t)) (Ici 0) t := by
  have hd (i j : Fin n) : HasDerivWithinAt (fun s => D.M (q s) i j)
      (D.dM (q t) (v t) i j) (Ici 0) t := by
    obtain ⟨L, hL, he⟩ := D.inertia_deriv (q t) i j
    rw [← he]
    exact hL.comp_hasDerivWithinAt t (h.position t ht)
  have hs := D.skew (q t) (v t) (v t)
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hs
  have he := dotProduct_transpose_mulVec (D.M (q t)) (a t) (v t)
  rw [← conjTranspose_eq_transpose_of_trivial, (D.inertia _).isHermitian.eq] at he
  unfold kineticEnergy
  convert deriv_quad (A := fun s => D.M (q s)) (D.inertia _) hd (h.velocity t ht) using 1
  rw [← h.dynamics t ht, dotProduct_add, dotProduct_add, he]
  linarith only [hs]

/-- Lossless torque-to-velocity power balance, including the right derivative at zero. -/
theorem manipulator_passive_from_skew_symmetry (h : ManipulatorSolution D q v a u) :
    (∀ t ≥ 0, HasDerivWithinAt (fun s => kineticEnergy D (q s) (v s) + D.U (q s))
      (v t ⬝ᵥ u t) (Ici 0) t) ∧
    IsPassiveTrajectory (fun s => kineticEnergy D (q s) (v s) + D.U (q s)) u v := by
  suffices hd : ∀ t ≥ 0, HasDerivWithinAt (fun s => kineticEnergy D (q s) (v s) + D.U (q s))
      (v t ⬝ᵥ u t) (Ici 0) t from ⟨hd, fun t ht => ⟨_, hd t ht, le_rfl⟩⟩
  intro t ht
  obtain ⟨L, hL, hgrad⟩ := D.gravity (q t)
  have hu := hL.comp_hasDerivWithinAt t (h.position t ht)
  rw [hgrad] at hu
  have hd := (kinetic_deriv h t ht).add hu
  rw [sub_add_cancel] at hd
  exact hd

def pdTorque (P B : JointMatrix n) (r x y : Vec n) : Vec n :=
  -(P *ᵥ (x - r)) - B *ᵥ y

def CompensatedPD (D : ManipulatorDynamics n) (P B : JointMatrix n) (r : Vec n)
    (q v a : ℝ → Vec n) : Prop :=
  ManipulatorSolution D q v a (fun t => D.g (q t) + pdTorque P B r (q t) (v t))

def pdStorage (D : ManipulatorDynamics n) (P : JointMatrix n) (r : Vec n)
    (z : Vec n × Vec n) : ℝ :=
  kineticEnergy D z.1 z.2 + 1 / 2 * ((z.1 - r) ⬝ᵥ (P *ᵥ (z.1 - r)))

theorem manipulator_pd_storage_deriv (hP : P.PosDef) (hB : B.PosDef)
    (h : CompensatedPD D P B r q v a) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => pdStorage D P r (q s, v s))
      (-(v t ⬝ᵥ (B *ᵥ v t))) (Ici 0) t ∧ -(v t ⬝ᵥ (B *ᵥ v t)) ≤ 0 := by
  refine ⟨?_, neg_nonpos.mpr (quad_nonneg hB _)⟩
  have he := deriv_quad (A := fun _ => P) (dA := 0) hP
    (fun i j => hasDerivWithinAt_const t (Ici 0) (P i j))
    ((ManipulatorSolution.position h t ht).sub_const r)
  convert (kinetic_deriv h t ht).add he using 1
  · rfl
  simp only [pdTorque, dotProduct_add, dotProduct_sub, dotProduct_neg, zero_mulVec,
    dotProduct_zero]
  ring

private theorem continuous_inertia (D : ManipulatorDynamics n) : Continuous D.M := by
  apply continuous_matrix
  intro i j
  exact continuous_iff_continuousAt.mpr fun x =>
    (D.inertia_deriv x i j).choose_spec.1.continuousAt

private theorem continuous_storage (D : ManipulatorDynamics n) (P : JointMatrix n) (r : Vec n) :
    Continuous (pdStorage D P r) := by
  unfold pdStorage kineticEnergy
  have hm := continuous_inertia D
  fun_prop

private theorem storage_nonneg (D : ManipulatorDynamics n) (hP : P.PosDef)
    (r : Vec n) (z : Vec n × Vec n) : 0 ≤ pdStorage D P r z :=
  add_nonneg (mul_nonneg (by norm_num) (quad_nonneg (D.inertia _) _))
    (mul_nonneg (by norm_num) (quad_nonneg hP _))

private theorem storage_antitone (hP : P.PosDef) (hB : B.PosDef)
    (h : CompensatedPD D P B r q v a) :
    AntitoneOn (fun t => pdStorage D P r (q t, v t)) (Ici 0) := by
  have hd := manipulator_pd_storage_deriv hP hB h
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).1.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.mono interior_subset)
    (fun t ht => (hd t (interior_subset ht)).2)

/-- A compact set of configurations has a uniform positive quadratic bound. -/
private theorem uniform_quad {K : Set (Vec n)} (hK : IsCompact K)
    {A : Vec n → JointMatrix n} (hc : Continuous A) (hp : ∀ x, (A x).PosDef) :
    ∃ m > 0, ∀ x ∈ K, ∀ y : Vec n, m * ‖y‖ ^ 2 ≤ y ⬝ᵥ (A x *ᵥ y) := by
  let S := K ×ˢ Metric.sphere (0 : Vec n) 1
  let F (z : Vec n × Vec n) := z.2 ⬝ᵥ (A z.1 *ᵥ z.2)
  have hf : Continuous F := continuous_snd.dotProduct
    ((hc.comp continuous_fst).matrix_mulVec continuous_snd)
  have hmin : ∃ m > 0, ∀ z ∈ S, m ≤ F z := by
    by_cases hs : S.Nonempty
    · obtain ⟨z, hz, h⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn hs hf.continuousOn
      refine ⟨F z, quad_pos (hp _) ?_, isMinOn_iff.mp h⟩
      intro h0
      have he := Metric.mem_sphere.mp hz.2
      simp [h0] at he
    · exact ⟨1, one_pos, fun z hz => (hs ⟨z, hz⟩).elim⟩
  obtain ⟨m, hm, hl⟩ := hmin
  refine ⟨m, hm, fun x hx y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  have hn := norm_pos_iff.mpr hy
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, Real.norm_of_nonneg
    (norm_nonneg _), inv_mul_cancel₀ hn.ne']
  have hh := hl (x, ‖y‖⁻¹ • y) ⟨hx, Metric.mem_sphere.mpr (by rwa [dist_zero_right])⟩
  simp only [F, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hh
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖y‖)
    _ = _ := by field_simp


private theorem compact_storage (D : ManipulatorDynamics n) (hP : P.PosDef)
    (r : Vec n) (c : ℝ) : IsCompact {z | pdStorage D P r z ≤ c} := by
  obtain ⟨p, hp, hpos⟩ := uniform_quad (isCompact_singleton (x := r))
    (A := fun _ => P) continuous_const (fun _ => hP)
  let K := Metric.closedBall r (Real.sqrt (2 * c / p))
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨m, hm, hvel⟩ := uniform_quad hK (continuous_inertia D) D.inertia
  apply (hK.prod (isCompact_closedBall (0 : Vec n) (Real.sqrt (2 * c / m)))).of_isClosed_subset
    (isClosed_le (continuous_storage D P r) continuous_const)
  rintro ⟨x,y⟩ hz
  change 1 / 2 * (y ⬝ᵥ (D.M x *ᵥ y)) + 1 / 2 * ((x - r) ⬝ᵥ (P *ᵥ (x - r))) ≤ c at hz
  have hx : x ∈ K := by
    unfold K
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp]
    linarith only [hz, quad_nonneg (D.inertia x) y, hpos r (mem_singleton r) (x - r)]
  refine ⟨hx, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hm]
  linarith only [hz, quad_nonneg hP (x - r), hvel x hx y]

-- On a compact set, small values of a continuous signal imply proximity to
-- its zero set. We use this for storage, velocity dissipation and acceleration.
private theorem small_signal {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f d : X → ℝ} (hf : Continuous f) (hd : Continuous d)
    (hp : ∀ x, 0 < d x → 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ x ∈ K, f x < b → d x < ε := by
  let S := K ∩ {x | ε ≤ d x}
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx, h⟩ := (hK.inter_right (isClosed_le continuous_const hd)).exists_isMinOn
      hs hf.continuousOn
    exact ⟨f x, hp x (hε.trans_le hx.2), fun y hy hlt =>
      lt_of_not_ge fun hge => hlt.not_ge (isMinOn_iff.mp h y ⟨hy, hge⟩)⟩
  · exact ⟨1, one_pos, fun y hy _ => lt_of_not_ge fun hge => hs ⟨y, hy, hge⟩⟩

/-- Lyapunov stability of the desired rest state, uniformly over all forward solutions. -/
theorem manipulator_pd_gravity_comp_stability (D : ManipulatorDynamics n)
    (hP : P.PosDef) (hB : B.PosDef) (r : Vec n) :
    ∀ ε > 0, ∃ δ > 0, ∀ q v a, CompensatedPD D P B r q v a →
      dist (q 0, v 0) (r, 0) < δ → ∀ t ≥ 0, dist (q t, v t) (r, 0) < ε := by
  intro ε hε
  have hc := continuous_storage D P r
  have hp (z : Vec n × Vec n) (hz : 0 < dist z (r, 0)) : 0 < pdStorage D P r z := by
    by_cases hy : z.2 = 0
    · have hx : z.1 - r ≠ 0 := fun h =>
        (dist_pos.mp hz) (Prod.ext (sub_eq_zero.mp h) hy)
      simpa [pdStorage, kineticEnergy, hy] using
        mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (quad_pos hP hx)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (quad_pos (D.inertia _) hy))
        (mul_nonneg (by norm_num) (quad_nonneg hP _))
  obtain ⟨b, hb, hsmall⟩ := small_signal (compact_storage D hP r 1) hc
    (continuous_id.dist continuous_const) hp hε
  obtain ⟨δ, hδ, hinit⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (r, 0)))
    (min 1 b) (lt_min one_pos hb)
  refine ⟨δ, hδ, fun q v a h h0 t ht => ?_⟩
  have hi := hinit h0
  rw [show pdStorage D P r (r, 0) = 0 by simp [pdStorage, kineticEnergy],
    Real.dist_eq, sub_zero, abs_of_nonneg (storage_nonneg D hP r _)] at hi
  have hl := (storage_antitone hP hB h (self_mem_Ici) ht ht).trans_lt hi
  exact hsmall _ (lt_min_iff.mp hl).1.le (lt_min_iff.mp hl).2

private def acceleration (D : ManipulatorDynamics n) (P B : JointMatrix n) (r : Vec n)
    (z : Vec n × Vec n) : Vec n :=
  (D.M z.1)⁻¹ *ᵥ (pdTorque P B r z.1 z.2 - D.C z.1 z.2 *ᵥ z.2)

private theorem acceleration_eq (h : CompensatedPD D P B r q v a) (t : ℝ) (ht : 0 ≤ t) :
    acceleration D P B r (q t, v t) = a t := by
  have hd := ManipulatorSolution.dynamics h t ht
  rw [add_comm (D.g (q t))] at hd
  have he := eq_sub_of_add_eq (add_right_cancel hd)
  unfold acceleration
  dsimp only
  rw [← he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (D.inertia _).det_pos.ne'), one_mulVec]

private theorem continuous_acceleration (D : ManipulatorDynamics n) (P B : JointMatrix n)
    (r : Vec n) : Continuous (acceleration D P B r) := by
  have hi : Continuous (fun x => (D.M x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine (continuousAt_matrix_inv (D.M x) ?_).comp (continuous_inertia D).continuousAt
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (D.inertia _).det_pos.ne'
  have hp : Continuous (fun z : Vec n × Vec n => pdTorque P B r z.1 z.2) := by
    unfold pdTorque
    fun_prop
  exact (hi.comp continuous_fst).matrix_mulVec
    (hp.sub (D.continuous_C.matrix_mulVec continuous_snd))

private theorem rest_of_zero_acceleration (hP : P.PosDef) {z : Vec n × Vec n}
    (hy : z.2 = 0) (ha : acceleration D P B r z = 0) : z.1 = r := by
  have hm := congrArg (fun x => D.M z.1 *ᵥ x) ha
  simp only [acceleration, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (D.inertia _).det_pos.ne'), one_mulVec, hy, pdTorque, mulVec_zero, sub_zero,
    neg_eq_zero] at hm
  exact sub_eq_zero.mp (mulVec_injective_of_isUnit hP.isUnit (hm.trans (mulVec_zero _).symm))

/-- For every global forward solution, damping forces velocity to zero.
Uniform continuity of acceleration follows from the compact energy sublevel.
Barbalat applied to each velocity component then identifies the limiting position. -/
theorem manipulator_pd_gravity_comp_convergence (hP : P.PosDef) (hB : B.PosDef)
    (h : CompensatedPD D P B r q v a) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 r) := by
  let x (t : ℝ) := (q t, v t)
  let K := {z | pdStorage D P r z ≤ pdStorage D P r (x 0)}
  let A := acceleration D P B r
  let W (z : Vec n × Vec n) := z.2 ⬝ᵥ (B *ᵥ z.2)
  have hK : IsCompact K := compact_storage D hP _ _
  have hx : MapsTo x (Ici 0) K :=
    fun _ ht => storage_antitone hP hB h self_mem_Ici ht ht
  have hA : Continuous A := continuous_acceleration D P B r
  have hW : Continuous W := continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hder (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt x (v t, a t) (Ici 0) t :=
    (ManipulatorSolution.position h t ht).prodMk (ManipulatorSolution.velocity h t ht)
  obtain ⟨L, hl⟩ := hK.exists_bound_of_continuousOn (continuous_snd.prodMk hA).continuousOn
  have hu : UniformContinuousOn x (Ici 0) := by
    have hL := (norm_nonneg _).trans (hl _ (hx self_mem_Ici))
    apply LipschitzOnWith.uniformContinuousOn (K := ⟨L, hL⟩)
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hder
    intro t ht
    change ‖(v t, a t)‖ ≤ L
    rw [← acceleration_eq h t ht]
    exact hl _ (hx ht)
  have hwlim : Tendsto (W ∘ x) atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_descent (V := pdStorage D P r ∘ x) (d := fun t => -W (x t))
      ⟨0, fun t _ => storage_nonneg D hP r (x t)⟩
      (fun t ht => (manipulator_pd_storage_deriv hP hB h t ht).1)
      (fun _ _ => le_rfl) (fun _ _ => quad_nonneg hB _)
      ((hK.uniformContinuousOn_of_continuous hW.continuousOn).comp hu hx)
  have hv : Tendsto v atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b, hb, hs⟩ := small_signal hK hW continuous_snd.norm
      (fun z hz => quad_pos hB (norm_pos_iff.mp hz)) hε
    filter_upwards [eventually_ge_atTop (0 : ℝ), hwlim.eventually_lt_const hb] with t ht hw
    rw [dist_zero_right]
    exact hs _ (hx ht) hw
  have ha : Tendsto a atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc := (continuous_apply i).comp hA
    have hi : UniformContinuousOn (fun t => a t i) (Ici 0) :=
      ((hK.uniformContinuousOn_of_continuous hc.continuousOn).comp hu hx).congr
        (fun t ht => congrFun (acceleration_eq h t ht) i)
    exact barbalat_of_tendsto_antiderivative hi
      (fun t ht => hasDerivWithinAt_pi.mp (ManipulatorSolution.velocity h t ht) i)
      (tendsto_pi_nhds.mp hv i)
  refine ⟨hv, ha, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hp (z : Vec n × Vec n) (hz : 0 < dist z.1 r) : 0 < ‖z.2‖ + ‖A z‖ := by
    by_cases hy : z.2 = 0
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr fun he =>
        (dist_pos.mp hz) (rest_of_zero_acceleration hP hy he))
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hy) (norm_nonneg _)
  obtain ⟨b, hb, hs⟩ := small_signal hK (continuous_snd.norm.add hA.norm)
    (continuous_fst.dist continuous_const) hp hε
  have htend : Tendsto (fun t => ‖v t‖ + ‖a t‖) atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero] using hv.norm.add ha.norm
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually_lt_const hb] with t ht hlt
  rw [← acceleration_eq h t ht] at hlt
  exact hs _ (hx ht) hlt


/-- The target is a rest solution, and no other constant configuration is one. -/
theorem manipulator_pd_gravity_comp_equilibrium (D : ManipulatorDynamics n)
    (hP : P.PosDef) (B : JointMatrix n) (r x : Vec n) :
    CompensatedPD D P B r (fun _ => x) 0 0 ↔ x = r := by
  constructor
  · intro h
    exact rest_of_zero_acceleration (z := (x, 0)) (D := D) (B := B) hP rfl
      (acceleration_eq h 0 le_rfl)
  · rintro rfl
    refine ⟨fun t _ => hasDerivWithinAt_const t (Ici 0) x,
      fun t _ => hasDerivWithinAt_const t (Ici 0) 0, fun t _ => ?_⟩
    simp [pdTorque]

section Uncompensated

open scoped Matrix.Norms.L2Operator

/-- The original equation with zero velocity and acceleration and pure PD torque. -/
def IsUncompensatedEquilibrium (D : ManipulatorDynamics n) (P B : JointMatrix n)
    (r x : Vec n) : Prop :=
  D.M x *ᵥ 0 + D.C x 0 *ᵥ 0 + D.g x = pdTorque P B r x 0

private theorem equilibrium_iff {x : Vec n} :
    IsUncompensatedEquilibrium D P B r x ↔ P *ᵥ (x - r) + D.g x = 0 := by
  simp only [IsUncompensatedEquilibrium, pdTorque, mulVec_zero, zero_add, sub_zero,
    add_eq_zero_iff_neg_eq, eq_comm]

/-- Euclidean norm of the joint vector, as distinct from the product topology's max norm. -/
def jointNorm (x : Vec n) : ℝ := ‖WithLp.toLp 2 x‖

private theorem gain_norm_eq_max [NeZero n] (hP : P.PosDef) :
    ‖P‖ = Finset.univ.sup' Finset.univ_nonempty hP.isHermitian.eigenvalues := by
  conv_lhs => rw [hP.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  change ‖hP.isHermitian.eigenvalues‖ = _
  have pos := hP.posSemidef.eigenvalues_nonneg
  have le (i : Fin n) := Finset.le_sup' hP.isHermitian.eigenvalues (Finset.mem_univ i)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((pos 0).trans (le 0))).mpr
    intro i
    rw [Real.norm_of_nonneg (pos i)]
    exact le i
  · apply Finset.sup'_le
    intro i _
    exact (Real.norm_of_nonneg (pos i)).symm.le.trans (norm_le_pi_norm _ i)

/-- The equilibrium bias is bounded below by the gravity load divided by
the largest eigenvalue of the proportional gain. -/
theorem manipulator_pd_uncompensated_gravity_error [NeZero n] {x : Vec n} (hP : P.PosDef)
    (h : IsUncompensatedEquilibrium D P B r x) :
    P *ᵥ (x - r) + D.g x = 0 ∧ (D.g r ≠ 0 → x ≠ r) ∧
    jointNorm (D.g x) / Finset.univ.sup' Finset.univ_nonempty hP.isHermitian.eigenvalues ≤
      jointNorm (x - r) := by
  have he := equilibrium_iff.mp h
  refine ⟨he, ?_, ?_⟩
  · rintro hg rfl
    exact hg (by simpa using he)
  have hp := (hP.eigenvalues_pos 0).trans_le
    (Finset.le_sup' hP.isHermitian.eigenvalues (Finset.mem_univ 0))
  rw [div_le_iff₀ hp, ← gain_norm_eq_max hP,
    ← add_eq_zero_iff_neg_eq.mp he, mul_comm]
  unfold jointNorm
  rw [WithLp.toLp_neg, norm_neg]
  exact P.l2_opNorm_mulVec (WithLp.toLp 2 (x - r))

private theorem gain_lower {m : ℝ}
    (hm : ∀ y, m * jointNorm y ^ 2 ≤ y ⬝ᵥ (P *ᵥ y)) (x : Vec n) :
    m * jointNorm x ≤ jointNorm (P *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx, jointNorm]
  have hn : 0 < jointNorm x := norm_pos_iff.mpr (by simpa using hx)
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc, ← sq]
  refine (hm x).trans ?_
  have hi := real_inner_le_norm (WithLp.toLp 2 (P *ᵥ x)) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
  exact hi

/-- A lower Rayleigh bound above the gravity Lipschitz constant gives existence
and uniqueness by contraction, and bounds the bias using gravity at the target. -/
theorem manipulator_pd_uncompensated_unique (D : ManipulatorDynamics n)
    (hP : P.PosDef) (B : JointMatrix n) (r : Vec n) {L m : ℝ} (hL : 0 ≤ L) (hlt : L < m)
    (hg : ∀ x y, jointNorm (D.g x - D.g y) ≤ L * jointNorm (x - y))
    (hm : ∀ y, m * jointNorm y ^ 2 ≤ y ⬝ᵥ (P *ᵥ y)) :
    ∃ x, IsUncompensatedEquilibrium D P B r x ∧
      (∀ y, IsUncompensatedEquilibrium D P B r y → y = x) ∧
      jointNorm (x - r) ≤ jointNorm (D.g r) / (m - L) := by
  have hpos := hL.trans_lt hlt
  let F (x : Vec n) := r - P⁻¹ *ᵥ D.g x
  let T (z : EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (F z.ofLp)
  have hF (x : Vec n) : P *ᵥ (F x - r) = -D.g x := by
    unfold F
    rw [sub_right_comm, sub_self, zero_sub, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), one_mulVec]
  have hdiff (x y : Vec n) : m * jointNorm (F x - F y) ≤ L * jointNorm (x - y) := by
    apply (gain_lower hm _).trans
    rw [← sub_sub_sub_cancel_right (F x) (F y) r, mulVec_sub, hF, hF, neg_sub_neg, ← neg_sub (D.g x) (D.g y)]
    simpa only [jointNorm, WithLp.toLp_neg, norm_neg] using hg x y
  have hc : ContractingWith ⟨L / m, div_nonneg hL hpos.le⟩ T := by
    refine ⟨show L / m < 1 from (div_lt_one hpos).mpr hlt, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hd := hdiff x.ofLp y.ofLp
    rw [mul_comm, ← le_div_iff₀ hpos, mul_div_right_comm] at hd
    simp only [jointNorm, WithLp.toLp_sub, WithLp.toLp_ofLp] at hd
    exact hd
  have heq (x : Vec n) :
      IsUncompensatedEquilibrium D P B r x ↔ Function.IsFixedPt T (WithLp.toLp 2 x) := by
    rw [equilibrium_iff, add_eq_zero_iff_eq_neg, ← hF x, (mulVec_injective_of_isUnit
      hP.isUnit).eq_iff, sub_left_inj]
    change x = F x ↔ WithLp.toLp 2 (F x) = WithLp.toLp 2 x
    rw [(WithLp.toLp_injective 2).eq_iff, eq_comm]
  let x := (ContractingWith.fixedPoint T hc).ofLp
  have hx : IsUncompensatedEquilibrium D P B r x := (heq x).mpr hc.fixedPoint_isFixedPt
  refine ⟨x, hx, fun y hy => congrArg WithLp.ofLp (hc.fixedPoint_unique ((heq y).mp hy)), ?_⟩
  have hb := gain_lower hm (x - r)
  rw [add_eq_zero_iff_eq_neg.mp (equilibrium_iff.mp hx)] at hb
  have htri : jointNorm (D.g x) ≤ jointNorm (D.g x - D.g r) + jointNorm (D.g r) := by
    unfold jointNorm
    rw [WithLp.toLp_sub]
    exact norm_le_norm_sub_add _ _
  rw [show jointNorm (-D.g x) = jointNorm (D.g x) by simp [jointNorm]] at hb
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  linarith only [hb, htri, hg x r]

/-- A point mass at the end of a massless rod. -/
def pendulumDynamics (m g l : ℝ) (hm : 0 < m) (hl : 0 < l) : ManipulatorDynamics 1 where
  M _ := (m * l ^ 2) • (1 : JointMatrix 1)
  C _ _ := 0
  g x _ := m * g * l * Real.sin (x 0)
  U x := -(m * g * l) * Real.cos (x 0)
  inertia _ := PosDef.one.smul (mul_pos hm (sq_pos_of_pos hl))
  continuous_C := continuous_const
  dM _ _ := 0
  inertia_deriv x i j := ⟨0, hasFDerivAt_const _ x, fun _ => rfl⟩
  gravity x := by
    let L : Vec 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine ⟨_, (L.hasFDerivAt.cos.const_mul (-(m * g * l))), fun v => ?_⟩
    simp [dotProduct, L]
    ring
  skew _ _ _ := by simp

/-- With the desired angle π/2 + mgl/k, the horizontal configuration π/2
is an exact equilibrium of the uncompensated pendulum, with positive droop mgl/k. -/
theorem pendulum_pd_uncompensated_droop {m g l k : ℝ}
    (hm : 0 < m) (hg : 0 < g) (hl : 0 < l) (hk : 0 < k) (B : JointMatrix 1) :
    let r : Vec 1 := fun _ => Real.pi / 2 + m * g * l / k
    let x : Vec 1 := fun _ => Real.pi / 2
    IsUncompensatedEquilibrium (pendulumDynamics m g l hm hl) (k • 1) B r x ∧
      r 0 - x 0 = m * g * l / k ∧ 0 < r 0 - x 0 := by
  dsimp only
  refine ⟨equilibrium_iff.mpr ?_, by ring, ?_⟩
  · funext i
    simp only [smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.zero_apply, smul_eq_mul, pendulumDynamics, Real.sin_pi_div_two, mul_one]
    field_simp
    ring
  · rw [add_sub_cancel_left]
    exact div_pos (mul_pos (mul_pos hm hg) hl) hk

end Uncompensated
end
end ControlPaperLib.Applications
