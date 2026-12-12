import Mathlib
import ControlPaperLib.Foundations.ContinuousDependence
import ControlPaperLib.OptimalControl.BellmanAndMPC

/-!
# Finite-horizon deterministic Hamilton–Jacobi–Bellman equation

Bardi and Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
Hamilton-Jacobi-Bellman Equations*, Chapter III. We use right-continuous step
controls. The last component of a trajectory accumulates the running cost.
Space-time covectors act on (1, f), so their evaluation includes the time derivative.
-/

set_option autoImplicit false

noncomputable section

namespace ControlPaperLib.OptimalControl.HJB

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace U]

/-- Finite switching trees represent step functions on the entire time axis. -/
inductive Control (U : Type*) where
  | const (u : U)
  | splice (s : ℝ) (left right : Control U)

instance Control.instNonempty [Nonempty U] : Nonempty (Control U) := ⟨.const (Classical.arbitrary U)⟩

/-- At a switch the right-hand control takes effect. -/
def Control.eval : Control U → ℝ → U
  | .const u, _ => u
  | .splice s v w, t => if t < s then v.eval t else w.eval t

omit [TopologicalSpace U] in
private theorem Control.pieces (v : Control U) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ c d, Disjoint (Ioo c d) S →
      ∃ i, ∀ r ∈ Ico c d, v.eval r = i := by
  induction v with
  | const i => exact ⟨∅, finite_empty, fun _ _ _ => ⟨i, fun _ _ => rfl⟩⟩
  | splice t v w ih ik =>
    obtain ⟨S,hS,hv⟩ := ih
    obtain ⟨R,hR,hw⟩ := ik
    refine ⟨insert t (S ∪ R), (hS.union hR).insert t, fun c d h => ?_⟩
    have he := disjoint_union_right.mp (h.mono_right (subset_insert t (S ∪ R)))
    rcases le_or_gt t c with ht | ht
    · obtain ⟨i,hi⟩ := hw c d he.2
      exact ⟨i, fun r hr => (ite_eq_right (not_lt.mpr (ht.trans hr.1))).trans (hi r hr)⟩
    · have hd : d ≤ t := le_of_not_gt fun htd =>
        disjoint_left.mp h ⟨ht,htd⟩ (mem_insert _ _)
      obtain ⟨i,hi⟩ := hv c d he.1
      exact ⟨i, fun r hr => (ite_eq_left (hr.2.trans_le hd)).trans (hi r hr)⟩

/-- Common bounds can always be obtained by taking maxima of individual bounds. -/
structure Problem (E U : Type*) [NormedAddCommGroup E] [TopologicalSpace U] where
  T : ℝ
  horizon : 0 ≤ T
  f : E → U → E
  l : E → U → ℝ
  g : E → ℝ
  M : ℝ≥0
  K : ℝ≥0
  f_bound : ∀ x u, ‖f x u‖ ≤ M
  l_bound : ∀ x u, |l x u| ≤ M
  g_bound : ∀ x, |g x| ≤ M
  f_lip : ∀ u, LipschitzWith K (fun x => f x u)
  l_lip : ∀ u, LipschitzWith K (fun x => l x u)
  g_lip : LipschitzWith K g
  f_cont : ∀ x, Continuous (f x)
  l_cont : ∀ x, Continuous (l x)

namespace Problem

variable (P : Problem E U) {a b c t : ℝ} {x : E} {v w : Control U}
  {X Y : ℝ → E × ℝ}

/-- Dynamics of the physical state and accumulated running cost. -/
def field (u : U) (z : E × ℝ) : E × ℝ := (P.f z.1 u, P.l z.1 u)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem field_bound (u : U) (z : E × ℝ) : ‖P.field u z‖ ≤ P.M := by
  rw [Prod.norm_def]
  exact max_le (P.f_bound _ _) (by simpa [field] using P.l_bound z.1 u)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem field_lip (u : U) (p q : E × ℝ) :
    ‖P.field u p - P.field u q‖ ≤ P.K * ‖p - q‖ := by
  rw [Prod.norm_def]
  exact (max_le ((P.f_lip u).norm_sub_le p.1 q.1)
    ((P.l_lip u).norm_sub_le p.1 q.1)).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) P.K.coe_nonneg)

/-- The right derivative formulation imposes continuity across every switch. -/
def IsArc (v : Control U) (a b : ℝ) (X : ℝ → E × ℝ) : Prop :=
  ContinuousOn X (Icc a b) ∧ ∀ r ∈ Ico a b,
    HasDerivWithinAt X (P.field (v.eval r) (X r)) (Ici r) r

variable {P}

omit [FiniteDimensional ℝ E] in
private theorem IsArc.restrict (h : P.IsArc v a b X) (hac : a ≤ c) (htb : t ≤ b)
    (he : ∀ r ∈ Ico c t, w.eval r = v.eval r) : P.IsArc w c t X := by
  refine ⟨h.1.mono (Icc_subset_Icc hac htb), fun r hr => ?_⟩
  rw [he r hr]
  exact h.2 r ⟨hac.trans hr.1, hr.2.trans_le htb⟩

omit [FiniteDimensional ℝ E] in
private theorem IsArc.join (h : P.IsArc v a c X) (k : P.IsArc w c b Y)
    (hac : a ≤ c) (hcb : c ≤ b) (he : Y c = X c) :
    P.IsArc (.splice c v w) a b (fun r => if r < c then X r else Y r) := by
  let Z := fun r => if r < c then X r else Y r
  have hl : EqOn Z X (Icc a c) := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrc
    · simpa [Z] using he
    · exact ite_eq_left hrc
  have hr : EqOn Z Y (Icc c b) := fun _ hs => ite_eq_right (not_lt.mpr hs.1)
  refine ⟨?_, fun r hrs => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (h.1.congr hl).union_of_isClosed (k.1.congr hr) isClosed_Icc isClosed_Icc
  · change HasDerivWithinAt Z (P.field _ (Z r)) _ _
    rw [Control.eval]
    split_ifs with hrc
    · rw [hl ⟨hrs.1, hrc.le⟩]
      exact (h.2 r ⟨hrs.1, hrc⟩).congr_of_eventuallyEq
        (eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrc))
          (fun _ hlt => ite_eq_left hlt)) (ite_eq_left hrc)
    · have hcr := le_of_not_gt hrc
      rw [hr ⟨hcr, hrs.2.le⟩]
      exact (k.2 r ⟨hcr, hrs.2⟩).congr_of_mem
        (fun _ hs => ite_eq_right (not_lt.mpr (hcr.trans hs))) self_mem_Ici

variable (P)

private theorem constant_solution (u : U) (hab : a ≤ b) (z : E × ℝ) :
    ∃ X : ℝ → E × ℝ, X a = z ∧ ∀ r ∈ Icc a b,
      HasDerivWithinAt X (P.field u (X r)) (Icc a b) r := by
  let r : ℝ≥0 := ⟨P.M * (b - a), mul_nonneg P.M.coe_nonneg (sub_nonneg.mpr hab)⟩
  have hp : IsPicardLindelof (fun _ => P.field u) (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b)
      z r 0 P.M P.K :=
    IsPicardLindelof.of_time_independent (fun q _ => P.field_bound u q)
      (lipschitzWith_iff_norm_sub_le.mpr (P.field_lip u)).lipschitzOnWith
      (by simp [max_eq_left (sub_nonneg.mpr hab)]; exact le_rfl)
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Picard–Lindelöf on each constant piece, concatenated at the actual switching times. -/
theorem exists_arc (v : Control U) (hab : a ≤ b) (z : E × ℝ) :
    ∃ X, X a = z ∧ P.IsArc v a b X := by
  induction v generalizing a b z with
  | const u =>
    obtain ⟨X, h0, hd⟩ := P.constant_solution u hab z
    exact ⟨X, h0, fun r hr => (hd r hr).continuousWithinAt, fun r hr =>
      (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)⟩
  | splice c v w ih ik =>
    by_cases hca : c ≤ a
    · obtain ⟨X, hx, h⟩ := ik hab z
      exact ⟨X, hx, h.restrict le_rfl le_rfl fun r hr => ite_eq_right (not_lt.mpr (hca.trans hr.1))⟩
    by_cases hbc : b ≤ c
    · obtain ⟨X, hx, h⟩ := ih hab z
      exact ⟨X, hx, h.restrict le_rfl le_rfl fun r hr => ite_eq_left (hr.2.trans_le hbc)⟩
    obtain ⟨X, hx, h⟩ := ih (le_of_not_ge hca) z
    obtain ⟨Y, hy, k⟩ := ik (le_of_not_ge hbc) (X c)
    exact ⟨_, (ite_eq_left (lt_of_not_ge hca)).trans hx,
      h.join k (le_of_not_ge hca) (le_of_not_ge hbc) hy⟩

variable {P}

omit [FiniteDimensional ℝ E] in
private theorem IsArc.estimate (h : P.IsArc v a b X) (k : P.IsArc v a b Y)
    (ht : t ∈ Icc a b) :
    ‖X t - Y t‖ ≤ ‖X a - Y a‖ * Real.exp (P.K * (t - a)) := by
  have d := fun r hr => (h.2 r hr).fun_sub (k.2 r hr)
  simpa only [gronwallBound_ε0] using
    norm_le_gronwallBound_of_norm_deriv_right_le (K := P.K) (ε := 0)
      (h.1.fun_sub k.1) d le_rfl (fun r _ => by rw [add_zero]; exact P.field_lip _ _ _) t ht

omit [FiniteDimensional ℝ E] in
/-- Uniqueness holds on the closed interval, including all switch points. -/
theorem IsArc.unique (h : P.IsArc v a b X) (k : P.IsArc v a b Y) (he : X a = Y a) :
    EqOn X Y (Icc a b) := by
  intro r hr
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [he, sub_self, norm_zero, zero_mul] using h.estimate k hr

/-- On every piece the arc is a classical solution up to both endpoints, using
the input of the open piece for its one-sided endpoint derivatives. -/
theorem IsArc.piecewise_C1 (h : P.IsArc v a b X) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ c d, a ≤ c → d ≤ b → c < d → Disjoint (Ioo c d) S →
      ∃ i, (∀ r ∈ Ico c d, v.eval r = i) ∧ ContDiffOn ℝ 1 X (Icc c d) ∧
        ∀ r ∈ Icc c d, HasDerivWithinAt X (P.field i (X r)) (Icc c d) r := by
  obtain ⟨S,hS,hs⟩ := v.pieces
  refine ⟨S,hS,fun c d hac hdb hcd he => ?_⟩
  obtain ⟨i,hi⟩ := hs c d he
  have hx := h.restrict (w := .const i) hac hdb (fun r hr => (hi r hr).symm)
  obtain ⟨Y,hY,hd⟩ := P.constant_solution i hcd.le (X c)
  have hy : P.IsArc (.const i) c d Y :=
    ⟨fun r hr => (hd r hr).continuousWithinAt, fun r hr =>
      (hd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)⟩
  have hxy := hx.unique hy hY.symm
  have hder (r) (hr : r ∈ Icc c d) :
      HasDerivWithinAt X (P.field i (X r)) (Icc c d) r := by
    rw [hxy hr]
    exact (hd r hr).congr_of_mem (fun _ hs => hxy hs) hr
  refine ⟨i,hi,?_,hder⟩
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcd)]
  have hf : Continuous (P.field i) :=
    (lipschitzWith_iff_norm_sub_le.mpr (P.field_lip i)).continuous
  exact ⟨fun r hr => (hder r hr).differentiableWithinAt,
    (hf.comp_continuousOn hx.1).congr fun r hr =>
      (hder r hr).derivWithin (uniqueDiffOn_Icc hcd r hr)⟩

variable (P)

/-- Start at physical state x with zero expenditure. Only times in [a,T] are used. -/
def flow (a : ℝ) (x : E) (v : Control U) : ℝ → E × ℝ :=
  (P.exists_arc v (le_max_left a P.T) (x, 0)).choose

@[simp] theorem flow_start (a : ℝ) (x : E) (v : Control U) :
    P.flow a x v a = (x, 0) :=
  (P.exists_arc v (le_max_left a P.T) (x, 0)).choose_spec.1

theorem flow_arc (a : ℝ) (x : E) (v : Control U) :
    P.IsArc v a P.T (P.flow a x v) :=
  (P.exists_arc v (le_max_left a P.T) (x, 0)).choose_spec.2.restrict
    le_rfl (le_max_right _ _) (fun _ _ => rfl)

theorem flow_bound (v : Control U) (x : E) (ht : t ∈ Icc a P.T) :
    ‖P.flow a x v t - (x, 0)‖ ≤ P.M * (t - a) := by
  have h := P.flow_arc a x v
  simpa only [flow_start] using norm_image_sub_le_of_norm_deriv_right_le_segment
    h.1 h.2 (fun _ _ => P.field_bound _ _) t ht

private theorem flow_deriv (v : Control U) (x : E) (ht : t ∈ Ico a P.T) :
    HasDerivWithinAt (fun r => (r, (P.flow a x v r).1))
      (1, P.f (P.flow a x v t).1 (v.eval t)) (Ici t) t ∧
    HasDerivWithinAt (fun r => (P.flow a x v r).2)
      (P.l (P.flow a x v t).1 (v.eval t)) (Ici t) t := by
  have h := (P.flow_arc a x v).2 t ht
  exact ⟨((hasDerivAt_id' t).hasDerivWithinAt (s := Ici t)).prodMk
    ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t h),
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t h⟩

/-- The cost component is the actual interval integral, also across switches. -/
theorem running_integral (v : Control U) (x : E) (ht : t ∈ Icc a P.T) :
    let L := fun r => P.l (P.flow a x v r).1 (v.eval r)
    IntervalIntegrable L volume a t ∧ (∫ r in a..t, L r) = (P.flow a x v t).2 := by
  intro L
  let C := fun r => (P.flow a x v r).2
  have hc : ContinuousOn C (Icc a t) :=
    (P.flow_arc a x v).1.snd.mono (Icc_subset_Icc le_rfl ht.2)
  have hd : ∀ r ∈ Ioo a t, HasDerivWithinAt C (L r) (Ioi r) r :=
    fun r hr => (P.flow_deriv v x (show r ∈ Ico a P.T from
      ⟨hr.1.le, hr.2.trans_le ht.2⟩)).2.mono Ioi_subset_Ici_self
  have hi : IntegrableOn (fun r => L r + P.M) (Ioc a t) := by
    apply intervalIntegral.integrableOn_deriv_right_of_nonneg
      (g := fun r => C r + P.M * r) (hc.fun_add (by fun_prop))
    · intro r hr
      simpa only [mul_one] using (hd r hr).fun_add
        (((hasDerivAt_id' r).const_mul (P.M : ℝ)).hasDerivWithinAt (s := Ioi r))
    · intro r _
      exact neg_le_iff_add_nonneg.mp (abs_le.mp (P.l_bound _ _)).1
  have hi' : IntervalIntegrable L volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    simpa only [Pi.sub_def, add_sub_cancel_right] using
      hi.sub (integrableOn_const (C := (P.M : ℝ)) (by simp [Real.volume_Ioc]))
  refine ⟨hi', ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hc hd hi']
  simp [C]

private theorem restart (hat : a ≤ t) (ht : t ≤ P.T) (x : E) (v w : Control U)
    (h : ∀ r ∈ Ico t P.T, v.eval r = w.eval r) :
    P.flow a x v P.T = P.flow t (P.flow a x v t).1 w P.T + (0, (P.flow a x v t).2) := by
  let X := P.flow a x v
  let Y := P.flow t (X t).1 w
  let d : E × ℝ := (0, (X t).2)
  have hx : P.IsArc w t P.T X :=
    (P.flow_arc a x v).restrict hat le_rfl fun r hr => (h r hr).symm
  have hy := P.flow_arc t (X t).1 w
  have hz : P.IsArc w t P.T (fun r => Y r + d) := by
    refine ⟨hy.1.add continuousOn_const, fun r hr => ?_⟩
    simpa only [Y, d, field, Prod.fst_add, add_zero] using (hy.2 r hr).add_const d
  exact hx.unique hz (by simp [Y, d]) (right_mem_Icc.mpr ht)

/-- Total cost of one admissible control. -/
def cost (z : ℝ × E) (v : Control U) : ℝ :=
  (P.flow z.1 z.2 v P.T).2 + P.g (P.flow z.1 z.2 v P.T).1

/-- The infimum does not require an optimal step control to exist. -/
def value (z : ℝ × E) : ℝ := ⨅ v, P.cost z v

/-- Closed space-time strip. -/
def strip : Set (ℝ × E) := {z | z.1 ∈ Icc 0 P.T}

private theorem cost_bound {z : ℝ × E} (hz : z ∈ P.strip) (v : Control U) :
    |P.cost z v| ≤ P.M * P.T + P.M := by
  have h := (norm_snd_le _).trans (P.flow_bound v z.2 (right_mem_Icc.mpr hz.2))
  simp only [Prod.snd_sub, sub_zero, Real.norm_eq_abs] at h
  exact (abs_add_le _ _).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hz.1) P.M.coe_nonneg)) (P.g_bound _))

private theorem value_le {z : ℝ × E} (hz : z ∈ P.strip) (v : Control U) :
    P.value z ≤ P.cost z v :=
  ciInf_le ⟨_, forall_mem_range.mpr fun w => (abs_le.mp (P.cost_bound hz w)).1⟩ v

variable [Nonempty U]

theorem value_bound {z : ℝ × E} (hz : z ∈ P.strip) :
    |P.value z| ≤ P.M * P.T + P.M := by
  let v := Control.const (Classical.arbitrary U)
  exact abs_le.mpr ⟨le_ciInf fun w => (abs_le.mp (P.cost_bound hz w)).1,
    (P.value_le hz v).trans (abs_le.mp (P.cost_bound hz v)).2⟩

@[simp] theorem terminal (x : E) : P.value (P.T, x) = P.g x := by
  simp [value, cost, ciInf_const]

omit [Nonempty U] in
private theorem split_cost (hat : a ≤ t) (ht : t ≤ P.T) (x : E) (v w : Control U)
    (h : ∀ r ∈ Ico t P.T, v.eval r = w.eval r) :
    P.cost (a, x) v = (P.flow a x v t).2 + P.cost (t, (P.flow a x v t).1) w := by
  simp only [cost, P.restart hat ht x v w h, Prod.fst_add, Prod.snd_add, add_zero]
  ring

private theorem dpp_le (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ P.T) (x : E) (v : Control U) :
    P.value (a, x) ≤ (P.flow a x v t).2 + P.value (t, (P.flow a x v t).1) := by
  apply sub_le_iff_le_add'.mp
  apply le_ciInf
  intro w
  let u := Control.splice t v w
  have h : P.IsArc v a t (P.flow a x u) :=
    (P.flow_arc a x u).restrict le_rfl ht fun _ hr => (ite_eq_left hr.2).symm
  have k := (P.flow_arc a x v).restrict (w := v) le_rfl ht (fun _ _ => rfl)
  have he : P.flow a x u t = P.flow a x v t :=
    h.unique k (by simp) (right_mem_Icc.mpr hat)
  have hc := P.value_le (z := (a, x)) ⟨ha, hat.trans ht⟩ u
  rw [P.split_cost hat ht x u w (fun _ hr => ite_eq_right (not_lt.mpr hr.1)), he] at hc
  exact sub_le_iff_le_add'.mpr hc

private theorem le_dpp (hat : a ≤ t) (ht : t ≤ P.T) (ht0 : 0 ≤ t) (x : E) {d : ℝ}
    (h : ∀ v, d ≤ (P.flow a x v t).2 + P.value (t, (P.flow a x v t).1)) :
    d ≤ P.value (a, x) := by
  apply le_ciInf
  intro v
  rw [P.split_cost hat ht x v v fun _ _ => rfl]
  exact (h v).trans (add_le_add le_rfl (P.value_le ⟨ht0, ht⟩ v))

/-- Dynamic programming at every intermediate time b (in particular b = a + h). -/
theorem dynamic_programming (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P.T) (x : E) :
    P.value (a, x) = sInf (range fun v : Control U =>
      (∫ r in a..b, P.l (P.flow a x v r).1 (v.eval r)) + P.value (b, (P.flow a x v b).1)) := by
  have he (v : Control U) := (P.running_integral v x (show b ∈ Icc a P.T from ⟨hab, hb⟩)).2
  simp_rw [he]
  have h := P.dpp_le ha hab hb x
  exact le_antisymm (le_ciInf h) (P.le_dpp hab hb (ha.trans hab) x
    fun v => ciInf_le ⟨_, forall_mem_range.mpr h⟩ v)

/-- Uniform spatial Lipschitz constant from the augmented Grönwall estimate. -/
def spaceLip : ℝ := (1 + P.K) * Real.exp (P.K * P.T)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty U] in
private theorem spaceLip_nonneg : 0 ≤ P.spaceLip := by unfold spaceLip; positivity

private theorem value_difference (ht : t ∈ Icc 0 P.T) (x y : E) :
    P.value (t, x) - P.spaceLip * ‖x - y‖ ≤ P.value (t, y) := by
  apply le_ciInf
  intro v
  have h := (P.flow_arc t x v).estimate (P.flow_arc t y v) (right_mem_Icc.mpr ht.2)
  have hd : ‖P.flow t x v P.T - P.flow t y v P.T‖ ≤
      ‖x - y‖ * Real.exp (P.K * P.T) := by
    rw [flow_start, flow_start, Prod.norm_def ((x, (0 : ℝ)) - (y, (0 : ℝ)))] at h
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) P.K.coe_nonneg)) (norm_nonneg _))
  have hc := (norm_snd_le _).trans hd
  have hg := (P.g_lip.norm_sub_le (P.flow t x v P.T).1 (P.flow t y v P.T).1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hd) P.K.coe_nonneg)
  simp only [Prod.snd_sub, Real.norm_eq_abs] at hc hg
  have hv := P.value_le (z := (t,x)) ht v
  simp only [spaceLip, cost] at hv ⊢
  linarith only [hv, (abs_le.mp hc).2, (abs_le.mp hg).2]

theorem value_space_lipschitz (ht : t ∈ Icc 0 P.T) (x y : E) :
    |P.value (t, x) - P.value (t, y)| ≤ P.spaceLip * ‖x - y‖ := by
  have h := P.value_difference ht y x
  rw [norm_sub_rev y] at h
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [P.value_difference ht x y]⟩

private theorem value_time (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ P.T) (x : E) :
    |P.value (a, x) - P.value (t, x)| ≤ (1 + P.spaceLip) * P.M * (t - a) := by
  have aux (v : Control U) :
      |(P.flow a x v t).2 + P.value (t, (P.flow a x v t).1) - P.value (t, x)| ≤
        (1 + P.spaceLip) * P.M * (t - a) := by
    have h := P.flow_bound v x (show t ∈ Icc a P.T from ⟨hat, ht⟩)
    have hc := (norm_snd_le _).trans h
    simp only [Prod.snd_sub, sub_zero, Real.norm_eq_abs] at hc
    have hs := (P.value_space_lipschitz ⟨ha.trans hat, ht⟩ (P.flow a x v t).1 x).trans
      (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h) P.spaceLip_nonneg)
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add hc hs).trans_eq (by ring))
  apply abs_le.mpr
  constructor
  · suffices h : P.value (t, x) - (1 + P.spaceLip) * P.M * (t - a) ≤ P.value (a, x) by
      linarith only [h]
    apply P.le_dpp hat ht (ha.trans hat)
    intro v
    linarith only [(abs_le.mp (aux v)).1]
  · let v := Control.const (Classical.arbitrary U)
    linarith only [P.dpp_le ha hat ht x v, (abs_le.mp (aux v)).2]

/-- Joint Lipschitz regularity for the product (maximum) metric. -/
theorem value_lipschitz : ∃ L, LipschitzOnWith L P.value P.strip := by
  have hp := P.spaceLip_nonneg
  let C : ℝ := (1 + P.spaceLip) * P.M
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨⟨C + P.spaceLip, add_nonneg hc hp⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  rintro ⟨a, x⟩ ha ⟨b, y⟩ hb
  change a ∈ Icc 0 P.T at ha
  change b ∈ Icc 0 P.T at hb
  have h : dist (P.value (a,x)) (P.value (b,x)) ≤ C * dist a b := by
    rcases le_total a b with h | h
    · rw [Real.dist_eq, dist_comm a b, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact P.value_time ha.1 h hb.2 x
    · rw [dist_comm, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact P.value_time hb.1 h ha.2 x
  have k : dist (P.value (b,x)) (P.value (b,y)) ≤ P.spaceLip * dist x y := by
    rw [Real.dist_eq, dist_eq_norm]
    exact P.value_space_lipschitz hb x y
  apply (dist_triangle _ (P.value (b,x)) _).trans
  change _ ≤ (C + P.spaceLip) * dist (a,x) (b,y)
  rw [add_mul, Prod.dist_eq]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
    (k.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hp))

/-- Bounded uniform continuity only on the closed strip, with no extension hypotheses. -/
def BUC (u : ℝ × E → ℝ) : Prop :=
  (∃ B : ℝ, ∀ z ∈ P.strip, |u z| ≤ B) ∧ UniformContinuousOn u P.strip

theorem value_buc : P.BUC P.value :=
  ⟨⟨_, fun _ hz => P.value_bound hz⟩, P.value_lipschitz.choose_spec.uniformContinuousOn⟩

/-- HJB operator on a space-time differential p. By linearity,
p (1,f) = p (1,0) + p (0,f), the time derivative plus the spatial pairing. -/
def hjb (x : E) (p : ℝ × E →L[ℝ] ℝ) : ℝ :=
  -(⨅ u, p (1, P.f x u) + P.l x u)

/-- Test functions need only be Fréchet differentiable at the contact point. -/
def Subsolution (u : ℝ × E → ℝ) : Prop :=
  ∀ z : ℝ × E, z.1 ∈ Ioo 0 P.T → ∀ (φ : ℝ × E → ℝ) (p : ℝ × E →L[ℝ] ℝ),
    HasFDerivAt φ p z → IsLocalMax (u - φ) z → P.hjb z.2 p ≤ 0

/-- A lower test gives the reverse inequality. -/
def Supersolution (u : ℝ × E → ℝ) : Prop :=
  ∀ z : ℝ × E, z.1 ∈ Ioo 0 P.T → ∀ (φ : ℝ × E → ℝ) (p : ℝ × E →L[ℝ] ℝ),
    HasFDerivAt φ p z → IsLocalMin (u - φ) z → 0 ≤ P.hjb z.2 p

/-- Terminal-value viscosity solution on the closed strip. -/
def Solution (u : ℝ × E → ℝ) : Prop :=
  ContinuousOn u P.strip ∧ P.Subsolution u ∧ P.Supersolution u ∧ ∀ x, u (P.T,x) = P.g x

variable [CompactSpace U]

omit [FiniteDimensional ℝ E] in
/-- Compactness turns the Hamiltonian infimum into a minimum. -/
theorem hjb_min (x : E) (p : ℝ × E →L[ℝ] ℝ) :
    ∃ u, P.hjb x p = -(p (1, P.f x u) + P.l x u) ∧
      ∀ v, p (1, P.f x u) + P.l x u ≤ p (1, P.f x v) + P.l x v := by
  let F := fun u => p (1, P.f x u) + P.l x u
  have hc : Continuous F :=
    (p.continuous.comp (continuous_const.prodMk (P.f_cont x))).add (P.l_cont x)
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have h (v) : F u ≤ F v := hu (mem_univ v)
  exact ⟨u, congrArg Neg.neg (le_antisymm (ciInf_le ⟨_, forall_mem_range.mpr h⟩ u)
    (le_ciInf h)), h⟩

omit [CompactSpace U] in
theorem value_subsolution : P.Subsolution P.value := by
  rintro ⟨a, x⟩ ha φ p hd hm
  change a ∈ Ioo 0 P.T at ha
  apply neg_nonpos.mpr
  apply le_ciInf
  intro u
  let v := Control.const u
  let Z := fun r => (r, (P.flow a x v r).1)
  let C := fun r => (P.flow a x v r).2
  have hZ : Z a = (a,x) := by simp [Z]
  have hC : C a = 0 := by simp [C]
  have h := P.flow_deriv v x (left_mem_Ico.mpr ha.2)
  rw [flow_start] at h
  have hd' : HasFDerivAt φ p (Z a) := hZ.symm ▸ hd
  have hx : HasDerivWithinAt Z (1, P.f x u) (Ioi a) a := h.1.mono Ioi_subset_Ici_self
  have hc : HasDerivWithinAt C (P.l x u) (Ioi a) a := h.2.mono Ioi_subset_Ici_self
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show a ∉ Ioi a from lt_irrefl a)).mp
    ((hd'.comp_hasDerivWithinAt a hx).fun_add hc)
  have hmax : ∀ᶠ z in 𝓝 (Z a), P.value z - φ z ≤ P.value (a,x) - φ (a,x) := by
    rw [hZ]
    exact hm
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.2),
    hx.continuousWithinAt.tendsto.eventually hmax] with r hr hrt hφ
  rw [slope_def_field]
  apply div_nonneg _ (sub_nonneg.mpr (le_of_lt hr))
  simp only [Function.comp_apply, hZ, hC]
  have hv : P.value (a,x) ≤ C r + P.value (Z r) :=
    P.dpp_le ha.1.le (le_of_lt hr) (le_of_lt hrt) x v
  linarith only [hφ, hv]

omit [Nonempty U] [CompactSpace U] [FiniteDimensional ℝ E] in
private theorem tangent_difference (p : ℝ × E →L[ℝ] ℝ) (x y : E) (u : U) :
    p (1, P.f x u) + P.l x u - (p (1, P.f y u) + P.l y u) ≤
      (‖p‖ + 1) * P.K * ‖x - y‖ := by
  have hf : ‖((1 : ℝ), P.f x u) - (1, P.f y u)‖ ≤ P.K * ‖x - y‖ := by
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      max_eq_right (norm_nonneg _)] using
      (show ‖P.f x u - P.f y u‖ ≤ P.K * ‖x - y‖ from (P.f_lip u).norm_sub_le _ _)
  have hp := (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  have hl := (P.l_lip u).norm_sub_le x y
  rw [map_sub, Real.norm_eq_abs] at hp
  rw [Real.norm_eq_abs] at hl
  linarith only [(abs_le.mp hp).2, (abs_le.mp hl).2]

omit [Nonempty U] [CompactSpace U] in
private theorem linear_gain (v : Control U) (p : ℝ × E →L[ℝ] ℝ)
    (hat : a ≤ t) (ht : t ≤ P.T) (m : ℝ)
    (h : ∀ r ∈ Ico a t, ∀ u, m ≤ p (1, P.f (P.flow a x v r).1 u) +
      P.l (P.flow a x v r).1 u) :
    p (a,x) + m * (t - a) ≤ p (t, (P.flow a x v t).1) + (P.flow a x v t).2 := by
  let Z := fun r => (r, (P.flow a x v r).1)
  let B := fun r => p (Z r) + (P.flow a x v r).2
  have hc := (P.flow_arc a x v).1.mono (Icc_subset_Icc le_rfl ht)
  have hb : ContinuousOn B (Icc a t) :=
    (p.continuous.comp_continuousOn (continuousOn_id.prodMk hc.fst)).add hc.snd
  have hd (r) (hr : r ∈ Ico a t) := P.flow_deriv v x
    (show r ∈ Ico a P.T from ⟨hr.1, hr.2.trans_le ht⟩)
  have hd' : ∀ r ∈ Ico a t, HasDerivWithinAt B
      (p (1, P.f (P.flow a x v r).1 (v.eval r)) + P.l (P.flow a x v r).1 (v.eval r))
      (Ici r) r := fun r hr =>
    (p.hasFDerivAt.comp_hasDerivWithinAt r (hd r hr).1).fun_add (hd r hr).2
  have D (r : ℝ) : HasDerivAt (fun s => p (a,x) + m * (s - a)) m r := by
    simpa only [mul_one] using
      (((hasDerivAt_id' r).sub_const a).const_mul m).const_add (p (a,x))
  exact image_le_of_deriv_right_le_deriv_boundary (by fun_prop)
    (fun r _ => (D r).hasDerivWithinAt) (by simp [B, Z]) hb hd'
    (fun r hr => h r hr (v.eval r)) (right_mem_Icc.mpr hat)

omit [Nonempty U] [CompactSpace U] in
private theorem short_step {R : ℝ} (hR : 0 < R) (ha : a < P.T) (x : E) :
    ∃ b ∈ Ioc a P.T, ∀ v r, r ∈ Icc a b →
      ‖(r, (P.flow a x v r).1) - (a,x)‖ ≤ (1 + P.M) * (r - a) ∧
      (1 + P.M) * (r - a) < R := by
  obtain ⟨d, hd, hdR⟩ := exists_pos_mul_lt hR (1 + P.M)
  refine ⟨min P.T (a+d), ⟨lt_min ha (by linarith), min_le_left _ _⟩, fun v r hr => ?_⟩
  have h := (norm_fst_le _).trans (P.flow_bound v x
    (show r ∈ Icc a P.T from ⟨hr.1, hr.2.trans (min_le_left _ _)⟩))
  have hn := sub_nonneg.mpr hr.1
  constructor
  · rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_of_nonneg hn, add_mul,
      one_mul]
    exact max_le (le_add_of_nonneg_right (mul_nonneg P.M.coe_nonneg hn))
      (h.trans (le_add_of_nonneg_left hn))
  · exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hr.2.trans (min_le_right _ _)))
      (by positivity : (0 : ℝ) ≤ 1 + P.M)).trans_lt hdR

/-- A strict positive lower bound on all linearized running costs would improve
the DPP lower bound by a fixed positive amount, independently of the switching tree. -/
theorem value_supersolution : P.Supersolution P.value := by
  rintro ⟨a, x⟩ ha φ p hd hm
  change a ∈ Ioo 0 P.T at ha
  change 0 ≤ P.hjb x p
  obtain ⟨u, he, hu⟩ := P.hjb_min x p
  rw [he, neg_nonneg]
  by_contra! hpos
  let m := (p (1, P.f x u) + P.l x u) / 2
  have hm0 : 0 < m := half_pos hpos
  obtain ⟨ε, hε, hεm⟩ := exists_pos_mul_lt hm0 (1 + P.M)
  obtain ⟨d, hd0, hdm⟩ := exists_pos_mul_lt hm0 ((‖p‖ + 1) * P.K)
  have hmin : ∀ᶠ z in 𝓝 (a,x), P.value (a,x) - φ (a,x) ≤ P.value z - φ z := hm
  obtain ⟨R, hR, hnear⟩ := Metric.eventually_nhds_iff.mp (hmin.and (hd.isLittleO.bound hε))
  obtain ⟨b, hb, hs⟩ := P.short_step (lt_min hR hd0) ha.2 x
  have hstep := sub_pos.mpr hb.1
  apply (not_le.mpr (lt_add_of_pos_right (P.value (a,x))
    (mul_pos (sub_pos.mpr hεm) hstep)))
  apply P.le_dpp hb.1.le hb.2 (ha.1.le.trans hb.1.le)
  intro v
  have hg := P.linear_gain (x := x) v p hb.1.le hb.2 m (by
    intro r hr w
    have h := hs v r (Ico_subset_Icc_self hr)
    have hk : ‖x - (P.flow a x v r).1‖ ≤ d := by
      rw [norm_sub_rev]
      exact (norm_snd_le _).trans (h.1.trans (h.2.le.trans (min_le_right _ _)))
    have hl := (P.tangent_difference p x (P.flow a x v r).1 w).trans
      (mul_le_mul_of_nonneg_left hk (by positivity))
    dsimp only [m] at hdm ⊢
    linarith only [hl, hdm, hu w])
  have h := hs v b (right_mem_Icc.mpr hb.1.le)
  obtain ⟨hmin', hlin⟩ := hnear (show dist (b, (P.flow a x v b).1) (a,x) < R by
    rw [dist_eq_norm]
    exact h.1.trans_lt (h.2.trans_le (min_le_left _ _)))
  simp only [Real.norm_eq_abs, map_sub] at hlin
  have herr := (abs_le.mp (hlin.trans (mul_le_mul_of_nonneg_left h.1 hε.le))).1
  linarith only [hmin', herr, hg]

theorem value_solution : P.Solution P.value :=
  ⟨P.value_buc.2.continuousOn, P.value_subsolution, P.value_supersolution, P.terminal⟩

/-! ## Comparison on an unbounded strip

The doubling penalty uses two space-time points. Write δ = r². The two spatial
quadratics give compact upper level sets, while η / t excludes the open lower
time face. Both time derivatives of the squared time difference cancel.
-/

section Comparison

variable {P} {u q : ℝ × E → ℝ} {z w' : ℝ × E} {η r A d B ε : ℝ}

private def sep (z w : ℝ × E) : ℝ := (z.1 - w.1)^2 + ‖z.2 - w.2‖^2

private def penalty (T η r A : ℝ) (z w : ℝ × E) : ℝ :=
  A * sep z w + r^2 * (‖z.2‖^2 + ‖w.2‖^2) + η * (T - z.1) + η / z.1

private def score (T η r A : ℝ) (u q : ℝ × E → ℝ) (z w : ℝ × E) : ℝ :=
  u z - q w - penalty T η r A z w

private def Maximizes (T η r A d : ℝ) (u q : ℝ × E → ℝ) (z w : ℝ × E) : Prop :=
  ∀ z' w' : ℝ × E, z'.1 ∈ Icc d T → w'.1 ∈ Icc 0 T →
    score T η r A u q z' w' ≤ score T η r A u q z w

omit [FiniteDimensional ℝ E] in
private theorem directional_penalty {T : ℝ} (ht : 0 < z.1)
    {D : (ℝ × E) × (ℝ × E) →L[ℝ] ℝ}
    (hd : HasFDerivAt (fun j : (ℝ × E) × (ℝ × E) => penalty T η r A j.1 j.2) D (z,w'))
    (F G : E) :
    D ((1,F),(1,G)) =
      2*A*⟪z.2-w'.2, F-G⟫ + 2*r^2*(⟪z.2,F⟫ + ⟪w'.2,G⟫) - η - η / z.1^2 := by
  let X := fun h : ℝ => z.2 + h • F
  let Y := fun h : ℝ => w'.2 + h • G
  let t := fun h : ℝ => z.1 + h
  let s := fun h : ℝ => w'.1 + h
  have hx : HasDerivAt X F 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const F).const_add z.2
  have hy : HasDerivAt Y G 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const G).const_add w'.2
  have ht' : HasDerivAt t 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add z.1
  have hs : HasDerivAt s 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add w'.1
  have hpath := (ht'.prodMk hx).prodMk (hs.prodMk hy)
  have hp : HasFDerivAt (fun j : (ℝ × E) × (ℝ × E) => penalty T η r A j.1 j.2) D
      ((t 0, X 0), (s 0, Y 0)) := by simpa [X,Y,t,s] using hd
  have h₁ := (((ht'.fun_sub hs).fun_pow 2).fun_add (hx.fun_sub hy).norm_sq).const_mul A
  have h₂ := (hx.norm_sq.fun_add hy.norm_sq).const_mul (r^2)
  have h₃ := (ht'.const_sub T).const_mul η
  have h₄ := (hasDerivAt_const (0 : ℝ) η).fun_div ht' (by simpa [t] using ht.ne')
  have htangent : HasDerivAt (fun h => penalty T η r A (t h,X h) (s h,Y h))
      (D ((1,F),(1,G))) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun h => ((t h,X h),(s h,Y h)))
      (l := fun j => penalty T η r A j.1 j.2) 0 hp hpath
  have he := htangent.unique (((h₁.fun_add h₂).fun_add h₃).fun_add h₄)
  rw [he]
  simp [X, Y, t, s]
  ring

omit [FiniteDimensional ℝ E] in
private theorem contact_inequality (hu : P.Subsolution u) (hq : P.Supersolution q)
    (hd : 0 < d) (ht : z.1 ∈ Ioo d P.T) (hs : w'.1 ∈ Ioo 0 P.T)
    (hmax : Maximizes P.T η r A d u q z w') :
    ∃ i : U, η + η / z.1^2 ≤
      2*A*⟪z.2-w'.2, P.f z.2 i - P.f w'.2 i⟫ +
      2*r^2*(⟪z.2, P.f z.2 i⟫ + ⟪w'.2, P.f w'.2 i⟫) + (P.l z.2 i - P.l w'.2 i) := by
  let J := fun j : (ℝ × E) × (ℝ × E) => penalty P.T η r A j.1 j.2
  have ht0 := hd.trans ht.1
  have hJ : DifferentiableAt ℝ J (z, w') := by
    unfold J penalty sep
    have hx : DifferentiableAt ℝ (fun j : (ℝ × E) × (ℝ × E) => j.1.2) (z,w') := by fun_prop
    have hy : DifferentiableAt ℝ (fun j : (ℝ × E) × (ℝ × E) => j.2.2) (z,w') := by fun_prop
    have ht' : DifferentiableAt ℝ (fun j : (ℝ × E) × (ℝ × E) =>
        (j.1.1 - j.2.1)^2) (z,w') := by fun_prop
    have hb : DifferentiableAt ℝ (fun j : (ℝ × E) × (ℝ × E) =>
        η * (P.T - j.1.1)) (z,w') := by fun_prop
    have hc : DifferentiableAt ℝ (fun j : (ℝ × E) × (ℝ × E) =>
        η / j.1.1) (z,w') := by fun_prop (disch := exact ht0.ne')
    exact (((((ht'.add ((hx.sub hy).norm_sq ℝ)).const_mul A).add
      (((hx.norm_sq ℝ).add (hy.norm_sq ℝ)).const_mul (r^2))).add hb).add hc)
  let D := fderiv ℝ J (z, w')
  have hD : HasFDerivAt J D (z,w') := hJ.hasFDerivAt
  let p := D.comp ((ContinuousLinearMap.id ℝ (ℝ × E)).prod (0 : ℝ × E →L[ℝ] ℝ × E))
  let k := -(D.comp ((0 : ℝ × E →L[ℝ] ℝ × E).prod (ContinuousLinearMap.id ℝ (ℝ × E))))
  have hp : HasFDerivAt (fun c => penalty P.T η r A c w') p z :=
    HasFDerivAt.comp (f := fun c => (c,w')) (g := J) (𝕜 := ℝ) z hD
      ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const w' z))
  have hk : HasFDerivAt (fun c => -penalty P.T η r A z c) k w' :=
    (HasFDerivAt.comp (f := fun c => (z,c)) (g := J) (𝕜 := ℝ) w' hD
      ((hasFDerivAt_const (𝕜 := ℝ) z w').prodMk (hasFDerivAt_id w'))).neg
  have hu' := hu z ⟨ht0,ht.2⟩ _ _ hp (by
    have hn : ∀ᶠ c : ℝ × E in 𝓝 z, c.1 ∈ Ioo d P.T :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [hn] with c hc
    have hm := hmax c w' (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hs)
    change u c - penalty P.T η r A c w' ≤ u z - penalty P.T η r A z w'
    unfold score at hm
    linarith only [hm])
  have hq' := hq w' hs _ _ hk (by
    have hn : ∀ᶠ c : ℝ × E in 𝓝 w', c.1 ∈ Ioo 0 P.T :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds hs.1 hs.2)
    filter_upwards [hn] with c hc
    have hm := hmax z c (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hc)
    change q w' - -penalty P.T η r A z w' ≤ q c - -penalty P.T η r A z c
    unfold score at hm
    linarith only [hm])
  obtain ⟨i, hi, _⟩ := P.hjb_min w'.2 k
  obtain ⟨j, hj, hji⟩ := P.hjb_min z.2 p
  rw [hi] at hq'
  rw [hj] at hu'
  refine ⟨i, ?_⟩
  have he : D ((1,P.f z.2 i),(1,P.f w'.2 i)) =
      p (1,P.f z.2 i) - k (1,P.f w'.2 i) := by
    simp only [p, k, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, neg_apply,
      sub_neg_eq_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hh := directional_penalty ht0 hD (P.f z.2 i) (P.f w'.2 i)
  linarith only [hh, he, hu', hq', hji i]

omit [FiniteDimensional ℝ E] in
private theorem contact_bound (hu : P.Subsolution u) (hq : P.Supersolution q)
    (hd : 0 < d) (ht : z.1 ∈ Ioo d P.T) (hs : w'.1 ∈ Ioo 0 P.T)
    (hmax : Maximizes P.T η r A d u q z w') (hη : 0 < η) (hr : 0 < r) (hA : 0 < A)
    (hx : r * ‖z.2‖ ≤ B + 1) (hy : r * ‖w'.2‖ ≤ B + 1)
    (hdist : ‖z.2 - w'.2‖ < ε) (hsep : A * sep z w' ≤ 2*ε) :
    η ≤ 5*P.K*ε + 4*(B+1)*P.M*r := by
  obtain ⟨i, hi⟩ := contact_inequality hu hq hd ht hs hmax
  have hf := (abs_le.mp (abs_real_inner_le_norm (z.2-w'.2)
    (P.f z.2 i - P.f w'.2 i))).2.trans
      (mul_le_mul_of_nonneg_left ((P.f_lip i).norm_sub_le _ _) (norm_nonneg _))
  have hsq : A * ‖z.2 - w'.2‖^2 ≤ 2*ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hA.le).trans hsep
  have hF := mul_le_mul_of_nonneg_left hf hA.le
  have hf' := mul_le_mul_of_nonneg_left hsq P.K.coe_nonneg
  have hl := ((P.l_lip i).norm_sub_le z.2 w'.2).trans
    (mul_le_mul_of_nonneg_left hdist.le P.K.coe_nonneg)
  rw [Real.norm_eq_abs] at hl
  have hR (y : E) (h : r * ‖y‖ ≤ B+1) : r^2 * ⟪y, P.f y i⟫ ≤ (B+1)*P.M*r := by
    have hj := (abs_le.mp (abs_real_inner_le_norm y (P.f y i))).2.trans
      (mul_le_mul_of_nonneg_left (P.f_bound _ _) (norm_nonneg _))
    have hb := mul_le_mul_of_nonneg_right h (mul_nonneg P.M.coe_nonneg hr.le)
    linarith only [hb, mul_le_mul_of_nonneg_left hj (sq_nonneg r)]
  linarith only [hi, hF, hf', (abs_le.mp hl).2, hR _ hx, hR _ hy,
    div_nonneg hη.le (sq_nonneg z.1)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem level_bounds {T : ℝ} (hη : 0 < η) (hA : 0 < A)
    (ht : z.1 ∈ Ioc 0 T) (hb : u z - q w' ≤ B)
    (hp : 0 < score T η r A u q z w') :
    r * ‖z.2‖ ≤ B+1 ∧ r * ‖w'.2‖ ≤ B+1 ∧ A * sep z w' ≤ B ∧ η / z.1 ≤ B ∧
      score T η r A u q z w' ≤ u z - q w' := by
  have h₁ : 0 ≤ A * sep z w' := by unfold sep; positivity
  have h₂ := mul_nonneg (sq_nonneg r) (sq_nonneg ‖z.2‖)
  have h₃ := mul_nonneg (sq_nonneg r) (sq_nonneg ‖w'.2‖)
  have h₄ := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
  have h₅ := div_nonneg hη.le ht.1.le
  unfold score penalty at hp ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hp,hb,h₁,h₃,h₄,h₅,sq_nonneg (r*‖z.2‖ - 1/2)]
  · linarith only [hp,hb,h₁,h₂,h₄,h₅,sq_nonneg (r*‖w'.2‖ - 1/2)]
  · linarith only [hp,hb,h₂,h₃,h₄,h₅]
  · linarith only [hp,hb,h₁,h₂,h₃,h₄]
  · linarith only [h₁,h₂,h₃,h₄,h₅]

omit [Nonempty U] [CompactSpace U] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem score_continuous (hu : ContinuousOn u P.strip) (hq : ContinuousOn q P.strip)
    {S : Set ((ℝ × E) × (ℝ × E))} (hz : ∀ j ∈ S, j.1 ∈ P.strip)
    (hw : ∀ j ∈ S, j.2 ∈ P.strip) (hn : ∀ j ∈ S, j.1.1 ≠ 0) :
    ContinuousOn (fun j => score P.T η r A u q j.1 j.2) S := by
  have h₁ := hu.comp (continuous_fst.continuousOn (s := S)) (fun j hj => hz j hj)
  have h₂ := hq.comp (continuous_snd.continuousOn (s := S)) (fun j hj => hw j hj)
  have h : Continuous (fun j : (ℝ × E) × (ℝ × E) =>
      A * sep j.1 j.2 + r^2 * (‖j.1.2‖^2 + ‖j.2.2‖^2) + η * (P.T - j.1.1)) := by
    unfold sep
    fun_prop
  have hi : ContinuousOn (fun j => η / j.1.1) S :=
    continuousOn_const.div continuous_fst.fst.continuousOn hn
  exact (h₁.sub h₂).sub (h.continuousOn.add hi)

omit [Nonempty U] [CompactSpace U] in
private theorem maximum_exists (hu : ContinuousOn u P.strip) (hq : ContinuousOn q P.strip)
    (hb : ∀ z ∈ P.strip, ∀ w ∈ P.strip, u z - q w ≤ B)
    (hη : 0 < η) (hr : 0 < r) (hA : 0 < A) (hd : 0 < d)
    {o : ℝ × E} (ho : o.1 ∈ Icc d P.T) (hpos : 0 < score P.T η r A u q o o) :
    ∃ z w : ℝ × E, z.1 ∈ Icc d P.T ∧ w ∈ P.strip ∧ Maximizes P.T η r A d u q z w := by
  let _ := FiniteDimensional.proper ℝ E
  let K := closedBall (0 : E) ((B+1)/r)
  let S := (Icc d P.T ×ˢ K) ×ˢ (Icc 0 P.T ×ˢ K)
  let J := fun j : (ℝ × E) × (ℝ × E) => score P.T η r A u q j.1 j.2
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hmem {z w : ℝ × E} (hz : z.1 ∈ Icc d P.T) (hw : w ∈ P.strip)
      (hp : 0 < score P.T η r A u q z w) : (z,w) ∈ S := by
    have ht := hd.trans_le hz.1
    obtain ⟨hx,hy,_⟩ := level_bounds hη hA ⟨ht,hz.2⟩ (hb z ⟨ht.le,hz.2⟩ w hw) hp
    have hm (y : E) (h : r * ‖y‖ ≤ B+1) : y ∈ K := by
      unfold K
      rw [mem_closedBall, dist_zero_right]
      exact (le_div_iff₀ hr).mpr (by rwa [mul_comm])
    exact ⟨⟨hz,hm _ hx⟩,⟨hw,hm _ hy⟩⟩
  have h0 := hmem ho (show o ∈ P.strip from ⟨hd.le.trans ho.1,ho.2⟩) hpos
  have hc : ContinuousOn J S :=
    score_continuous hu hq (fun _ h => ⟨hd.le.trans h.1.1.1, h.1.1.2⟩) (fun _ h => h.2.1)
      (fun _ h => (hd.trans_le h.1.1.1).ne')
  obtain ⟨⟨z,w⟩, hm, hmax⟩ := hS.exists_isMaxOn ⟨_,h0⟩ hc
  refine ⟨z,w,hm.1.1,hm.2.1,fun z' w' hz hw => ?_⟩
  by_cases hp : 0 < score P.T η r A u q z' w'
  · have hj : (z',w') ∈ S := hmem (z := z') (w := w') hz hw hp
    change J (z',w') ≤ J (z,w)
    exact hmax hj
  · have h0' : J (o,o) ≤ J (z,w) := hmax h0
    exact (le_of_not_gt hp).trans (hpos.le.trans h0')

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem distance_small {δ : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hbig : B < A * δ^2) (hsmall : A * sep z w' ≤ B) : dist z w' < δ := by
  have h := (mul_lt_mul_iff_right₀ hA).mp (hsmall.trans_lt hbig)
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  unfold sep at h
  apply max_lt
  · nlinarith only [h, sq_nonneg ‖z.2-w'.2‖, sq_abs (z.1-w'.1), hδ]
  · nlinarith only [h, sq_nonneg (z.1-w'.1), hδ]

omit [Nonempty U] [CompactSpace U] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem oscillation (hu : UniformContinuousOn u P.strip) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < δ → u z - u w < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,fun z hz w hw hd => ?_⟩
  have ht := h z hz w hw hd
  rw [Real.dist_eq] at ht
  exact (le_abs_self _).trans_lt ht

-- Project both points onto the diagonal at the spatial coordinate of smaller norm.
-- The confinement term can only decrease under this projection.
omit [Nonempty U] [CompactSpace U] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem diagonal_bound {δ : ℝ}
    (hu : ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < δ → u z - u w < ε)
    (hq : ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < δ → q z - q w < ε)
    (hd : 0 < d) (hz : z.1 ∈ Icc d P.T) (hw : w' ∈ P.strip)
    (hmax : Maximizes P.T η r A d u q z w') (hc : dist z w' < δ) :
    A * sep z w' ≤ 2*ε := by
  have hz' : z ∈ P.strip := ⟨hd.le.trans hz.1,hz.2⟩
  have hr : ∃ y : E, ‖y‖^2 + ‖y‖^2 ≤ ‖z.2‖^2 + ‖w'.2‖^2 ∧
      dist z (z.1,y) < δ ∧ dist (z.1,y) w' < δ := by
    have hc' := hc
    rw [Prod.dist_eq] at hc'
    have hp := (dist_nonneg.trans_lt hc)
    rcases le_total (‖z.2‖^2) (‖w'.2‖^2) with h | h
    · exact ⟨z.2, add_le_add le_rfl h, by simpa using hp, hc⟩
    · refine ⟨w'.2, add_le_add h le_rfl, ?_, ?_⟩
      · simpa [Prod.dist_eq, max_lt_iff, hp] using (max_lt_iff.mp hc').2
      · simpa [Prod.dist_eq, max_lt_iff, hp] using (max_lt_iff.mp hc').1
  obtain ⟨y,hy,hy₁,hy₂⟩ := hr
  have hy' : (z.1,y) ∈ P.strip := hz'
  have h₁ := hu z hz' _ hy' hy₁
  have h₂ := hq _ hy' w' hw hy₂
  have hem := hmax (z.1,y) (z.1,y) hz hy'
  have h0 : sep (z.1,y) (z.1,y) = 0 := by simp [sep]
  simp only [score, penalty, h0, mul_zero] at hem
  linarith only [hem,h₁,h₂,mul_le_mul_of_nonneg_left hy (sq_nonneg r)]

omit [Nonempty U] [CompactSpace U] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem interior_times {δ : ℝ}
    (hu : ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < δ → u z - u w < ε)
    (hq : ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < δ → q z - q w < ε)
    (hT : ∀ x, u (P.T,x) ≤ q (P.T,x)) (hd : 0 < d) (hB : B*d < η)
    (hz : z.1 ∈ Icc d P.T) (hw : w' ∈ P.strip) (hη : η / z.1 ≤ B)
    (hc : dist z w' < δ) (hcd : dist z w' < d) (hgap : ε < u z - q w') :
    z.1 ∈ Ioo d P.T ∧ w'.1 ∈ Ioo 0 P.T := by
  have hz' : z ∈ P.strip := ⟨hd.le.trans hz.1,hz.2⟩
  have ht : d < z.1 := by
    rcases hz.1.eq_or_lt with he | h
    · have hle := (div_le_iff₀ (hd.trans_le hz.1)).mp hη
      rw [he] at hB
      exact False.elim (not_lt.mpr hle hB)
    · exact h
  have hs : 0 < w'.1 := by
    rw [Prod.dist_eq, Real.dist_eq] at hcd
    linarith only [ht, (abs_lt.mp (max_lt_iff.mp hcd).1).2]
  refine ⟨⟨ht,lt_of_le_of_ne hz.2 ?_⟩, ⟨hs,lt_of_le_of_ne hw.2 ?_⟩⟩
  · intro he
    have ht' : u z ≤ q z := by simpa only [← he, Prod.mk.eta] using hT z.2
    linarith only [ht', hgap, hq z hz' w' hw hc]
  · intro he
    have ht' : u w' ≤ q w' := by simpa only [← he, Prod.mk.eta] using hT w'.2
    linarith only [ht', hgap, hu z hz' w' hw hc]

omit [Nonempty U] [CompactSpace U] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem choose_penalties {o : ℝ × E} (hgap : q o < u o)
    (hB : 0 < B) (ho : o.1 ∈ Ioc 0 P.T) :
    ∃ η r d ε : ℝ, 0 < η ∧ 0 < r ∧ 0 < d ∧ 0 < ε ∧ d ≤ o.1 ∧ B*d < η ∧
      5*P.K*ε + 4*(B+1)*P.M*r < η ∧ ∀ A, ε < score P.T η r A u q o o := by
  obtain ⟨η,hη,hη'⟩ := exists_pos_mul_lt (sub_pos.mpr hgap) (P.T - o.1 + 1 / o.1 + 2)
  obtain ⟨ε,hε,hε'⟩ := exists_pos_mul_lt hη (10 * (P.K : ℝ) + 1)
  obtain ⟨s,hs,hs'⟩ := exists_pos_mul_lt hη (8 * (B+1) * P.M + 2 * ‖o.2‖^2)
  obtain ⟨c,hc,hc'⟩ := exists_pos_mul_lt hη B
  let r := min s 1
  have hr : 0 < r := lt_min hs zero_lt_one
  have hr' : (8 * (B+1) * P.M + 2 * ‖o.2‖^2) * r < η :=
    (mul_le_mul_of_nonneg_left (min_le_left s 1) (by positivity)).trans_lt hs'
  have hr₂ : 2*‖o.2‖^2*r^2 < η := by
    have hsq : r^2 ≤ r := by
      rw [sq]
      exact mul_le_of_le_one_right hr.le (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖o.2‖), hr',
      show 0 ≤ (B+1) * P.M * r by positivity]
  refine ⟨η,r,min c o.1,ε,hη,hr,lt_min hc ho.1,hε,min_le_right _ _,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le).trans_lt hc', ?_, ?_⟩
  · linarith only [hε', hr', hε, mul_nonneg (sq_nonneg ‖o.2‖) hr.le]
  · intro A
    have he : ε < η := by linarith only [hε', mul_nonneg P.K.coe_nonneg hε.le]
    have h0 : sep o o = 0 := by simp [sep]
    rw [score, penalty, h0, mul_zero]
    simp only [div_eq_mul_inv] at hη' ⊢
    linarith only [hη',hr₂,he]

private theorem comparison_positive (bu : P.BUC u) (bq : P.BUC q)
    (hu : P.Subsolution u) (hq : P.Supersolution q)
    (hT : ∀ x, u (P.T,x) ≤ q (P.T,x)) {o : ℝ × E} (ho : o.1 ∈ Ioc 0 P.T) :
    u o ≤ q o := by
  by_contra! hgap
  obtain ⟨b₁,h₁⟩ := bu.1
  obtain ⟨b₂,h₂⟩ := bq.1
  let B := |b₁| + |b₂| + 1
  have hB : 0 < B := by unfold B; positivity
  have hb : ∀ z ∈ P.strip, ∀ w ∈ P.strip, u z - q w ≤ B := by
    intro z hz w hw
    unfold B
    linarith only [(abs_le.mp (h₁ z hz)).2, (abs_le.mp (h₂ w hw)).1,
      le_abs_self b₁, le_abs_self b₂]
  obtain ⟨η,r,d,ε,hη,hr,hd,hε,hdo,hBd,hstrict,htest⟩ :=
    choose_penalties (P := P) hgap hB ho
  obtain ⟨δ₁,hδ₁,huc⟩ := oscillation bu.2 hε
  obtain ⟨δ₂,hδ₂,hqc⟩ := oscillation bq.2 hε
  let δ := min (min δ₁ δ₂) (min d ε)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hd hε)
  obtain ⟨A,hA'⟩ := exists_gt (B / δ^2)
  have hA : 0 < A := (div_pos hB (by positivity : 0 < δ^2)).trans hA'
  have hlarge := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hA'
  have ho' : o.1 ∈ Icc d P.T := ⟨hdo,ho.2⟩
  obtain ⟨z,w,hz,hw,hmax⟩ := maximum_exists bu.2.continuousOn bq.2.continuousOn hb
    hη hr hA hd ho' (hε.trans (htest A))
  have hpos := (htest A).trans_le (hmax o o ho' ⟨ho.1.le,ho.2⟩)
  have ht := hd.trans_le hz.1
  obtain ⟨hx,hy,hsep,hbar,hscore⟩ :=
    level_bounds hη hA ⟨ht,hz.2⟩ (hb z ⟨ht.le,hz.2⟩ w hw) (hε.trans hpos)
  have hc := distance_small hδ hA hlarge hsep
  have hm : dist z w < min δ₁ δ₂ := hc.trans_le (min_le_left _ _)
  have hc' : dist z w < min d ε := hc.trans_le (min_le_right _ _)
  have hu' : ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < min δ₁ δ₂ → u z - u w < ε :=
    fun z hz w hw h => huc z hz w hw (h.trans_le (min_le_left _ _))
  have hq' : ∀ z ∈ P.strip, ∀ w ∈ P.strip, dist z w < min δ₁ δ₂ → q z - q w < ε :=
    fun z hz w hw h => hqc z hz w hw (h.trans_le (min_le_right _ _))
  obtain ⟨ht',hs'⟩ := interior_times hu' hq' hT hd hBd hz hw hbar hm
    (hc'.trans_le (min_le_left _ _)) (hpos.trans_le hscore)
  have hxy : ‖z.2 - w.2‖ < ε := by
    rw [← dist_eq_norm]
    rw [Prod.dist_eq] at hc'
    exact (max_lt_iff.mp hc').2.trans_le (min_le_right _ _)
  exact (not_le.mpr hstrict) (contact_bound hu hq hd ht' hs' hmax hη hr hA hx hy hxy
    (diagonal_bound hu' hq' hd hz hw hmax hm))

/-- First-order Crandall–Ishii–Lions comparison for bounded uniformly continuous
sub- and supersolutions. Neither function is assumed to be a value function. -/
theorem comparison (bu : P.BUC u) (bq : P.BUC q)
    (hu : P.Subsolution u) (hq : P.Supersolution q)
    (hT : ∀ x, u (P.T,x) ≤ q (P.T,x)) : ∀ z ∈ P.strip, u z ≤ q z := by
  rintro ⟨t,x⟩ ht
  change t ∈ Icc 0 P.T at ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rcases P.horizon.eq_or_lt with he | he
    · simpa only [← he] using hT x
    have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 P.T := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)]
        with t h0 hT'
      exact ⟨h0,le_of_lt hT'⟩
    have h0 : (0,x) ∈ P.strip := ⟨le_rfl,P.horizon⟩
    have hc : Tendsto (fun s => (s,x)) (𝓝[>] 0) (𝓝[P.strip] (0,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
        hi.mono fun _ h => ⟨h.1.le,h.2⟩⟩
    exact le_of_tendsto_of_tendsto ((bu.2.continuousOn _ h0).tendsto.comp hc)
      ((bq.2.continuousOn _ h0).tendsto.comp hc)
      (hi.mono fun t h => comparison_positive bu bq hu hq hT (o := (t,x)) h)
  · exact comparison_positive bu bq hu hq hT ⟨h,ht.2⟩

/-- Uniqueness on the strip; values of extensions outside it are immaterial. -/
theorem unique (bu : P.BUC u) (bq : P.BUC q) (hu : P.Solution u) (hq : P.Solution q) :
    EqOn u q P.strip := by
  intro z hz
  exact le_antisymm
    (comparison bu bq hu.2.1 hq.2.2.1 (fun x => by rw [hu.2.2.2, hq.2.2.2]) z hz)
    (comparison bq bu hq.2.1 hu.2.2.1 (fun x => by rw [hu.2.2.2, hq.2.2.2]) z hz)

theorem value_unique (bu : P.BUC u) (hu : P.Solution u) : EqOn u P.value P.strip :=
  unique bu P.value_buc hu P.value_solution

end Comparison

end Problem
end ControlPaperLib.OptimalControl.HJB
