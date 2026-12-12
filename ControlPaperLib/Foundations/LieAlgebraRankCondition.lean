import Mathlib
import ControlPaperLib.Foundations.MinimalRealization

/-! # Accessibility by positive-time flows

Hermann and Krener, *Nonlinear controllability and observability*, IEEE TAC 22 (1977),
728–740. We use a local chart of maximal reachable dimension. Time reversal in
the driftless case gives the Chow–Rashevskii conclusion.
-/

set_option autoImplicit false

noncomputable section

namespace ControlPaperLib.Foundations.LieRank

open Set Filter Metric Function VectorField
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Smooth dependence via the integral equation on the unit interval -/

private abbrev I := Icc (0 : ℝ) 1

section Paths

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def pointwise : C(I, E →L[ℝ] F) →L[ℝ] C(I, E) →L[ℝ] C(I, F) := by
  let L : C(I, E →L[ℝ] F) →ₗ[ℝ] C(I, E) →ₗ[ℝ] C(I, F) :=
    LinearMap.mk₂ ℝ (fun A u => ⟨fun s => A s (u s), by fun_prop⟩)
      (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp) (by intros; ext; simp)
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (E := C(I, E →L[ℝ] F))
    (F := C(I, E)) (G := C(I, F)) L 1 ?_
  intro A u
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
  exact ((A s).le_opNorm (u s)).trans (mul_le_mul (A.norm_coe_le_norm s)
    (u.norm_coe_le_norm s) (norm_nonneg (u s)) (norm_nonneg A))

variable [FiniteDimensional ℝ E]

private theorem superposition_deriv (f : C(E, F)) (hf : ContDiff ℝ 1 f) (u : C(I, E)) :
    HasFDerivAt f.comp
      (pointwise ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ :
        C(E, E →L[ℝ] F)).comp u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let K := closedBall (0 : E) (‖u‖ + 1)
  have hc := (isCompact_closedBall (0 : E) (‖u‖ + 1)).uniformContinuousOn_of_continuous
    (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp hc ε hε
  filter_upwards [closedBall_mem_nhds u (lt_min hδ one_pos)] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro s
  have hv' : v s ∈ closedBall (u s) (min δ 1) := by
    rw [mem_closedBall, dist_eq_norm]
    exact ((v - u).norm_coe_le_norm s).trans (by simpa [mem_closedBall, dist_eq_norm] using hv)
  have hu : u s ∈ K := by
    simpa [K] using (u.norm_coe_le_norm s).trans (le_add_of_nonneg_right zero_le_one)
  have hb (z : E) (hz : z ∈ closedBall (u s) (min δ 1)) :
      ‖fderiv ℝ f z - fderiv ℝ f (u s)‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply h z _ (u s) hu ((mem_closedBall.mp hz).trans (min_le_left _ _))
    rw [mem_closedBall, dist_zero_right]
    have hz' := (mem_closedBall.mp hz).trans (min_le_right _ _)
    rw [dist_eq_norm] at hz'
    linarith only [norm_sub_norm_le z (u s), u.norm_coe_le_norm s, hz']
  exact ((convex_closedBall (u s) (min δ 1)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable one_ne_zero z) hb (mem_closedBall_self (by positivity)) hv').trans
    (mul_le_mul_of_nonneg_left ((v - u).norm_coe_le_norm s) hε.le)

private theorem superposition_smooth (n : ℕ) (f : C(E, F)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u : C(I, E) => f.comp u) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr f.continuous_postcomp
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    have h1 : ContDiff ℝ 1 f := hf.of_le (le_add_self)
    rw [contDiff_succ_iff_hasFDerivAt]
    let d : C(E, E →L[ℝ] F) := ⟨fderiv ℝ f, h1.continuous_fderiv one_ne_zero⟩
    have hp : ContDiff ℝ n (pointwise (E := E) (F := F)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(I, E →L[ℝ] F))
        (F := C(I, E) →L[ℝ] C(I, F)) pointwise
    exact ⟨fun u => pointwise (d.comp u), hp.comp (ih d (hf.fderiv_right le_rfl)),
      superposition_deriv f h1⟩

end Paths

private def clamp : ℝ → I := projIcc 0 1 zero_le_one

private theorem clamp_continuous : Continuous clamp := continuous_projIcc

private def primitive : C(I, E) →L[ℝ] C(I, E) := by
  let L : C(I, E) →ₗ[ℝ] C(I, E) :=
    { toFun := fun u => ⟨fun s => ∫ r in (0 : ℝ)..s.val, u (clamp r),
        (intervalIntegral.continuous_primitive
          ((u.continuous.comp clamp_continuous).intervalIntegrable) 0).comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext s
        exact intervalIntegral.integral_add
          ((u.continuous.comp clamp_continuous).intervalIntegrable _ _)
          ((v.continuous.comp clamp_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext s
        exact intervalIntegral.integral_smul c (fun r => u (clamp r)) }
  refine L.mkContinuous 1 ?_
  intro u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro s
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := s.val) (f := fun r => u (clamp r)) (fun r _ => u.norm_coe_le_norm _)).trans ?_
  rw [sub_zero, abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) s.property.2


section LocalFlow

variable [FiniteDimensional ℝ E]

-- A cut-off allows the integral operator to act on the entire Banach space of paths.
private theorem local_extension {X : E → E} {x : E} (h : ContDiffAt ℝ 2 X x) :
    ∃ f : C(E, E), ContDiff ℝ 2 f ∧ (f : E → E) =ᶠ[𝓝 x] X := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (h.eventually (by simp))
  obtain ⟨b, hb, _, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (isOpen_ball (x := x) (ε := r / 2)) isClosed_closedBall
    (closedBall_subset_ball (show r / 4 < r / 2 by linarith))
  have hd : ContDiff ℝ 2 (fun y => b y • X y) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ ball x r
    · exact (hb.contDiffAt.smul (hr' hy))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      have hc : y ∈ (closedBall x (r / 2))ᶜ :=
        fun h' => hy (closedBall_subset_ball (half_lt_self hr) h')
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hc] with z hz
      have hz' : z ∉ support b := by rw [hs]; exact fun hz' => hz (ball_subset_closedBall hz')
      simp [notMem_support.mp hz']
  refine ⟨⟨_, hd.continuous⟩, hd, ?_⟩
  filter_upwards [closedBall_mem_nhds x (show 0 < r / 4 by positivity)] with z hz
  exact (congrArg (· • X z) ((he z).mp hz)).trans (one_smul _ _)

private theorem solve_paths (f : C(E, E)) (hf : ContDiff ℝ 2 f) (x : E) :
    ∃ u : E × ℝ → C(I, E), ContDiffAt ℝ 2 u (x, 0) ∧ u (x, 0) = ContinuousMap.const I x ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℝ)),
        u p = ContinuousMap.const I p.1 + p.2 • primitive (f.comp (u p)) := by
  let c : E →L[ℝ] C(I, E) := ContinuousLinearMap.const ℝ I
  let G : C(I, E) → C(I, E) := fun u => primitive (f.comp u)
  have hg : ContDiff ℝ 2 G :=
    (primitive (E := E)).contDiff.comp (superposition_smooth 2 f hf)
  let R : (E × ℝ) × C(I, E) → C(I, E) :=
    fun q => q.2 - (c q.1.1 + q.1.2 • G q.2)
  let a := ((x, (0 : ℝ)), c x)
  have hd : ContDiffAt ℝ 2 R a := by
    exact contDiffAt_snd.sub ((c.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_fst)).add
      ((contDiffAt_snd.comp _ contDiffAt_fst).smul (hg.contDiffAt.comp _ contDiffAt_snd)))
  have hi : (fderiv ℝ R a ∘L ContinuousLinearMap.inr ℝ (E × ℝ) C(I, E)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ _, ?_⟩
    have hh := (hd.differentiableAt (by simp)).hasFDerivAt.comp (c x)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (x, (0 : ℝ)) (c x))
    have he : R ∘ (fun z => ((x, (0 : ℝ)), z)) = fun z => z - c x := by
      ext z; simp [R]
    rw [he] at hh
    exact ((hasFDerivAt_id (𝕜 := ℝ) (c x)).sub_const (c x)).unique hh
  have hn : (2 : ℕ∞ω) ≠ 0 := by simp
  refine ⟨_, hd.contDiffAt_implicitFunction hn hi, hd.implicitFunction_apply_self hn hi, ?_⟩
  filter_upwards [hd.eventually_apply_implicitFunction hn hi] with p hp
  have hz : R a = 0 := by simp [R, a]
  exact sub_eq_zero.mp (hp.trans hz)


/-- One positive-duration autonomous arc, including both endpoints in the domain. -/
def Segment (U : Set E) (X : E → E) (x y : E) (t : ℝ) : Prop :=
  0 < t ∧ ∃ γ : ℝ → E, IsForwardSolutionOn X x (Icc 0 t) γ ∧
    MapsTo γ (Icc 0 t) U ∧ γ t = y

private theorem segment_of_integral {X : E → E} {U : Set E} {x : E} {t : ℝ}
    (f : C(E, E)) (u : C(I, E)) (ht : 0 < t)
    (hu : u = ContinuousMap.const I x + t • primitive (f.comp u))
    (hU : ∀ s, u s ∈ U ∧ f (u s) = X (u s)) :
    Segment U X x (x + t • primitive (f.comp u) ⟨1, zero_le_one, le_rfl⟩) t := by
  let v : ℝ → E := fun s => f (u (clamp s))
  have hv : Continuous v := f.continuous.comp (u.continuous.comp clamp_continuous)
  let γ : ℝ → E := fun r => x + t • ∫ s in (0 : ℝ)..r / t, v s
  have he (r : ℝ) (hr : r ∈ Icc 0 t) : γ r = u (clamp (r / t)) := by
    have h : r / t ∈ I := ⟨div_nonneg hr.1 ht.le, (div_le_one ht).mpr hr.2⟩
    rw [show clamp (r / t) = ⟨r / t, h⟩ from projIcc_of_mem _ h]
    exact (congrArg (fun w : C(I, E) => w ⟨r / t, h⟩) hu).symm
  refine ⟨ht, γ, ⟨by simp [γ], fun r hr => ?_⟩, fun r hr => ?_, ?_⟩
  · have hi := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 (r / t))
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
    have hd := ((hi.scomp r ((hasDerivAt_id' r).div_const t)).const_smul t).const_add x
    have he' : v (r / t) = X (γ r) := by rw [he r hr]; exact (hU _).2
    rw [smul_smul, mul_one_div_cancel ht.ne', one_smul, he'] at hd
    exact hd.hasDerivWithinAt
  · rw [he r hr]
    exact (hU _).1
  · dsimp [γ]
    rw [div_self ht.ne']
    rfl

-- The endpoint has the form y + t • D(y,t), with D(x,0) = X(x).
private theorem local_flow {X : E → E} {U : Set E} {x : E}
    (hx : U ∈ 𝓝 x) (hX : ContDiffAt ℝ 2 X x) :
    ∃ D : E × ℝ → E, ContDiffAt ℝ 2 D (x, 0) ∧ D (x, 0) = X x ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℝ)), 0 < p.2 → Segment U X p.1 (p.1 + p.2 • D p) p.2 := by
  obtain ⟨f, hf, he⟩ := local_extension hX
  obtain ⟨u, hu, h0, hs⟩ := solve_paths f hf x
  let e : I := ⟨1, zero_le_one, le_rfl⟩
  let D : E × ℝ → E := fun p => primitive (f.comp (u p)) e
  have hd : ContDiffAt ℝ 2 D (x, 0) :=
    (ContinuousMap.evalCLM ℝ (M := E) e).contDiff.contDiffAt.comp _
      ((primitive (E := E)).contDiff.contDiffAt.comp _
        ((superposition_smooth 2 f hf).contDiffAt.comp _ hu))
  refine ⟨D, hd, ?_, ?_⟩
  · dsimp [D]
    rw [h0]
    change (∫ _s in (0 : ℝ)..1, f x) = _
    simpa using he.eq_of_nhds
  · obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hx he)
    filter_upwards [hs, hu.continuousAt.eventually (ball_mem_nhds (u (x, 0)) hr)]
      with p hp hpr
    intro ht
    refine segment_of_integral f (u p) ht hp fun s => hr' ?_
    rw [h0, dist_eq_norm] at hpr
    rw [mem_ball, dist_eq_norm]
    exact ((u p - ContinuousMap.const I x).norm_coe_le_norm s).trans_lt hpr


end LocalFlow

/-! ### Control fields, Lie generation and piecewise-constant controls -/

variable {m : ℕ} {f : E → E} {g : Fin m → E → E} {U : Set E} {x y z : E} {t T : ℝ}

/-- The vector field resulting from holding the input at `u`. -/
def field (f : E → E) (g : Fin m → E → E) (u : Fin m → ℝ) (x : E) : E :=
  f x + ∑ j, u j • g j x

/-- The real Lie algebra generated by the drift and the input fields, expressed
by finite derivations. On an open domain all operations depend only on the germs. -/
inductive Generated (f : E → E) (g : Fin m → E → E) : (E → E) → Prop
  | drift : Generated f g f
  | input (j : Fin m) : Generated f g (g j)
  | add {X Y} : Generated f g X → Generated f g Y → Generated f g (X + Y)
  | smul (c : ℝ) {X} : Generated f g X → Generated f g (c • X)
  | bracket {X Y} : Generated f g X → Generated f g Y → Generated f g (lieBracket ℝ X Y)

/-- Evaluation of the accessibility Lie algebra at a point. -/
def lieValues (f : E → E) (g : Fin m → E → E) (x : E) : Submodule ℝ E where
  carrier := {v | ∃ X, Generated f g X ∧ X x = v}
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨_, .add hX hY, rfl⟩
  zero_mem' := ⟨_, .smul 0 .drift, by simp⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, rfl⟩
    exact ⟨_, .smul c hX, rfl⟩

/-- Full rank of the evaluated Lie algebra. -/
def LARC (f : E → E) (g : Fin m → E → E) (x : E) : Prop := lieValues f g x = ⊤

/-- An exact-time path is a finite concatenation of forward ODE solutions with
constant controls. The empty concatenation has duration zero. -/
inductive Travels (U : Set E) (f : E → E) (g : Fin m → E → E) : E → E → ℝ → Prop
  | refl {x : E} : x ∈ U → Travels U f g x x 0
  | step {x y z : E} {s t : ℝ} (u : Fin m → ℝ) : Travels U f g x y s →
      Segment U (field f g u) y z t → Travels U f g x z (s + t)

/-- Endpoints reachable in at most time `T`. -/
def ReachableSetInTime (U : Set E) (f : E → E) (g : Fin m → E → E) (T : ℝ) (x : E) :
    Set E := {y | ∃ t ≤ T, Travels U f g x y t}

/-- Endpoints reachable with no prescribed time bound. -/
def ReachableSet (U : Set E) (f : E → E) (g : Fin m → E → E) (x : E) : Set E :=
  {y | ∃ t, Travels U f g x y t}

theorem Travels.trans {s : ℝ} (h : Travels U f g x y s) (k : Travels U f g y z t) :
    Travels U f g x z (s + t) := by
  induction k with
  | refl => simpa using h
  | step u _ ha ih => rw [← add_assoc]; exact .step u ih ha

private theorem reverse_segment {u : Fin m → ℝ} (h : Segment U (field 0 g u) x y t) :
    Segment U (field 0 g (-u)) y x t := by
  obtain ⟨ht, γ, ⟨h0, hd⟩, hm, he⟩ := h
  have hr : MapsTo (fun r => t - r) (Icc 0 t) (Icc 0 t) :=
    fun r h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  refine ⟨ht, γ ∘ (fun r => t - r), ⟨by simpa, fun r h => ?_⟩, hm.comp hr, by simpa⟩
  have hdr := (hd _ (hr h)).scomp r ((hasDerivAt_id' r).const_sub t).hasDerivWithinAt hr
  simpa [field, Function.comp_def, Finset.sum_neg_distrib] using hdr

theorem Travels.reverse (h : Travels U 0 g x y t) : Travels U 0 g y x t := by
  induction h with
  | refl hx => exact .refl hx
  | @step y z s t u _ ha ih =>
    have hz : z ∈ U := by
      obtain ⟨ht, γ, _, hm, rfl⟩ := ha
      exact hm ⟨ht.le, le_rfl⟩
    have hr := (Travels.step (-u) (.refl hz) (reverse_segment ha)).trans ih
    rwa [zero_add, add_comm] at hr

private theorem generated_smooth {X : E → E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ∀ i, ContDiffAt ℝ ∞ (g i) x)
    (h : Generated f g X) : ContDiffAt ℝ ∞ X x := by
  induction h with
  | drift => exact hf
  | input i => exact hg i
  | add _ _ hx hy => exact hx.add hy
  | smul c _ hx => exact contDiffAt_const.smul hx
  | bracket _ _ hx hy => exact hx.lieBracket_vectorField hy (by simp)

variable [FiniteDimensional ℝ E]

theorem LARC.eventually (h : LARC f g x)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ∀ i, ContDiffAt ℝ ∞ (g i) x) :
    ∀ᶠ y in 𝓝 x, LARC f g y := by
  let b := Module.finBasis ℝ E
  have hv (i) : ∃ X, Generated f g X ∧ X x = b i :=
    show b i ∈ lieValues f g x from h.symm ▸ Submodule.mem_top
  choose X hX he using hv
  have hc : Tendsto (fun y i => X i y) (𝓝 x) (𝓝 ⇑b) :=
    tendsto_pi_nhds.mpr fun i => he i ▸ (generated_smooth hf hg (hX i)).continuousAt
  filter_upwards [hc.eventually b.linearIndependent.eventually] with y hy
  change LinearIndependent ℝ (fun i => X i y) at hy
  have hs : Submodule.span ℝ (range (fun i => X i y)) ≤ lieValues f g y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hX i, rfl⟩
  apply top_unique
  have heq : Submodule.span ℝ (range (fun i => X i y)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hy, Fintype.card_fin])
  rwa [heq] at hs


/-! ### Tangency in coordinates -/

private theorem tangent_deriv (S : Submodule ℝ E) {Y : E → E} {v a : E}
    (ha : a ∈ S) (hv : v ∈ S) (h : ∀ᶠ z in 𝓝 a, z ∈ S → Y z ∈ S) :
    fderiv ℝ Y a v ∈ S := by
  by_cases hd : DifferentiableAt ℝ Y a
  · let l : ℝ → E := fun t => a + t • v
    have hl : HasDerivAt l v 0 := by
      simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a)
    have h0 : l 0 = a := by simp [l]
    have hd' : HasFDerivAt Y (fderiv ℝ Y a) (l 0) := h0.symm ▸ hd.hasFDerivAt
    apply S.isClosed_of_finiteDimensional.mem_of_tendsto
      (hd'.comp_hasDerivAt _ hl).tendsto_slope_zero
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), Y (l t) ∈ S := by
      have ht : Tendsto l (𝓝 0) (𝓝 a) := h0 ▸ hl.continuousAt
      filter_upwards [ht.eventually h] with t ht'
      exact ht' (S.add_mem ha (S.smul_mem t hv))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hh] with t ht
    simp only [comp_apply, zero_add]
    exact S.smul_mem _ (S.sub_mem ht hh.self_of_nhds)
  · simp [fderiv_zero_of_not_differentiableAt hd]

private theorem tangent_generated {S : Submodule ℝ E} {φ : E → E} {a : E}
    (hφ : ContDiffAt ℝ 2 φ a)
    (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f (φ z) ∧ ∀ i, ContDiffAt ℝ ∞ (g i) (φ z))
    (ht : ∀ᶠ z in 𝓝 a, z ∈ S → ∀ u, pullback ℝ φ (field f g u) z ∈ S)
    {X : E → E} (hX : Generated f g X) :
    ∀ᶠ z in 𝓝 a, z ∈ S → pullback ℝ φ X z ∈ S := by
  have h0 : ∀ᶠ z in 𝓝 a, z ∈ S → pullback ℝ φ f z ∈ S := by
    filter_upwards [ht] with z hz hs
    simpa [pullback, field] using hz hs 0
  induction hX with
  | drift => exact h0
  | input i =>
    filter_upwards [ht, h0] with z hz hh hs
    have h := S.sub_mem (hz hs (Pi.single i 1)) (hh hs)
    simpa [pullback, field, Pi.single_apply, ite_smul] using h
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with z h₁ h₂ hs
    simpa only [pullback, Pi.add_apply, map_add] using S.add_mem (h₁ hs) (h₂ hs)
  | smul c _ hx =>
    filter_upwards [hx] with z hz hs
    simpa only [pullback, Pi.smul_apply, map_smul] using S.smul_mem c (hz hs)
  | bracket hX hY hx hy =>
    filter_upwards [hφ.eventually (by simp), hf, hx.eventually_nhds, hy.eventually_nhds]
      with z hd hz h₁ h₂ hs
    rw [pullback_lieBracket (by rw [minSmoothness_of_isRCLikeNormedField]) hd
      ((generated_smooth hz.1 hz.2 hX).differentiableAt (by simp))
      ((generated_smooth hz.1 hz.2 hY).differentiableAt (by simp)), lieBracket]
    exact S.sub_mem (tangent_deriv S hs (h₁.self_of_nhds hs) h₂)
      (tangent_deriv S hs (h₂.self_of_nhds hs) h₁)

private theorem exists_transverse {S : Submodule ℝ E} {φ : E → E} {a : E}
    (hne : S ≠ ⊤) (ha : a ∈ S) (hφ : ContDiffAt ℝ 2 φ a)
    (hi : (fderiv ℝ φ a).IsInvertible) (hr : LARC f g (φ a))
    (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f (φ z) ∧ ∀ i, ContDiffAt ℝ ∞ (g i) (φ z))
    {P : E → Prop} (hp : ∀ᶠ z in 𝓝 a, P z) :
    ∃ b ∈ S, P b ∧ ∃ u, pullback ℝ φ (field f g u) b ∉ S := by
  by_contra h
  push Not at h
  have ht : ∀ᶠ z in 𝓝 a, z ∈ S → ∀ u, pullback ℝ φ (field f g u) z ∈ S :=
    hp.mono fun z hz hs => h z hs hz
  apply hne
  apply top_unique
  intro v _
  obtain ⟨X, hX, he⟩ : fderiv ℝ φ a v ∈ lieValues f g (φ a) := by rw [hr]; trivial
  have hv := (tangent_generated hφ hf ht hX).self_of_nhds ha
  rwa [hi.injective ((fderiv_pullback φ X a hi).trans he)] at hv


/-! ### Positive-time extension of a reachable patch -/

-- Keep the endpoint map for nearby initial states. This extra information will
-- let us reverse paths starting at nearby points in the driftless case.
private def stable (U : Set E) (f : E → E) (g : Fin m → E → E) (x : E) (t : ℝ) (y : E) : Prop :=
  ∃ H : E → E, ContinuousAt H x ∧ H x = y ∧
    ∀ᶠ q in 𝓝 x, H q ∈ ReachableSetInTime U f g t q

omit [FiniteDimensional ℝ E] in
private theorem stable_step {s b : ℝ} {u : Fin m → ℝ} {F : E → E}
    (hy : stable U f g x s y) (hb : s + t ≤ b) (hc : ContinuousAt F y)
    (hs : ∀ᶠ q in 𝓝 y, Segment U (field f g u) q (F q) t) :
    stable U f g x b (F y) := by
  obtain ⟨H, hH, rfl, hr⟩ := hy
  refine ⟨F ∘ H, hc.comp hH, rfl, ?_⟩
  filter_upwards [hr, hH.eventually hs] with q hq h
  obtain ⟨r, hle, hh⟩ := hq
  exact ⟨_, (add_le_add_left hle t).trans hb, .step u hh h⟩

private theorem flow_step {u : Fin m → ℝ} {s b : ℝ} (hs : s < b) (hy : U ∈ 𝓝 y)
    (hX : ContDiffAt ℝ 2 (field f g u) y) (x : E) :
    ∃ D : E × ℝ → E, ContDiffAt ℝ 2 D (y, 0) ∧ D (y, 0) = field f g u y ∧
      ∀ᶠ p in 𝓝 (y, (0 : ℝ)), 0 < p.2 → stable U f g x s p.1 →
        stable U f g x b (p.1 + p.2 • D p) := by
  obtain ⟨D, hd, he, ha⟩ := local_flow hy hX
  refine ⟨D, hd, he, ?_⟩
  have hlt : ∀ᶠ p in 𝓝 (y, (0 : ℝ)), s + p.2 < b :=
    (continuousAt_const.add continuousAt_snd).eventually (gt_mem_nhds (by simpa))
  filter_upwards [hd.eventually (by simp), ha.eventually_nhds, hlt] with p hp hseg hb ht h
  have hc : Tendsto (fun q => (q, p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact stable_step (u := u) (F := fun q => q + p.2 • D (q, p.2)) h hb.le
    (continuousAt_id.add (continuousAt_const.smul (hp.continuousAt.tendsto.comp hc)))
    ((hc.eventually hseg).mono fun _ hq => hq ht)

private def patch (U : Set E) (f : E → E) (g : Fin m → E → E) (x : E) (T : ℝ)
    (S : Submodule ℝ E) : Prop :=
  ∃ (a : E) (φ : E → E) (s : ℝ), a ∈ S ∧ s < T ∧ ContDiffAt ℝ 2 φ a ∧
    (fderiv ℝ φ a).IsInvertible ∧ φ a ∈ U ∧ LARC f g (φ a) ∧
    ∀ᶠ z in 𝓝 a, z ∈ S → stable U f g x s (φ z)

private theorem split_direction {S : Submodule ℝ E} {v : E} (hv : v ∉ S) :
    ∃ l : E →L[ℝ] ℝ, l v = 1 ∧ (∀ a ∈ S, l a = 0) ∧
      ∀ z ∈ S ⊔ Submodule.span ℝ {v}, z - l z • v ∈ S := by
  obtain ⟨r, hr, hk⟩ := Submodule.exists_le_ker_of_notMem hv
  let l : E →L[ℝ] ℝ := (r v)⁻¹ • r.toContinuousLinearMap
  have h1 : l v = 1 := inv_mul_cancel₀ hr
  have h0 (a) (ha : a ∈ S) : l a = 0 := by
    change (r v)⁻¹ * r a = 0
    rw [show r a = 0 from hk ha, mul_zero]
  refine ⟨l, h1, h0, fun z hz => ?_⟩
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simpa [map_add, h0 w hw, h1] using hw

-- Replace one transverse coordinate by elapsed time. Projecting along the
-- pulled-back velocity makes the new chart's derivative exactly the old one.
omit [FiniteDimensional ℝ E] in
private theorem chart_deriv {a v : E} {φ : E → E} {D : E × ℝ → E}
    (l : E →L[ℝ] ℝ) (ha : l a = 0) (hφ : ContDiffAt ℝ 2 φ a)
    (hd : ContDiffAt ℝ 2 D (φ a, 0)) (he : D (φ a, 0) = fderiv ℝ φ a v) :
    let p := fun z => z - l z • v
    let ψ := fun z => φ (p z) + l z • D (φ (p z), l z)
    ContDiffAt ℝ 2 ψ a ∧ fderiv ℝ ψ a = fderiv ℝ φ a ∧ ψ a = φ a := by
  intro p ψ
  have hp : p a = a := by simp [p, ha]
  have cp : ContDiffAt ℝ 2 p a := contDiffAt_id.sub (l.contDiff.contDiffAt.smul contDiffAt_const)
  have cφ : ContDiffAt ℝ 2 φ (p a) := by rwa [hp]
  have cD : ContDiffAt ℝ 2 D (φ (p a), l a) := by rwa [hp, ha]
  have cd : ContDiffAt ℝ 2 (fun z => D (φ (p z), l z)) a :=
    cD.comp a ((cφ.comp a cp).prodMk l.contDiff.contDiffAt)
  refine ⟨(cφ.comp a cp).add (l.contDiff.contDiffAt.smul cd), ?_, by simp [ψ, hp, ha]⟩
  have dp := (hasFDerivAt_id (𝕜 := ℝ) a).fun_sub (l.hasFDerivAt.smul_const v)
  have dφ := (cφ.differentiableAt (by simp)).hasFDerivAt.comp a dp
  have h := dφ.fun_add (l.hasFDerivAt.fun_smul (cd.differentiableAt (by simp)).hasFDerivAt)
  refine h.fderiv.trans ?_
  ext w
  simp [p, ha, he]


private theorem positive_patch {S : Submodule ℝ E} {a v : E} {ψ : E → E} {b : ℝ}
    (ha : a ∈ S) (hv : v ∈ S) (l : E →L[ℝ] ℝ) (h0 : l a = 0) (h1 : l v = 1)
    (hψ : ContDiffAt ℝ 2 ψ a) (hi : (fderiv ℝ ψ a).IsInvertible)
    (hU : U ∈ 𝓝 (ψ a)) (hr : ∀ᶠ y in 𝓝 (ψ a), LARC f g y) (hb : b < T)
    (hs : ∀ᶠ z in 𝓝 a, z ∈ S → 0 < l z → stable U f g x b (ψ z)) :
    patch U f g x T S := by
  have h : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 2 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
      ψ z ∈ U ∧ LARC f g (ψ z) ∧
      ∀ᶠ w in 𝓝 z, w ∈ S → 0 < l w → stable U f g x b (ψ w) :=
    (hψ.eventually (by simp)).and
      (((hψ.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds).and
        ((hψ.continuousAt.eventually hU).and
          ((hψ.continuousAt.eventually hr).and hs.eventually_nhds)))
  have ht : Tendsto (fun t : ℝ => a + t • v) (𝓝[>] 0) (𝓝 a) := by
    simpa using (show Continuous (fun t : ℝ => a + t • v) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨t, ht', hd, hinv, hu, hl, hh⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ht.eventually h)).exists
  refine ⟨_, ψ, b, S.add_mem ha (S.smul_mem t hv), hb, hd, hinv, hu, hl, ?_⟩
  have hpos : 0 < l (a + t • v) := by simpa [h0, h1] using (show 0 < t from ht')
  filter_upwards [hh, l.continuous.continuousAt.eventually (lt_mem_nhds hpos)] with z hz hp hz'
  exact hz hz' hp

private theorem extend_patch {S : Submodule ℝ E} {a : E} {φ : E → E} {s : ℝ}
    (ha : a ∈ S) (hs : s < T) (hφ : ContDiffAt ℝ 2 φ a) (hi : (fderiv ℝ φ a).IsInvertible)
    (hU : U ∈ 𝓝 (φ a)) (hr : ∀ᶠ y in 𝓝 (φ a), LARC f g y)
    (hp : ∀ᶠ z in 𝓝 a, z ∈ S → stable U f g x s (φ z))
    {u : Fin m → ℝ} (hX : ContDiffAt ℝ 2 (field f g u) (φ a))
    (hv : pullback ℝ φ (field f g u) a ∉ S) :
    ∃ S' : Submodule ℝ E, S < S' ∧ patch U f g x T S' := by
  let v := pullback ℝ φ (field f g u) a
  let S' := S ⊔ Submodule.span ℝ {v}
  have hv' : v ∈ S' := Submodule.mem_sup_right (Submodule.subset_span (mem_singleton v))
  have hle : S ≤ S' := le_sup_left
  refine ⟨S', lt_of_le_not_ge hle (fun h => hv (h hv')), ?_⟩
  obtain ⟨l, h1, h0, hproj⟩ := split_direction hv
  obtain ⟨b, hsb, hb⟩ := exists_between hs
  obtain ⟨D, hd, he, hstep⟩ := flow_step hsb hU hX x
  let p := fun z => z - l z • v
  let ψ := fun z => φ (p z) + l z • D (φ (p z), l z)
  have hp0 : p a = a := by simp [p, h0 a ha]
  have hvD : D (φ a, 0) = fderiv ℝ φ a v := he.trans (fderiv_pullback φ _ a hi).symm
  obtain ⟨hc, hder, hval⟩ := chart_deriv l (h0 a ha) hφ hd hvD
  change ψ a = φ a at hval
  apply positive_patch (ψ := ψ) (hle ha) hv' l (h0 a ha) h1 hc (hder.symm ▸ hi)
    (hval.symm ▸ hU) (hval.symm ▸ hr) hb
  have ht : Tendsto p (𝓝 a) (𝓝 a) := by
    simpa only [hp0] using (show Continuous p by unfold p; fun_prop).tendsto a
  have hl : Tendsto l (𝓝 a) (𝓝 0) := h0 a ha ▸ l.continuous.tendsto a
  have hq : Tendsto (fun z => (φ (p z), l z)) (𝓝 a) (𝓝 (φ a, (0 : ℝ))) :=
    (hφ.continuousAt.tendsto.comp ht).prodMk_nhds hl
  filter_upwards [ht.eventually hp, hq.eventually hstep] with z hz h hz' hpos
  exact h hpos (hz (hproj z hz'))

private theorem enlarge {S : Submodule ℝ E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (h : patch U f g x T S) (hne : S ≠ ⊤) :
    ∃ S' : Submodule ℝ E, S < S' ∧ patch U f g x T S' := by
  obtain ⟨a, φ, s, ha, hs, hd, hi, hu, hr, hp⟩ := h
  have hsm (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ f y ∧ ∀ i, ContDiffAt ℝ ∞ (g i) y :=
    ⟨hf.contDiffAt (hU.mem_nhds hy), fun i => (hg i).contDiffAt (hU.mem_nhds hy)⟩
  have he := hd.continuousAt.eventually (hU.eventually_mem hu)
  have hsm' := he.mono fun z hz => hsm (φ z) hz
  have hl := hr.eventually (hsm _ hu).1 (hsm _ hu).2
  have hc := (hd.eventually (by simp)).and
    (((hd.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds).and
      (he.and ((hd.continuousAt.eventually hl.eventually_nhds).and hp.eventually_nhds)))
  obtain ⟨b, hb, ⟨hb', hbi, hbu, hbr, hbp⟩, u, hv⟩ :=
    exists_transverse hne ha hd hi hr hsm' hc
  refine extend_patch hb hs hb' hbi (hU.mem_nhds hbu) hbr hbp ?_ hv
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by simp
  exact ((hsm _ hbu).1.add (ContDiffAt.sum (fun i _ =>
    contDiffAt_const.smul ((hsm _ hbu).2 i)))).of_le h2


private theorem full_patch (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hr : LARC f g x) (hT : 0 < T) : patch U f g x T ⊤ := by
  classical
  have h0 : patch U f g x T ⊥ := by
    refine ⟨0, fun z => x + z, 0, Submodule.zero_mem _, hT,
      contDiffAt_const.add contDiffAt_id, ?_, by simpa, by simpa, ?_⟩
    · exact ⟨ContinuousLinearEquiv.refl ℝ _,
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add x).fderiv.symm⟩
    · refine Eventually.of_forall fun z hz => ?_
      simp only [show z = 0 from hz, add_zero]
      exact ⟨id, continuousAt_id, rfl, (hU.eventually_mem hx).mono fun _ h =>
        ⟨0, le_rfl, .refl h⟩⟩
  let P := fun n => ∃ S : Submodule ℝ E, patch U f g x T S ∧ Module.finrank ℝ S = n
  have hP : P (Module.finrank ℝ (⊥ : Submodule ℝ E)) := ⟨_, h0, rfl⟩
  obtain ⟨S, hs, hn⟩ := Nat.findGreatest_spec (Submodule.finrank_le _) hP
  by_cases he : S = ⊤
  · rwa [← he]
  obtain ⟨S', hlt, hs'⟩ := enlarge hU hf hg hs he
  have hg' : P (Module.finrank ℝ S') := ⟨_, hs', rfl⟩
  exact False.elim ((Submodule.finrank_lt_finrank_of_lt hlt).not_ge
    (hn.symm ▸ Nat.le_findGreatest S'.finrank_le hg'))

private theorem accessible_patch (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hr : LARC f g x) (hT : 0 < T) :
    ∃ s < T, ∃ y, ∀ᶠ z in 𝓝 y, stable U f g x s z := by
  obtain ⟨a, φ, s, _, hs, hd, ⟨e, he⟩, _, _, hp⟩ := full_patch hU hx hf hg hr hT
  have h := hd.hasStrictFDerivAt_fderiv (by simp)
  rw [← he] at h
  refine ⟨s, hs, φ a, ?_⟩
  rw [← h.map_nhds_eq_of_equiv, eventually_map]
  exact hp.mono fun _ hz => hz Submodule.mem_top

/-- Local accessibility with an arbitrarily small positive time budget. -/
theorem accessibility_in_time (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hr : LARC f g x) (hT : 0 < T) :
    (interior (ReachableSetInTime U f g T x)).Nonempty := by
  obtain ⟨s, hs, y, hp⟩ := accessible_patch hU hx hf hg hr hT
  refine ⟨y, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hp] with z hz
  obtain ⟨H, _, rfl, hH⟩ := hz
  obtain ⟨t, ht, h⟩ := hH.self_of_nhds
  exact ⟨t, ht.trans hs.le, h⟩

/-- Hermann–Krener accessibility for smooth control-affine dynamics on an open set. -/
theorem hermann_krener (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U)
    (hr : LARC f g x) : (interior (ReachableSet U f g x)).Nonempty := by
  refine (accessibility_in_time hU hx hf hg hr one_pos).mono (interior_mono ?_)
  rintro y ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-- The real-analytic version of the accessibility theorem. -/
theorem hermann_krener_analytic (hU : IsOpen U) (hx : x ∈ U)
    (hf : AnalyticOnNhd ℝ f U) (hg : ∀ i, AnalyticOnNhd ℝ (g i) U)
    (hr : LARC f g x) : (interior (ReachableSet U f g x)).Nonempty :=
  hermann_krener hU hx (hf.contDiffOn hU.uniqueDiffOn)
    (fun i => (hg i).contDiffOn hU.uniqueDiffOn) hr

/-- Chow–Rashevskii. Reach an interior endpoint for half the budget. Nearby
initial points reach that same open patch continuously, so reversing their
paths gives the return leg to each of the nearby points. -/
theorem chow_rashevskii (hU : IsOpen U) (hx : x ∈ U)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) U) (hr : LARC 0 g x) (hT : 0 < T) :
    x ∈ interior (ReachableSetInTime U 0 g T x) := by
  obtain ⟨s, hs, y, hp⟩ := accessible_patch hU hx contDiffOn_const hg hr (half_pos hT)
  obtain ⟨H, hc, he, hH⟩ := hp.self_of_nhds
  rw [← he] at hp
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.eventually hp, hH] with z hz h
  obtain ⟨G, _, he', hG⟩ := hz
  obtain ⟨t, ht, ht'⟩ := hG.self_of_nhds
  obtain ⟨r, hr', hr''⟩ := h
  rw [he'] at ht'
  exact ⟨t + r, by linarith, ht'.trans hr''.reverse⟩

/-- Real-analytic driftless systems are short-time locally controllable at full rank. -/
theorem chow_rashevskii_analytic (hU : IsOpen U) (hx : x ∈ U)
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) U) (hr : LARC 0 g x) (hT : 0 < T) :
    x ∈ interior (ReachableSetInTime U 0 g T x) :=
  chow_rashevskii hU hx (fun i => (hg i).contDiffOn hU.uniqueDiffOn) hr hT


/-! ### The control ideal and linear systems -/

/-- The Lie ideal generated by the input fields within the accessibility algebra. -/
inductive ControlIdeal (f : E → E) (g : Fin m → E → E) : (E → E) → Prop
  | zero : ControlIdeal f g 0
  | input (j : Fin m) : ControlIdeal f g (g j)
  | add {X Y} : ControlIdeal f g X → ControlIdeal f g Y → ControlIdeal f g (X + Y)
  | smul (c : ℝ) {X} : ControlIdeal f g X → ControlIdeal f g (c • X)
  | bracket {X Y} : Generated f g X → ControlIdeal f g Y → ControlIdeal f g (lieBracket ℝ X Y)

/-- Values of fields from the control ideal. -/
def idealValues (f : E → E) (g : Fin m → E → E) (x : E) : Submodule ℝ E where
  carrier := {v | ∃ X, ControlIdeal f g X ∧ X x = v}
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨_, .add hX hY, rfl⟩
  zero_mem' := ⟨_, .zero, rfl⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, rfl⟩
    exact ⟨_, .smul c hX, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem ControlIdeal.generated {X : E → E} (h : ControlIdeal f g X) : Generated f g X := by
  induction h with
  | zero => simpa using (Generated.smul 0 (Generated.drift (f := f) (g := g)))
  | input i => exact .input i
  | add _ _ hx hy => exact .add hx hy
  | smul c _ hx => exact .smul c hx
  | bracket hX _ hy => exact .bracket hX hy

/-- Iterated adjoint action, with the drift in the first argument. -/
def iteratedAd (f Y : E → E) (k : ℕ) : E → E := (lieBracket ℝ f)^[k] Y

section Linear

open Matrix Polynomial

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- The input fields are constant, with values given by the columns of `B`. -/
def linearInputs (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (_ : Fin n → ℝ) := B.col j

theorem field_linear (u : Fin m → ℝ) (x : Fin n → ℝ) :
    field A.mulVec (linearInputs B) u x = A *ᵥ x + B *ᵥ u := by
  unfold field
  congr 1
  ext i
  simp [Finset.sum_apply, linearInputs, mulVec, dotProduct, mul_comm]

private theorem drift_deriv (x : Fin n → ℝ) :
    HasFDerivAt A.mulVec (A.mulVecLin.toContinuousLinearMap) x :=
  A.mulVecLin.toContinuousLinearMap.hasFDerivAt

private theorem bracket_constant (v : Fin n → ℝ) :
    lieBracket ℝ A.mulVec (fun _ => v) = fun _ => -(A *ᵥ v) := by
  funext x
  rw [lieBracket, (drift_deriv A x).fderiv, (hasFDerivAt_const v x).fderiv]
  simp

/-- With `[X,Y] = DY X - DX Y`, the k-th bracket is `(-1)^k A^k B e_j`. -/
theorem iteratedAd_linear (j : Fin m) (k : ℕ) :
    iteratedAd A.mulVec (linearInputs B j) k = fun _ => (-1 : ℝ)^k • (A^k * B).col j := by
  induction k with
  | zero => simp [iteratedAd]; rfl
  | succ k ih =>
    rw [show iteratedAd A.mulVec (linearInputs B j) (k + 1) =
      lieBracket ℝ A.mulVec (iteratedAd A.mulVec (linearInputs B j) k) from
        iterate_succ_apply' _ _ _, ih, bracket_constant]
    funext x
    simp only [mulVec_smul, ← mulVec_single_one, mulVec_mulVec, pow_succ', Matrix.mul_assoc,
      mul_smul, neg_smul, one_smul]

private def kalmanSpace := Submodule.span ℝ (range (controllabilityMatrix A B n).col)

private theorem column_mem (k : ℕ) (j : Fin m) :
    A^k *ᵥ B.col j ∈ kalmanSpace A B := by
  by_cases hn : n = 0
  · subst n
    rw [Subsingleton.elim (A^k *ᵥ B.col j) 0]
    exact (kalmanSpace A B).zero_mem
  have hpoly : A.charpoly ≠ 1 := by
    intro he
    exact hn (by simpa using congrArg natDegree he)
  have hd : (X ^ k %ₘ A.charpoly).natDegree < n := by
    simpa using natDegree_modByMonic_lt (X ^ k) A.charpoly_monic hpoly
  rw [Matrix.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range, sum_mulVec]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_mulVec]
  refine Submodule.smul_mem _ _ ?_
  have hlt := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hd
  rw [← mulVec_single_one, mulVec_mulVec, mulVec_single_one]
  exact Submodule.subset_span ⟨(⟨i, hlt⟩, j), rfl⟩

private theorem kalman_invariant {v : Fin n → ℝ} (h : v ∈ kalmanSpace A B) :
    A *ᵥ v ∈ kalmanSpace A B := by
  unfold kalmanSpace at h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨k, j⟩, rfl⟩ := hv
    change A *ᵥ (A^k.val * B).col j ∈ _
    simpa only [pow_succ', ← mulVec_single_one, mulVec_mulVec, Matrix.mul_assoc] using
      column_mem A B (k.val + 1) j
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mulVec_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ c h

private theorem affine_bracket (c d : ℝ) (v w : Fin n → ℝ) :
    lieBracket ℝ (fun x => c • (A *ᵥ x) + v) (fun x => d • (A *ᵥ x) + w) =
      fun _ => d • (A *ᵥ v) - c • (A *ᵥ w) := by
  funext x
  have hd (a : ℝ) (b : Fin n → ℝ) :
      HasFDerivAt (fun y => a • (A *ᵥ y) + b) (a • A.mulVecLin.toContinuousLinearMap) x :=
    ((drift_deriv A x).const_smul a).add_const b
  rw [lieBracket, (hd d w).fderiv, (hd c v).fderiv]
  change d • (A *ᵥ (c • (A *ᵥ x) + v)) - c • (A *ᵥ (d • (A *ᵥ x) + w)) = _
  simp only [mulVec_add, mulVec_smul, smul_add, smul_comm d c]
  abel

private theorem affine_generated {Y : (Fin n → ℝ) → Fin n → ℝ}
    (h : Generated A.mulVec (linearInputs B) Y) :
    ∃ (c : ℝ) (v : Fin n → ℝ), v ∈ kalmanSpace A B ∧ Y = fun x => c • (A *ᵥ x) + v := by
  induction h with
  | drift => exact ⟨1, 0, Submodule.zero_mem _, by simp⟩
  | input j =>
    refine ⟨0, B.col j, ?_, by simp; rfl⟩
    simpa using column_mem A B 0 j
  | add _ _ h₁ h₂ =>
    obtain ⟨c, v, hv, rfl⟩ := h₁
    obtain ⟨d, w, hw, rfl⟩ := h₂
    exact ⟨c + d, v + w, Submodule.add_mem _ hv hw, by funext x; simp [add_smul]; abel⟩
  | smul a _ ih =>
    obtain ⟨c, v, hv, rfl⟩ := ih
    exact ⟨a * c, a • v, Submodule.smul_mem _ a hv, by funext x; simp [mul_smul, smul_add]⟩
  | bracket _ _ h₁ h₂ =>
    obtain ⟨c, v, hv, rfl⟩ := h₁
    obtain ⟨d, w, hw, rfl⟩ := h₂
    exact ⟨0, _, Submodule.sub_mem _ (Submodule.smul_mem _ d (kalman_invariant A B hv))
      (Submodule.smul_mem _ c (kalman_invariant A B hw)), by simp [affine_bracket]⟩


private theorem ideal_constant {Y : (Fin n → ℝ) → Fin n → ℝ}
    (h : ControlIdeal A.mulVec (linearInputs B) Y) : ∀ x, Y x = Y 0 := by
  induction h with
  | zero | input => exact fun _ => rfl
  | add _ _ h₁ h₂ => exact fun x => congrArg₂ (· + ·) (h₁ x) (h₂ x)
  | smul c _ ih => exact fun x => congrArg (c • ·) (ih x)
  | @bracket X Y hX _ ih =>
    obtain ⟨c, v, _, rfl⟩ := affine_generated A B hX
    have he : Y = fun x => (0 : ℝ) • (A *ᵥ x) + Y 0 := by
      funext x
      simpa using ih x
    rw [he, affine_bracket]
    exact fun _ => rfl

private theorem kalman_le_ideal (x : Fin n → ℝ) :
    kalmanSpace A B ≤ idealValues A.mulVec (linearInputs B) x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k, j⟩, rfl⟩
  have h (i : ℕ) : ControlIdeal A.mulVec (linearInputs B)
      (iteratedAd A.mulVec (linearInputs B j) i) := by
    induction i with
    | zero => exact .input j
    | succ i ih =>
      unfold iteratedAd at *
      rw [iterate_succ_apply']
      exact .bracket .drift ih
  refine ⟨_, .smul (((-1 : ℝ)^k.val)⁻¹) (h k.val), ?_⟩
  rw [Pi.smul_apply, iteratedAd_linear, inv_smul_smul₀ (by simp)]
  rfl

/-- At the origin the drift contributes no additional direction. -/
theorem linear_lieValues_zero :
    lieValues A.mulVec (linearInputs B) 0 =
      Submodule.span ℝ (range (controllabilityMatrix A B n).col) := by
  apply le_antisymm
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨c, v, hv, rfl⟩ := affine_generated A B hY
    simpa [kalmanSpace] using hv
  · intro v hv
    obtain ⟨Y, hY, he⟩ := kalman_le_ideal A B 0 hv
    exact ⟨Y, hY.generated, he⟩

/-- At any state, the control ideal evaluates to exactly the Kalman column space. -/
theorem linear_idealValues (x : Fin n → ℝ) :
    idealValues A.mulVec (linearInputs B) x =
      Submodule.span ℝ (range (controllabilityMatrix A B n).col) := by
  refine le_antisymm ?_ (kalman_le_ideal A B x)
  rw [← linear_lieValues_zero]
  rintro _ ⟨Y, hY, rfl⟩
  exact ⟨Y, hY.generated, (ideal_constant A B hY x).symm⟩

theorem linear_larc_iff_controllable :
    LARC A.mulVec (linearInputs B) 0 ↔ IsControllable A B := by
  rw [LARC, linear_lieValues_zero, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  rfl

theorem linear_larc_iff_kalman :
    LARC A.mulVec (linearInputs B) 0 ↔ (controllabilityMatrix A B n).rank = n := by
  rw [linear_larc_iff_controllable, IsControllable, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]

theorem linear_ideal_iff_kalman (x : Fin n → ℝ) :
    idealValues A.mulVec (linearInputs B) x = ⊤ ↔ (controllabilityMatrix A B n).rank = n := by
  rw [linear_idealValues, ← linear_larc_iff_kalman, LARC, linear_lieValues_zero]

end Linear


/-! ### Brockett's integrator -/

/-- The two input fields in the convention `ż = x u₂ - y u₁`. -/
def brockettInputs : Fin 2 → (Fin 3 → ℝ) → Fin 3 → ℝ :=
  ![fun x => ![1, 0, -x 1], fun x => ![0, 1, x 0]]

theorem field_brockett (u : Fin 2 → ℝ) (x : Fin 3 → ℝ) :
    field 0 brockettInputs u x = ![u 0, u 1, x 0 * u 1 - x 1 * u 0] := by
  funext i
  fin_cases i <;> simp [field, Fin.sum_univ_two, brockettInputs]
  ring

theorem brockett_bracket (x : Fin 3 → ℝ) :
    lieBracket ℝ (brockettInputs 0) (brockettInputs 1) x = ![0, 0, 2] := by
  let π : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have h₁ : HasFDerivAt (brockettInputs 0) (ContinuousLinearMap.pi ![0, 0, -π 1]) x := by
    apply (hasFDerivAt_pi (φ := fun i y => brockettInputs 0 y i)).mpr
    intro i
    fin_cases i
    · exact hasFDerivAt_const _ _
    · exact hasFDerivAt_const _ _
    · exact (hasFDerivAt_apply 1 x).neg
  have h₂ : HasFDerivAt (brockettInputs 1) (ContinuousLinearMap.pi ![0, 0, π 0]) x := by
    apply (hasFDerivAt_pi (φ := fun i y => brockettInputs 1 y i)).mpr
    intro i
    fin_cases i
    · exact hasFDerivAt_const _ _
    · exact hasFDerivAt_const _ _
    · exact hasFDerivAt_apply 0 x
  rw [lieBracket, h₂.fderiv, h₁.fderiv]
  funext i
  fin_cases i <;> norm_num [ContinuousLinearMap.pi_apply, π, brockettInputs]

theorem brockett_larc (x : Fin 3 → ℝ) : LARC 0 brockettInputs x := by
  apply Submodule.eq_top_iff'.mpr
  intro v
  let c := (v 2 + v 0 * x 1 - v 1 * x 0) / 2
  refine ⟨_, .add (.add (.smul (v 0) (.input 0)) (.smul (v 1) (.input 1)))
    (.smul c (.bracket (.input 0) (.input 1))), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, brockett_bracket]
  funext i
  fin_cases i <;> simp [brockettInputs, c]

theorem brockett_larc_origin : LARC 0 brockettInputs 0 := brockett_larc 0

theorem brockett_stlc (x : Fin 3 → ℝ) (hT : 0 < T) :
    x ∈ interior (ReachableSetInTime univ 0 brockettInputs T x) := by
  apply chow_rashevskii isOpen_univ (mem_univ _) _ (brockett_larc x) hT
  intro j
  apply ContDiff.contDiffOn
  apply contDiff_pi.mpr
  intro i
  fin_cases j <;> fin_cases i <;> simp [brockettInputs] <;> fun_prop

end ControlPaperLib.Foundations.LieRank

