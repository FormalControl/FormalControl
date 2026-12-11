import Papers.ClassicalObstructions.Statement
import Mathlib

set_option autoImplicit false

namespace Papers.ClassicalObstructions

open Set Filter ControlPaperLib.Foundations
open scoped Topology Matrix

theorem brockett_c1_invertible_linearization_image_condition_proved :
    brockett_c1_invertible_linearization_image_condition := by
  intro n m f k L hk hc hf hd U hU
  have hg : Tendsto (fun x => (x, k x)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0 : State n), (0 : State m)))
    simpa [hk] using (tendsto_id (x := 𝓝 (0 : State n))).prodMk_nhds hc
  have h := image_mem_map (m := fun x => f x (k x)) (hg hU)
  rw [hd.map_nhds_eq_of_equiv] at h
  rw [hf] at h
  exact mem_of_superset h fun _ ⟨x, hx, he⟩ => ⟨(x, k x), hx, he⟩

private theorem missing_line {S : Set (State 3)} (v : ℝ → State 3)
    (hc : ContinuousAt v 0) (hz : v 0 = 0) (hm : ∀ e, e ≠ 0 → v e ∉ S) :
    S ∉ 𝓝 0 := by
  intro h
  have hp := hc (hz ▸ h : S ∈ 𝓝 (v 0))
  obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.mp hp
  apply hm (e / 2) (by positivity)
  apply he'
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he] using half_lt_self he

theorem brockett_integrator_and_unicycle_fail_image_condition_proved :
    brockett_integrator_and_unicycle_fail_image_condition := by
  have hi : ∀ e : ℝ, e ≠ 0 → ![0, 0, e] ∉ range (Function.uncurry brockettIntegrator) := by
    rintro e he ⟨⟨x,u⟩, h⟩
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    change u 0 = 0 at h₀
    change u 1 = 0 at h₁
    change x 0 * u 1 - x 1 * u 0 = e at h₂
    exact he (by simpa [h₀,h₁] using h₂.symm)
  let S := {p : State 3 × State 2 | |p.1 2| < Real.pi / 2}
  have hu : ∀ e : ℝ, e ≠ 0 → ![0,e,0] ∉ Function.uncurry unicycleDynamics '' S := by
    rintro e he ⟨⟨x,u⟩, hx, h⟩
    change |x 2| < Real.pi / 2 at hx
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    change u 0 * Real.cos (x 2) = 0 at h₀
    change u 0 * Real.sin (x 2) = e at h₁
    obtain ⟨hl,hr⟩ := abs_lt.mp hx
    have hp := Real.cos_pos_of_mem_Ioo (show x 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨hl, hr⟩)
    have hz := (mul_eq_zero.mp h₀).resolve_right hp.ne'
    exact he (by simpa [hz] using h₁.symm)
  refine ⟨hi, hu, ?_, ?_⟩
  · intro h
    apply missing_line (fun e : ℝ => ![0,0,e]) (by fun_prop) (by ext i; fin_cases i <;> rfl) hi
    simpa using h univ univ_mem
  · intro h
    apply missing_line (fun e : ℝ => ![0,e,0]) (by fun_prop) (by ext i; fin_cases i <;> rfl) hu
    apply h S
    exact (isOpen_lt (by fun_prop : Continuous (fun p : State 3 × State 2 => |p.1 2|))
      continuous_const).mem_nhds (by simpa using half_pos Real.pi_pos)

theorem nonholonomic_no_invertible_c1_stabilizer_proved :
    nonholonomic_no_invertible_c1_stabilizer := by
  have aux {f : State 3 → State 2 → State 3} (h : ¬ CoversZeroNhdsLocally f) :
      ¬ HasInvertibleC1Feedback f := by
    rintro ⟨k,L,hk,hf,hc,hd⟩
    exact h (brockett_c1_invertible_linearization_image_condition_proved 3 2 f k L
      hk hc.continuousAt hf hd)
  obtain ⟨_,_,hi,hu⟩ := brockett_integrator_and_unicycle_fail_image_condition_proved
  exact ⟨aux hi, aux hu⟩

private def plant : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, -1]
private def input : State 3 := ![0, -1, 0]
private def output : State 3 := ![1, 1, 0]

private theorem linear_field (k : ℝ) (z : State 3) :
    (plant + k • Matrix.vecMulVec input output) *ᵥ z =
      ![z 1, -(k * (z 0 + z 1)), -z 2] := by
  ext i
  fin_cases i <;> simp [plant, input, output, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Matrix.vecMulVec, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def energy (k : ℝ) (z : State 3) : ℝ :=
  k * z 0 ^ 2 + k * z 0 * z 1 + z 1 ^ 2 + z 2 ^ 2

private theorem energy_bounds {k : ℝ} (hk : 0 < k) (hk' : k < 1) (z : State 3) :
    k / 2 * (∑ i, z i ^ 2) ≤ energy k z ∧ energy k z ≤ 2 * (∑ i, z i ^ 2) := by
  simp only [Fin.sum_univ_three, energy]
  constructor
  · nlinarith [mul_nonneg hk.le (sq_nonneg (z 0 + z 1)),
      mul_nonneg (sub_nonneg.mpr hk'.le) (sq_nonneg (z 1)),
      mul_nonneg (sub_nonneg.mpr hk'.le) (sq_nonneg (z 2)), sq_nonneg (z 2)]
  · nlinarith [mul_nonneg hk.le (sq_nonneg (z 0 - z 1)),
      mul_nonneg (sub_nonneg.mpr hk'.le) (sq_nonneg (z 0)),
      mul_nonneg (sub_nonneg.mpr hk'.le) (sq_nonneg (z 1)), sq_nonneg (z 0),
      sq_nonneg (z 1), sq_nonneg (z 2)]

private theorem linear_decay {k : ℝ} (hk : 0 < k) (hk' : k < 1) (a : State 3)
    (x : ℝ → State 3)
    (hx : IsGlobalForwardSolution (fun z => (plant + k • Matrix.vecMulVec input output) *ᵥ z) a x)
    (t : ℝ) (ht : 0 ≤ t) :
    ∑ i, x t i ^ 2 ≤ (4 / k) * Real.exp (-k * t) * ∑ i, a i ^ 2 := by
  let w := fun s => Real.exp (k * s) * energy k (x s)
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt w
      (Real.exp (k * s) * ((k - 2) * x s 2 ^ 2)) (Ici 0) s := by
    have h := hx.1.2 s hs
    dsimp only at h
    rw [linear_field] at h
    have h₀ := hasDerivWithinAt_pi.mp h 0
    have h₁ := hasDerivWithinAt_pi.mp h 1
    have h₂ := hasDerivWithinAt_pi.mp h 2
    change HasDerivWithinAt _ (x s 1) _ _ at h₀
    change HasDerivWithinAt _ (-(k * (x s 0 + x s 1))) _ _ at h₁
    change HasDerivWithinAt _ (-x s 2) _ _ at h₂
    have he := (((((h₀.pow 2).const_mul k).add (((h₀.const_mul k).mul h₁))).add
      (h₁.pow 2)).add (h₂.pow 2))
    have hex := (((hasDerivAt_id s).const_mul k).exp).hasDerivWithinAt (s := Ici 0)
    convert hex.mul he using 1
    · rfl
    · dsimp [energy]
      ring
  have hm : AntitoneOn w (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s _ => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  change Real.exp (k * t) * energy k (x t) ≤ Real.exp (k * 0) * energy k (x 0) at h
  simp only [mul_zero, Real.exp_zero, one_mul, hx.1.1] at h
  have he : energy k (x t) ≤ Real.exp (-k * t) * energy k a := by
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  have hb := (energy_bounds hk hk' (x t)).1.trans (he.trans
    (mul_le_mul_of_nonneg_left (energy_bounds hk hk' a).2 (Real.exp_pos _).le))
  calc
    ∑ i, x t i ^ 2 = (k / 2 * (∑ i, x t i ^ 2)) / (k / 2) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by ring

private noncomputable def feedback (u : ℝ) := min (u / 2) (Real.exp (2 - u))

private noncomputable def escaping (t : ℝ) : State 3 :=
  ![t + 1 - Real.exp (-t), 1 + Real.exp (-t), 0]

private theorem escaping_sol : IsGlobalForwardSolution
    (fun z => plant *ᵥ z + feedback (output ⬝ᵥ z) • input) (escaping 0) escaping := by
  apply isGlobalForwardSolution_iff_ici.mpr
  refine ⟨rfl, fun t ht => ?_⟩
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  have hout : output ⬝ᵥ escaping t = t + 2 := by
    simp [output, escaping, dotProduct, Fin.sum_univ_three]
    ring
  have hf : feedback (t + 2) = Real.exp (-t) := by
    have he' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    simp only [feedback, show 2 - (t + 2) = -t by ring]
    exact min_eq_right (by linarith [show 0 ≤ t from ht])
  dsimp only
  rw [hout,hf]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · convert (((hasDerivAt_id t).add_const 1).sub he).hasDerivWithinAt using 1
    · rfl
    · simp [plant, input, escaping]
  · convert (he.const_add 1).hasDerivWithinAt using 1
    · rfl
    · simp [plant, input, escaping]
  · convert (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt using 1
    · rfl
    · simp [plant, input, escaping]

theorem aizerman_conjecture_false_dim3_proved : aizerman_conjecture_false_dim3 := by
  refine ⟨plant, input, output, 0, 1, feedback, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · unfold feedback
    fun_prop
  · simp [feedback, (Real.exp_pos _).le]
  · intro s hs
    rcases lt_or_gt_of_ne hs with hn | hp
    · have hh : s / 2 ≤ Real.exp (2 - s) := by linarith [Real.exp_pos (2 - s)]
      simp only [feedback, min_eq_left hh, zero_mul, one_mul]
      constructor <;> nlinarith [sq_pos_of_ne_zero hs]
    · have hh : 0 < feedback s := lt_min (by positivity) (Real.exp_pos _)
      have hu : feedback s ≤ s / 2 := min_le_left _ _
      simp only [zero_mul, one_mul, pow_two]
      exact ⟨mul_pos hp hh, mul_lt_mul_of_pos_left (by linarith) hp⟩
  · intro k hk hk'
    exact ⟨4/k, by positivity, k, hk, linear_decay hk hk'⟩
  · refine ⟨escaping 0, escaping, ?_, escaping_sol, ?_⟩
    · intro h
      have := congrFun h 1
      norm_num [escaping] at this
    · intro h
      have h₁ := (continuous_apply (1 : Fin 3)).continuousAt.tendsto.comp h
      have he : ∀ᶠ t : ℝ in atTop, escaping t 1 < 1 := h₁ (Iio_mem_nhds (show (0 : State 3) 1 < 1 by norm_num))
      obtain ⟨t, ht⟩ := he.exists
      change 1 + Real.exp (-t) < 1 at ht
      linarith [Real.exp_pos (-t)]

open MeasureTheory
open scoped BoundedContinuousFunction

private theorem segment_of_global {n : ℕ} {F : State n → State n} {a : State n}
    {x : ℝ → State n} (hx : IsGlobalForwardSolution F a x) (T : ℝ) :
    IsForwardSolutionSegment F a x T :=
  ⟨hx.1.1, fun t ht => (hx.1.2 t ht.1).mono fun _ h => h.1⟩

/-- On a compact time interval, the integral equation is closed under uniform convergence.
Uniqueness then gives continuous dependence even for a merely continuous field. -/
private theorem continuous_trajectories {n : ℕ} {A K : Set (State n)} {F : State n → State n}
    {T : ℝ} (hT : 0 < T) (hK : IsCompact K) (hF : ContinuousOn F K)
    (x : A → ℝ → State n) (hsol : ∀ a, IsGlobalForwardSolution F a.val (x a))
    (hin : ∀ a, ∀ t ∈ Icc 0 T, x a t ∈ K)
    (huniq : ∀ a (y : ℝ → State n), IsForwardSolutionSegment F a.val y T →
      EqOn y (x a) (Icc 0 T)) :
    Continuous (fun p : A × Icc 0 T => x p.1 p.2) := by
  let J := Icc 0 T
  let B := J →ᵇ K
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  let b (a : A) : B := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => ⟨x a t, hin a t t.property⟩, Continuous.subtype_mk
      (((hsol a).1.continuousOn.mono (fun _ ht => ht.1 : J ⊆ Ici 0)).domRestrict) _⟩
  let P := closure (range b)
  have hc : IsCompact P := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    apply BoundedContinuousFunction.arzela_ascoli univ isCompact_univ _ (by simp)
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (M.toNNReal : ℝ) * r)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (M.toNNReal : ℝ)) _
    rintro u v ⟨_, a, rfl⟩
    have hl := (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (segment_of_global (hsol a) T).2 (C := M.toNNReal) (fun t ht =>
        (show ‖F (x a t)‖ ≤ (M.toNNReal : ℝ) from (hM _ (hin a t ht)).trans (Real.le_coe_toNNReal M)))
    exact hl.dist_le_mul u u.property v v.property
  let : CompactSpace P := isCompact_iff_compactSpace.mp hc
  let g (a : A) : P := ⟨b a, subset_closure (mem_range_self a)⟩
  let ev (z : P) (t : ℝ) : K := z.val (projIcc 0 T hT.le t)
  have evc : Continuous (Function.uncurry ev) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_projIcc (h := hT.le)).comp continuous_snd))
  let field (z : P) (t : ℝ) := F (ev z t)
  have fc : Continuous (Function.uncurry field) := hF.domRestrict.comp evc
  let rhs (a : A) (z : P) (t : ℝ) := a.val + ∫ s in 0..t, field z s
  have rhsC (t : ℝ) : Continuous (fun p : A × P => rhs p.1 p.2 t) :=
    (continuous_subtype_val.comp continuous_fst).add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' fc 0 t).comp
        continuous_snd)
  have idn (a : A) (t : J) : ((g a).val t).val = rhs a (g a) t := by
    have hfield (s : ℝ) (hs : s ∈ J) : field (g a) s = F (x a s) := by
      simp only [field, ev, projIcc_of_mem hT.le hs]
      rfl
    have hcf : Continuous (field (g a)) := fc.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      ((hsol a).1.continuousOn.mono (fun _ ht => ht.1 : Icc 0 t.val ⊆ Ici 0))
      (fun s hs => by
        rw [hfield s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
        exact (hsol a).2 s hs.1) (hcf.intervalIntegrable 0 t.val)
    change x a t = a.val + ∫ s in 0..t.val, field (g a) s
    rw [h, (hsol a).1.1, add_sub_cancel]
  have hg : Continuous g := by
    apply continuous_of_isClosed_graph
    have eqgraph : g.graph = ⋂ t : J, {p : A × P | ((p.2.val t).val) = rhs p.1 p.2 t} := by
      ext ⟨a,z⟩
      rw [mem_iInter]
      change g a = z ↔ ∀ t : J, (z.val t).val = rhs a z t
      constructor
      · rintro rfl
        exact idn a
      · intro h
        let y (s : ℝ) := (ev z s).val
        have hy (s : ℝ) (hs : s ∈ J) : y s = rhs a z s := by
          simpa only [y, ev, projIcc_of_mem hT.le hs] using h ⟨s, hs⟩
        have hcf : Continuous (field z) := fc.comp (continuous_const.prodMk continuous_id)
        have hs : IsForwardSolutionSegment F a.val y T := by
          refine ⟨by simpa [rhs] using hy 0 ⟨le_rfl, hT.le⟩, fun t ht => ?_⟩
          have hd := intervalIntegral.integral_hasDerivAt_right (hcf.intervalIntegrable 0 t)
            hcf.stronglyMeasurable.stronglyMeasurableAtFilter hcf.continuousAt
          exact (hd.const_add a.val).hasDerivWithinAt.congr hy (hy _ ht)
        apply Subtype.ext
        apply DFunLike.ext
        intro t
        apply Subtype.ext
        have he := huniq a y hs t.property
        change x a t = (z.val t).val
        simpa only [y, ev, projIcc_of_mem hT.le t.property] using he.symm
    rw [eqgraph]
    apply isClosed_iInter
    intro t
    apply isClosed_eq _ (rhsC t)
    exact continuous_subtype_val.comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))
  exact continuous_subtype_val.comp (continuous_eval.comp
    ((continuous_subtype_val.comp (hg.comp continuous_fst)).prodMk continuous_snd))


private theorem shifted_segment {n : ℕ} {F : State n → State n} {a : State n} {x : ℝ → State n}
    (hx : IsGlobalForwardSolution F a x) {s : ℝ} (hs : 0 < s) (T : ℝ) :
    IsForwardSolutionSegment F (x s) (fun t => x (s + t)) T :=
  ⟨by simp, fun t ht => ((hx.2 _ (add_pos_of_pos_of_nonneg hs ht.1)).comp_const_add s t).hasDerivWithinAt⟩

private theorem no_return {n : ℕ} {F : State n → State n} {a : State n} {x : ℝ → State n}
    (ha : a ≠ 0) (hx : IsGlobalForwardSolution F a x) (hlim : Tendsto x atTop (𝓝 0))
    (hu : ∀ T > 0, ∀ y, IsForwardSolutionSegment F a y T → EqOn y x (Icc 0 T))
    {s : ℝ} (hs : 0 < s) : x s ≠ a := by
  intro he
  have hiter (j : ℕ) : x (j * s) = a := by
    induction j with
    | zero => simpa using hx.1.1
    | succ j ih =>
      have hseg := shifted_segment hx hs (j * s + 1)
      rw [he] at hseg
      have h := hu _ (by positivity) _ hseg
        (show (j : ℝ) * s ∈ Icc 0 (j * s + 1) from ⟨by positivity, by linarith⟩)
      simpa only [Nat.cast_succ, add_mul, one_mul, add_comm s, ih] using h
  have hseq := hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
  apply ha
  apply tendsto_nhds_unique _ hseq
  simpa only [Function.comp_def, hiter] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))

private theorem common_time {n : ℕ} {A : Set (State n)} (hA : IsCompact A)
    {F : State n → State n} {x : A → ℝ → State n} (hx : ∀ a, IsGlobalForwardSolution F a.val (x a))
    (hc : ∀ s > 0, Continuous (fun a => x a s))
    (hlim : ∀ a, Tendsto (x a) atTop (𝓝 0))
    (hstable : LocallyAsymptoticallyStable F) {r : ℝ} (hr : 0 < r) :
    ∃ T > 0, ∀ a, ‖x a T‖ < r := by
  classical
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  obtain ⟨δ, hδ, hsmall⟩ := hstable.2.2 r hr
  have htimes (a : A) : ∃ s > (0 : ℝ), x a s ∈ Metric.ball 0 δ := by
    exact ((eventually_gt_atTop 0).and ((hlim a) (Metric.ball_mem_nhds _ hδ))).exists
  choose s hs hentry using htimes
  let U (a : A) := (fun b => x b (s a)) ⁻¹' Metric.ball 0 δ
  obtain ⟨d, hd⟩ := CompactSpace.elim_nhds_subcover U
    (fun a => (hc _ (hs a)).continuousAt (Metric.isOpen_ball.mem_nhds (hentry a)))
  let T := 1 + ∑ a ∈ d, s a
  have hall : 0 ≤ ∑ a ∈ d, s a := Finset.sum_nonneg fun a _ => (hs a).le
  refine ⟨T, by dsimp [T]; linarith, fun a => ?_⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (show a ∈ ⋃ b ∈ d, U b by rw [hd]; trivial)
  have hle := Finset.single_le_sum (fun b (_ : b ∈ d) => (hs b).le) hb
  have ht : 0 < T - s b := by dsimp [T]; linarith
  have h := hsmall _ hab _ ht _ (shifted_segment (hx a) (hs b) (T - s b))
    (T - s b) ⟨ht.le, le_rfl⟩
  simpa using h


private def Deforms {X : Type*} [TopologicalSpace X] {n : ℕ} (f g : X → State n) : Prop :=
  ∃ H : unitInterval × X → State n, Continuous H ∧ (∀ p, H p ≠ 0) ∧
    (∀ a, H (0,a) = f a) ∧ (∀ a, H (1,a) = g a)

private theorem Deforms.trans {X : Type*} [TopologicalSpace X] {n : ℕ} {f g h : X → State n}
    (hf : Deforms f g) (hg : Deforms g h) : Deforms f h := by
  obtain ⟨H,cH,nH,H₀,H₁⟩ := hf
  obtain ⟨G,cG,nG,G₀,G₁⟩ := hg
  let Z := {z : State n // z ≠ 0}
  let liftH : C(unitInterval × X,Z) := ⟨fun p => ⟨H p, nH p⟩, cH.subtype_mk _⟩
  let liftG : C(unitInterval × X,Z) := ⟨fun p => ⟨G p, nG p⟩, cG.subtype_mk _⟩
  let h₁ : (liftH.curry 0).Homotopy (liftH.curry 1) :=
    ⟨liftH, fun _ => rfl, fun _ => rfl⟩
  let h₂ : (liftH.curry 1).Homotopy (liftG.curry 1) :=
    ⟨liftG, fun a => Subtype.ext ((G₀ a).trans (H₁ a).symm), fun _ => rfl⟩
  let w := h₁.trans h₂
  exact ⟨fun p => (w p).val, continuous_subtype_val.comp w.continuous, fun p => (w p).property,
    fun a => (congrArg Subtype.val (w.map_zero_left a)).trans (H₀ a),
    fun a => (congrArg Subtype.val (w.map_one_left a)).trans (G₁ a)⟩

private theorem inward_displacement {n : ℕ} {r : ℝ}
    {v : Metric.sphere (0 : State n) r → State n} (hc : Continuous v) (hv : ∀ a, ‖v a‖ < r) :
    Deforms (fun a => v a - a.val) (fun a => -a.val) := by
  refine ⟨fun p => (1 - p.1.val) • v p.2 - p.2.val, ?_, ?_, by simp, by simp⟩
  · fun_prop
  · intro p he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2), norm_eq_of_mem_sphere] at hn
    have hle : (1 - p.1.val) * ‖v p.2‖ ≤ ‖v p.2‖ := mul_le_of_le_one_left (norm_nonneg _)
      (by linarith [p.1.property.1])
    linarith [hv p.2]

private theorem flow_deformation {n : ℕ} {F : State n → State n} {r T : ℝ} (hT : 0 < T)
    {x : Metric.sphere (0 : State n) r → ℝ → State n}
    (hc : Continuous (fun p : Metric.sphere (0 : State n) r × Icc 0 T => F (x p.1 p.2)))
    (hsol : ∀ a, IsGlobalForwardSolution F a.val (x a))
    (hne : ∀ a : Metric.sphere (0 : State n) r, F a.val ≠ 0) (hnr : ∀ a, ∀ s > 0, x a s ≠ a.val) :
    Deforms (fun a => F a.val) (fun a => x a T - a.val) := by
  let S := Metric.sphere (0 : State n) r
  let v (a : S) (t : ℝ) := F (x a (projIcc 0 T hT.le t))
  have vc : Continuous (Function.uncurry v) :=
    hc.comp (continuous_fst.prodMk ((continuous_projIcc (h := hT.le)).comp continuous_snd))
  have ve (a : S) {t : ℝ} (ht : t ∈ Icc 0 T) : v a t = F (x a t) := by
    simp only [v, projIcc_of_mem hT.le ht]
  let avg (p : unitInterval × S) := ∫ s in (0 : ℝ)..1, v p.2 (s * (p.1.val * T))
  have ac : Continuous avg := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact vc.comp (f := fun p : (unitInterval × S) × ℝ =>
      (p.1.2, p.2 * (p.1.1.val * T))) (by fun_prop)
  have idn (a : S) (t : unitInterval) : (t.val * T) • avg (t,a) = x a (t.val * T) - a.val := by
    let τ := t.val * T
    have ht : 0 ≤ τ := mul_nonneg t.property.1 hT.le
    have ht' : τ ≤ T := mul_le_of_le_one_left hT.le t.property.2
    change τ • (∫ s in (0 : ℝ)..1, v a (s * τ)) = _
    rw [intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
    have hv : Continuous (v a) := vc.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hsol a).1.continuousOn.mono (fun _ hs => hs.1 : Icc 0 τ ⊆ Ici 0))
      (fun s hs => by rw [ve a ⟨hs.1.le, hs.2.le.trans ht'⟩]; exact (hsol a).2 _ hs.1)
      (hv.intervalIntegrable 0 τ), (hsol a).1.1]
  let w (t : unitInterval) := (1 - t.val) + t.val * T
  have wpos (t : unitInterval) : 0 < w t := by
    rcases eq_or_lt_of_le t.property.1 with he | ht
    · simp [w, ← he]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hT)
  refine ⟨fun p => w p.1 • avg p, ?_, ?_, ?_, ?_⟩
  · dsimp [w]
    fun_prop
  · rintro ⟨t,a⟩
    apply smul_ne_zero (wpos t).ne'
    rcases eq_or_lt_of_le t.property.1 with he | ht
    · have hz := ve a (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      simpa [avg, ← he, hz, (hsol a).1.1] using hne a
    · intro hz
      have h := idn a t
      rw [hz, smul_zero] at h
      exact hnr a _ (mul_pos ht hT) (sub_eq_zero.mp h.symm)
  · intro a
    have hz := ve a (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    simp [w, avg, hz, (hsol a).1.1]
  · intro a
    simpa [w] using idn a 1


private theorem stable_image {n : ℕ} {F : State n → State n} (degree : BrouwerInwardSurjectivity n)
    {U : Set (State n)} (hU : U ∈ 𝓝 0) (hF : ContinuousOn F U)
    (hs : LocallyAsymptoticallyStable F) : F '' U ∈ 𝓝 0 := by
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp hU
  let K := Metric.closedBall (0 : State n) (R / 2)
  have hKU : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨δ,hδ,hstay⟩ := hs.2.2 (R / 2) (half_pos hR)
  obtain ⟨d,hd,hivp⟩ := hs.2.1
  obtain ⟨r,hr,hrs⟩ := exists_between (lt_min (lt_min hd hδ) (half_pos hR))
  obtain ⟨⟨hrd,hrδ⟩,hrR⟩ := lt_min_iff.mp hrs |>.imp_left lt_min_iff.mp
  let S := Metric.sphere (0 : State n) r
  have hinit (a : S) := hivp a.val (Metric.mem_ball.mpr (a.property.trans_lt hrd))
  choose x hsol hlim hu using hinit
  have hin (a : S) (t : ℝ) (ht : 0 ≤ t) : x a t ∈ K := by
    have h := hstay a.val (Metric.mem_ball.mpr (a.property.trans_lt hrδ)) (t + 1)
      (by linarith) _ (segment_of_global (hsol a) _) t ⟨ht, by linarith⟩
    exact mem_closedBall_zero_iff.mpr h.le
  have hc (T : ℝ) (hT : 0 < T) : Continuous (fun p : S × Icc 0 T => x p.1 p.2) :=
    continuous_trajectories hT (isCompact_closedBall _ _) (hF.mono hKU) x hsol
      (fun a t ht => hin a t ht.1) (fun a => hu a T hT)
  have hpoint (t : ℝ) (ht : 0 < t) : Continuous (fun a => x a t) :=
    (hc t ht).comp (continuous_id.prodMk (continuous_const (y := (⟨t, ht.le, le_rfl⟩ : Icc 0 t))))
  obtain ⟨T,hT,hsmall⟩ := common_time (isCompact_sphere _ _) hsol hpoint hlim hs hr
  have hnr (a : S) (s : ℝ) (hs' : 0 < s) : x a s ≠ a.val :=
    no_return (ne_zero_of_mem_sphere hr.ne' a) (hsol a) (hlim a) (hu a) hs'
  have hn (a : S) : F a.val ≠ 0 := by
    intro hz
    have h := hu a 1 zero_lt_one _ (segment_of_global (isGlobalForwardSolution_const hz) 1)
      (show (1 : ℝ) ∈ Icc 0 1 by simp)
    exact hnr a 1 zero_lt_one h.symm
  have hcomp := (hF.mono hKU).comp_continuous (hc T hT)
    (fun p => hin p.1 p.2 p.2.property.1)
  have hom := (flow_deformation hT hcomp hsol hn hnr).trans (inward_displacement (hpoint T hT) hsmall)
  have hsub := (Metric.closedBall_subset_closedBall hrR.le).trans hKU
  exact mem_of_superset (degree r hr F (hF.mono hsub) hom) (image_mono hsub)


private theorem uniform_step {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P : X × ℝ → Prop} (hp : ∀ x : X, ∀ᶠ p in 𝓝 (x,0), P p) :
    ∃ h > (0 : ℝ), ∀ x t, 0 ≤ t → t ≤ h → P (x,t) := by
  have he := isCompact_univ.mem_nhdsSet_prod_of_forall (s := {p | P p})
    (fun x _ => by rw [← nhds_prod_eq]; exact hp x)
  obtain ⟨A,hA,B,hB,hab⟩ := mem_prod_iff.mp he
  obtain ⟨h,hh,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hB
  refine ⟨h,hh,fun x t ht ht' => hab ⟨subset_of_mem_nhdsSet hA (mem_univ x), hsub ?_⟩⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg ht] using ht'

/-- A uniform positive Euler step decreases V away from the inner sublevel set.
The estimate includes every intermediate point on the polygonal segment. -/
private theorem lyapunov_step {n : ℕ} {F : State n → State n} {V : State n → ℝ}
    {O K : Set (State n)} {b c : ℝ} (hc : 0 < c) (hK : IsCompact K)
    (hKO : K ⊆ O) (hKb : ∀ x ∈ K, ‖x‖ < b) (ho : IsOpen O)
    (hF : ContinuousOn F K) (hV : ContDiffOn ℝ 2 V O) (hz : V 0 = 0)
    (hd : ∀ x ∈ K, x ≠ 0 → fderiv ℝ V x (F x) < 0) :
    ∃ h > (0 : ℝ), ∃ q > (0 : ℝ), ∀ x ∈ K, ∀ t ∈ Icc 0 h,
      ‖x + t • F x‖ < b ∧ V (x + t • F x) ≤ max c (V x - q * t) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (p : K × ℝ) := p.1.val + p.2 • F p.1.val
  let D (p : K × ℝ) := fderiv ℝ V (g p) (F p.1.val)
  have cg : Continuous g := (continuous_subtype_val.comp continuous_fst).add
    (continuous_snd.smul (hF.domRestrict.comp continuous_fst))
  have gz (x : K) : g (x,0) = x.val := by simp [g]
  have cV : Continuous (fun x : K => V x.val) := (hV.continuousOn.mono hKO).domRestrict
  have cD (x : K) : ContinuousAt D (x,0) := by
    have hm : g (x,0) ∈ O := gz x ▸ hKO x.property
    exact (((hV.continuousOn_fderiv_of_isOpen ho (by norm_num)) _ hm).continuousAt
      (ho.mem_nhds hm) |>.comp cg.continuousAt).clm_apply (hF.domRestrict.comp continuous_fst).continuousAt
  let L := {x : K | c / 3 ≤ V x.val}
  have hL : IsCompact L := (isClosed_le continuous_const cV).isCompact
  have cD₀ : Continuous (fun x : K => -D (x,0)) := continuous_iff_continuousAt.mpr fun x =>
    ((cD x).comp (f := fun y : K => (y, (0 : ℝ))) (continuousAt_id.prodMk continuousAt_const)).neg
  obtain ⟨m,hm,hdec⟩ := hL.exists_forall_le' cD₀.continuousOn (a := 0) (by
    intro x hx
    have hn : x.val ≠ 0 := by
      intro he
      change c / 3 ≤ V x.val at hx
      rw [he,hz] at hx
      linarith
    simpa [D,g] using neg_pos.mpr (hd _ x.property hn))
  let q := m / 2
  have hq : 0 < q := half_pos hm
  let P (p : K × ℝ) := (‖g p‖ < b ∧ g p ∈ O) ∧
    (V p.1.val < c / 2 ∨ D p < -q) ∧ (c / 2 < V p.1.val ∨ V (g p) < c)
  have hp (x : K) : ∀ᶠ p in 𝓝 (x,0), P p := by
    have hO : g (x,0) ∈ O := gz x ▸ hKO x.property
    have h1 := cg.norm.continuousAt.eventually_lt (continuousAt_const (y := b))
      (show ‖g (x,0)‖ < b by rw [gz]; exact hKb x x.property)
    have h2 := cg.continuousAt (ho.mem_nhds hO)
    have hv := (cV.comp (continuous_fst (Y := ℝ))).continuousAt (x := (x,0))
    have h3 : ∀ᶠ p : K × ℝ in 𝓝 (x,0), V p.1.val < c / 2 ∨ D p < -q := by
      rcases lt_or_ge (V x.val) (c/2) with h | h
      · exact (hv.eventually_lt continuousAt_const h).mono fun _ hp => Or.inl hp
      · have hm' := hdec x (show x ∈ L from (by change c / 3 ≤ V x.val; linarith))
        exact ((cD x).eventually_lt continuousAt_const (show D (x,0) < -q by dsimp [q]; linarith)).mono
          fun _ hp => Or.inr hp
    have h4 : ∀ᶠ p : K × ℝ in 𝓝 (x,0), c/2 < V p.1.val ∨ V (g p) < c := by
      rcases lt_or_ge (c/2) (V x.val) with h | h
      · exact (continuousAt_const.eventually_lt hv h).mono fun _ hp => Or.inl hp
      · have hv' := ((hV.continuousOn _ hO).continuousAt (ho.mem_nhds hO)).comp cg.continuousAt
        exact (hv'.eventually_lt continuousAt_const (show V (g (x,0)) < c by rw [gz]; linarith)).mono
          fun _ hp => Or.inr hp
    exact (h1.and h2).and (h3.and h4)
  obtain ⟨h,hh,hstep⟩ := uniform_step hp
  refine ⟨h,hh,q,hq,fun z hzK t ht => ?_⟩
  let x : K := ⟨z,hzK⟩
  have hall (u : ℝ) (hu : u ∈ Icc 0 h) := hstep x u hu.1 hu.2
  refine ⟨(hall t ht).1.1, ?_⟩
  by_cases hlow : V z ≤ c/2
  · exact ((hall t ht).2.2.resolve_left (not_lt.mpr hlow)).le.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  have hder (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun s => V (g (x,s))) (D (x,u)) u := by
    have hi := (hall u ⟨hu.1, hu.2.trans ht.2⟩).1.2
    have hv := (hV.differentiableOn (by norm_num) _ hi).differentiableAt (ho.mem_nhds hi)
    exact hv.hasFDerivAt.comp_hasDerivAt u (by
      simpa [g, x] using (((hasDerivAt_id u).smul_const (F z)).const_add z))
  rcases eq_or_lt_of_le ht.1 with he | he
  · simp [← he]
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope (fun s => V (g (x,s))) (fun s => D (x,s)) he
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s ⟨hs.1.le,hs.2.le⟩)
  have hneg := (hall u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.1.resolve_left (by
    change ¬ V z < c / 2
    linarith)
  rw [sub_zero, gz, eq_div_iff he.ne'] at hu'
  change V (g (x,t)) ≤ V x.val - q * t
  nlinarith [mul_lt_mul_of_pos_right hneg he]


private theorem lyapunov_image {n : ℕ} {F : State n → State n} (degree : BrouwerInwardSurjectivity n)
    {U : Set (State n)} (hU : U ∈ 𝓝 0) (hF : ContinuousOn F U)
    (hs : HasLocalStrictLyapunov F) : F '' U ∈ 𝓝 0 := by
  obtain ⟨V,R,hR,hz,hV,hstrict⟩ := hs
  let O := Metric.ball (0 : State n) R
  obtain ⟨b,hb,hbsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU (Metric.ball_mem_nhds _ hR))
  let K := Metric.closedBall (0 : State n) (b/2)
  have hsub : Metric.closedBall (0 : State n) b ⊆ O := hbsub.trans inter_subset_right
  have hKb : K ⊆ Metric.closedBall (0 : State n) b := Metric.closedBall_subset_closedBall (by linarith : b/2 ≤ b)
  have hKO := hKb.trans hsub
  have barrier (u : ℝ) (hu : 0 < u) : ∃ l > (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : State n) b,
      u ≤ ‖x‖ → l ≤ V x := by
    let A := Metric.closedBall (0 : State n) b ∩ {x | u ≤ ‖x‖}
    have ha : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨l,hl,h⟩ := ha.exists_forall_le' (hV.continuousOn.mono (inter_subset_left.trans hsub))
      (a := 0) (fun x hx => (hstrict x (hsub hx.1) (by
        intro h
        have := hx.2
        simp [h, not_le.mpr hu] at this)).1)
    exact ⟨l,hl,fun x hx h' => h x ⟨hx,h'⟩⟩
  obtain ⟨l,hl,hbar⟩ := barrier (b/2) (half_pos hb)
  have hv₀ := (hV.continuousOn 0 (Metric.mem_ball_self hR)).continuousAt (Metric.ball_mem_nhds _ hR)
  have small : V ⁻¹' Iio (l/2) ∈ 𝓝 0 := hv₀ (Iio_mem_nhds (hz ▸ half_pos hl))
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Metric.ball_mem_nhds (0 : State n) (half_pos hb)) small)
  let S := Metric.sphere (0 : State n) r
  obtain ⟨d,hd,hdbar⟩ := barrier r hr
  let c := min d l / 4
  have hc : 0 < c := div_pos (lt_min hd hl) (by norm_num)
  have hcd : c < d := by dsimp [c]; linarith [min_le_left d l]
  have hcl : c < l / 2 := by dsimp [c]; linarith [min_le_right d l]
  have hFK := hF.mono (hKb.trans (hbsub.trans inter_subset_left))
  obtain ⟨h,hh,q,hq,hstep⟩ := lyapunov_step (F := F) hc (isCompact_closedBall _ _) hKO
    (fun x hx => (mem_closedBall_zero_iff.mp hx).trans_lt (half_lt_self hb)) Metric.isOpen_ball
    hFK hV hz (fun x hx hn => (hstrict x (hKO hx) hn).2)
  let B := Metric.closedBall (0 : State n) b ∩ V ⁻¹' Iic (l/2)
  have hBK : B ⊆ K := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    by_contra! hlt
    have := hbar x hx.1 hlt.le
    have hval : V x ≤ l/2 := hx.2
    linarith
  let start (a : S) : B := ⟨a.val, by
    have ha := hrsub (Metric.sphere_subset_closedBall a.property)
    exact ⟨hKb (Metric.ball_subset_closedBall ha.1), (show V a.val < l/2 from ha.2).le⟩⟩
  have hstart : Continuous start := continuous_subtype_val.subtype_mk _
  have high (a : S) : c < V a.val := hcd.trans_le (hdbar a.val (start a).property.1 (by simp))
  let move (s : unitInterval) (x : B) := x.val + (s.val * h) • F x.val
  have estimate (s : unitInterval) (x : B) := hstep x.val (hBK x.property) (s.val * h)
    ⟨mul_nonneg s.property.1 hh.le, mul_le_of_le_one_left hh.le s.property.2⟩
  let step (s : unitInterval) (x : B) : B := ⟨move s x, by
    refine ⟨mem_closedBall_zero_iff.mpr (estimate s x).1.le, (estimate s x).2.trans (max_le hcl.le ?_)⟩
    exact (sub_le_self _ (mul_nonneg hq.le (mul_nonneg s.property.1 hh.le))).trans x.property.2⟩
  have cf : Continuous (fun x : B => F x.val) := (hFK.mono hBK).domRestrict
  have cstep : Continuous (Function.uncurry step) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).add
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul (cf.comp continuous_snd))
  let p (j : ℕ) (a : S) : B := (step 1)^[j] (start a)
  have cp (j : ℕ) : Continuous (p j) :=
    ((cstep.comp (continuous_const.prodMk continuous_id)).iterate j).comp hstart
  have bound (j : ℕ) (a : S) : V (p j a).val ≤ max c (V a.val - j * (q*h)) := by
    induction j with
    | zero => simp [p, start]
    | succ j ih =>
      change V ((step 1)^[j+1] (start a)).val ≤ _
      rw [Function.iterate_succ_apply']
      have he := (estimate 1 (p j a)).2
      change V (move 1 (p j a)) ≤ _ at he ⊢
      refine he.trans (max_le (le_max_left ..) ?_)
      simp only [show (1 : unitInterval).val = 1 from rfl, one_mul, Nat.cast_succ]
      rcases le_max_iff.mp ih with low | down
      · exact (sub_le_self _ (mul_nonneg hq.le hh.le)).trans (low.trans (le_max_left ..))
      · exact le_trans (by linarith : V (p j a).val - q*h ≤ V a.val - (j+1)*(q*h)) (le_max_right ..)
  have below (j : ℕ) (a : S) : V (p (j+1) a).val < V a.val := by
    refine (bound (j+1) a).trans_lt (max_lt (high a) ?_)
    apply sub_lt_self
    positivity
  have hom (j : ℕ) : Deforms (fun a : S => F a.val) (fun a => (p (j+1) a).val - a.val) := by
    induction j with
    | zero =>
      let scale (s : unitInterval) := 1 - s.val + s.val * h
      have sp (s : unitInterval) : 0 < scale s := by
        rcases eq_or_lt_of_le s.property.1 with he | hs
        · simp [scale, ← he]
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos hs hh)
      refine ⟨fun z => scale z.1 • F z.2.val, ?_, ?_, ?_, ?_⟩
      · exact (by dsimp [scale]; fun_prop : Continuous (fun z : unitInterval × S => scale z.1)).smul
          ((cf.comp hstart).comp continuous_snd)
      · intro z
        apply smul_ne_zero (sp z.1).ne'
        intro he
        have ha := (hstrict z.2.val (hKO (hBK (start z.2).property)) (ne_zero_of_mem_sphere hr.ne' z.2)).2
        simp [he] at ha
      · simp [scale]
      · intro a
        simp [scale,p,step,move,start]
    | succ j ih =>
      apply ih.trans
      refine ⟨fun z => (step z.1 (p (j+1) z.2)).val - z.2.val, ?_, ?_, ?_, ?_⟩
      · exact (continuous_subtype_val.comp (cstep.comp (continuous_fst.prodMk
          ((cp (j+1)).comp continuous_snd)))).sub (continuous_subtype_val.comp continuous_snd)
      · rintro ⟨s,a⟩ he
        have hv := congrArg V (sub_eq_zero.mp he)
        have he' := (estimate s (p (j+1) a)).2
        have hle : V (move s (p (j+1) a)) < V a.val := he'.trans_lt (max_lt (high a)
          ((sub_le_self _ (mul_nonneg hq.le (mul_nonneg s.property.1 hh.le))).trans_lt (below j a)))
        exact hle.ne hv
      · intro a
        simp [step,move]
      · intro a
        dsimp only
        rw [show p (j+1+1) a = step 1 (p (j+1) a) from Function.iterate_succ_apply' ..]
  obtain ⟨N,hN⟩ := exists_nat_gt ((l/2)/(q*h))
  have htime := (div_lt_iff₀ (mul_pos hq hh)).mp hN
  have hsmall (a : S) : ‖(p (N+1) a).val‖ < r := by
    by_contra! hge
    have hval := hdbar _ (p (N+1) a).property.1 hge
    have ha : V a.val ≤ l/2 := (start a).property.2
    have hh' := bound (N+1) a
    rcases le_max_iff.mp hh' with hlow | hdown
    · linarith
    · push_cast at hdown
      nlinarith [mul_pos hq hh]
  have hfin := (hom N).trans (inward_displacement (continuous_subtype_val.comp (cp (N+1))) hsmall)
  have hrU : Metric.closedBall (0 : State n) r ⊆ U :=
    (hrsub.trans inter_subset_left).trans (Metric.ball_subset_closedBall.trans (hKb.trans (hbsub.trans inter_subset_left)))
  exact mem_of_superset (degree r hr F (hF.mono hrU) hfin) (image_mono hrU)


theorem brockett_continuous_obstruction_from_degree_principle_proved :
    brockett_continuous_obstruction_from_degree_principle := by
  constructor
  · intro n m deg f k U hU hk hk₀ _ hF h W hW
    let g (x : State n) := (x, k x)
    have hg : ContinuousAt g 0 := continuousAt_id.prodMk
      ((hk 0 (mem_of_mem_nhds hU)).continuousAt hU)
    have hg₀ : g 0 = 0 := Prod.ext rfl hk₀
    have hN : U ∩ g ⁻¹' W ∈ 𝓝 0 := inter_mem hU (hg (hg₀ ▸ hW))
    have cover : (fun x => f x (k x)) '' (U ∩ g ⁻¹' W) ∈ 𝓝 0 := by
      rcases h with h | h
      · exact lyapunov_image deg hN (hF.mono inter_subset_left) h
      · exact stable_image deg hN (hF.mono inter_subset_left) h
    exact mem_of_superset cover fun _ ⟨x,hx,he⟩ => ⟨g x,hx.2,he⟩
  · intro deg
    obtain ⟨_,_,hi,hu⟩ := brockett_integrator_and_unicycle_fail_image_condition_proved
    have aux {f : State 3 → State 2 → State 3} (hf : Continuous (Function.uncurry f))
        (h : ¬ CoversZeroNhdsLocally f) : ¬ HasContinuousStabilizer f := by
      rintro ⟨k,U,hU,hk,hk₀,hs⟩
      apply h
      intro W hW
      let g (x : State 3) := (x,k x)
      have cg : ContinuousOn g U := continuousOn_id.prodMk hk
      have g₀ : g 0 = 0 := Prod.ext rfl hk₀
      have hN : U ∩ g ⁻¹' W ∈ 𝓝 0 := inter_mem hU
        (((cg 0 (mem_of_mem_nhds hU)).continuousAt hU) (g₀ ▸ hW))
      exact mem_of_superset (stable_image deg hN ((hf.comp_continuousOn cg).mono inter_subset_left) hs)
        fun _ ⟨x,hx,he⟩ => ⟨g x,hx.2,he⟩
    exact ⟨aux (by unfold Function.uncurry brockettIntegrator; fun_prop) hi,
      aux (by unfold Function.uncurry unicycleDynamics; fun_prop) hu⟩

end Papers.ClassicalObstructions
