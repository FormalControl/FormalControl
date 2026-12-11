import Papers.CertifiedEngineering.Statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option autoImplicit false

namespace Papers.CertifiedEngineering

open ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open ControlPaperLib.DigitalImplementation
open Set Filter
open scoped Matrix BigOperators Topology

private theorem box_invariant {B : RatBox 2} {f : Plane → Plane}
    (inward : ∀ z, B.mem z → ∀ i,
      (z i = ((B i).lo : ℝ) → 0 < f z i) ∧ (z i = ((B i).hi : ℝ) → f z i < 0))
    {a : Plane} {x : ℝ → Plane} (ha : B.mem a) (hx : IsForwardSolutionIci f a x)
    {T : ℝ} (hT : 0 ≤ T) : B.mem (x T) := by
  let S := x ⁻¹' {z | B.mem z}
  have closedBox : IsClosed {z | B.mem z} := by
    change IsClosed {z : Plane | ∀ i, z i ∈ Icc ((B i).lo : ℝ) ((B i).hi : ℝ)}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (hx.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc closedBox
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ S by
    change B.mem (x 0)
    rwa [hx.1]) ?_ (right_mem_Icc.mpr hT)
  rintro t ⟨hbox, ht, _⟩
  change ∀ᶠ u in 𝓝[>] t, ∀ i, (B i).mem (x u i)
  apply eventually_all.mpr
  intro i
  have sub : Ioi t ⊆ Ici (0 : ℝ) := fun _ hu => ht.trans hu.le
  have hd := (hasDerivWithinAt_pi.mp (hx.2 t ht) i).mono sub
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
  have hl : ∀ᶠ u in 𝓝[>] t, ((B i).lo : ℝ) ≤ x u i := by
    rcases (hbox i).1.lt_or_eq with h | h
    · exact (hd.continuousWithinAt.tendsto.eventually_const_lt h).mono fun _ => le_of_lt
    · filter_upwards [hs.eventually_const_lt ((inward _ hbox i).1 h.symm), self_mem_nhdsWithin]
        with u hu htu
      exact h ▸ (slope_pos_iff_of_le (show t < u from htu).le).mp hu |>.le
  have hu : ∀ᶠ u in 𝓝[>] t, x u i ≤ ((B i).hi : ℝ) := by
    rcases (hbox i).2.lt_or_eq with h | h
    · exact (hd.continuousWithinAt.tendsto.eventually_lt_const h).mono fun _ => le_of_lt
    · filter_upwards [hs.eventually_lt_const ((inward _ hbox i).2 h), self_mem_nhdsWithin]
        with u hu htu
      exact ((slope_neg_iff_of_le (show t < u from htu).le).mp hu).le.trans h.le
  exact hl.and hu

theorem cstr_box_invariance_of_certificate_proved : cstr_box_invariance_of_certificate := by
  intro p B K J Tc tSafe _ hT hsafe _ hj hrate hcheck
  simp only [cstrFaceCheck, Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨hml, hmu⟩, htl⟩, htu⟩ := hcheck
  suffices inward : ∀ z : Plane, B.mem z → ∀ i : Fin 2,
      (z i = ((B i).lo : ℝ) → 0 < cstrField p Tc z i) ∧
      (z i = ((B i).hi : ℝ) → cstrField p Tc z i < 0) by
    refine ⟨inward, ?_⟩
    intro a x ha hx t ht
    have hm := box_invariant inward ha hx ht
    exact ⟨hm, (hm 1).2, (hm 1).2.trans hsafe⟩
  intro z hz i
  have hm := (arrhenius_monoOn_T (Rat.cast_pos.mpr p.A_pos) (Rat.cast_pos.mpr p.Ea_pos)
    (Rat.cast_pos.mpr p.R_pos)).monotoneOn
  have hlow : 0 < ((B 1).lo : ℝ) := Rat.cast_pos.mpr hT
  have htemp := hlow.trans_le (hz 1).1
  have hk : K.mem (arrhenius p.A p.Ea p.R (z 1)) :=
    ⟨hrate.1.trans (hm hlow htemp (hz 1).1),
     (hm htemp (htemp.trans_le (hz 1).2) (hz 1).2).trans hrate.2⟩
  have mass (q : ℚ) (hq : z 0 = (q : ℝ)) :=
    let hcq : (RatInterval.point q).mem (z 0) := hq ▸ RatInterval.mem_point q
    RatInterval.mem_sub (RatInterval.mem_scale p.dilution
      (RatInterval.mem_sub (RatInterval.mem_point p.cIn) hcq)) (RatInterval.mem_mul hk hcq)
  have heat := RatInterval.mem_scale p.heatCoeff (RatInterval.mem_mul hk (hz 0))
  have thermal (q : ℚ) (hq : z 1 = (q : ℝ)) :=
    let htq : (RatInterval.point q).mem (z 1) := hq ▸ RatInterval.mem_point q
    RatInterval.mem_sub (RatInterval.mem_add (RatInterval.mem_scale p.dilution
      (RatInterval.mem_sub (RatInterval.mem_point p.tIn) htq)) heat)
      (RatInterval.mem_scale p.coolCoeff (RatInterval.mem_sub htq hj))
  fin_cases i
  · exact ⟨fun h => RatInterval.pos_sound hml (mass _ h),
      fun h => RatInterval.neg_strict_sound hmu (mass _ h)⟩
  · exact ⟨fun h => RatInterval.pos_sound htl (thermal _ h),
      fun h => RatInterval.neg_strict_sound htu (thermal _ h)⟩

attribute [local semireducible] Rat.add Rat.mul Rat.inv

theorem cstr_thermal_runaway_certified_safety_proved : cstr_thermal_runaway_certified_safety := by
  have hj : IsWithinSaturation cstrExample.jacketSat 290 := by
    norm_num [IsWithinSaturation, cstrExample]
  have hr : cstrRateBounds cstrExample cstrExampleBox cstrExampleRate := by
    constructor
    · simpa [cstrExampleRate] using (arrhenius_pos (Ea := (cstrExample.Ea : ℝ))
        (R := (cstrExample.R : ℝ)) (T := ((cstrExampleBox 1).lo : ℝ))
        (Rat.cast_pos.mpr cstrExample.A_pos)).le
    · exact (arrhenius_lt_preExp (Rat.cast_pos.mpr cstrExample.A_pos)
        (Rat.cast_pos.mpr cstrExample.Ea_pos) (Rat.cast_pos.mpr cstrExample.R_pos)
        (show 0 < ((cstrExampleBox 1).hi : ℝ) by norm_num [cstrExampleBox])).le
  have hc : cstrFaceCheck cstrExample cstrExampleBox cstrExampleRate (.point 290) = true := by decide
  refine ⟨cstr_box_invariance_of_certificate_proved, hj, hr, hc, ?_⟩
  apply cstr_box_invariance_of_certificate_proved cstrExample cstrExampleBox cstrExampleRate
    (.point 290) 290 360 _ _ _ hj _ hr hc
  all_goals norm_num [cstrExampleBox, RatInterval.point, RatInterval.mem]

private theorem q_entry (i j : Fin 3) : qCert.realMatrix i j = if i = j then 2 else 0 := by
  change (((2 : ℕ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) i j : ℝ) = _
  rw [Matrix.smul_apply, Matrix.one_apply]
  split <;> norm_num

private theorem microgrid_identity :
    qCert.realMatrix = -(microgridMatrixᵀ * pCert.realMatrix + pCert.realMatrix * microgridMatrix) := by
  ext i j
  rw [q_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [pCert, RatLDLT.realMatrix, microgridMatrix, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.one_apply]

private theorem microgrid_energy_bounds (v : Fin 3 → ℝ) :
    (∑ i, v i ^ 2) / 4 ≤ v ⬝ᵥ (pCert.realMatrix *ᵥ v) ∧
    v ⬝ᵥ (pCert.realMatrix *ᵥ v) ≤ 11 * ∑ i, v i ^ 2 := by
  norm_num [pCert, RatLDLT.realMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  constructor
  · nlinarith only [sq_nonneg (27 * v 0 - 4 * v 1 + 12 * v 2),
      sq_nonneg (173 * v 1 - 60 * v 2), sq_nonneg (v 2)]
  · nlinarith only [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 2),
      sq_nonneg (v 1 + v 2), sq_nonneg (v 1), sq_nonneg (v 2)]

private theorem microgrid_dissipation (v : Fin 3 → ℝ) :
    v ⬝ᵥ (qCert.realMatrix *ᵥ v) = 2 * ∑ i, v i ^ 2 := by
  norm_num [q_entry, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
  ring

private theorem exp_linear_deriv (k t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * k) t := by
  simpa using ((hasDerivAt_id t).const_mul k).exp

theorem microgrid_droop_lmi_certified_stability_proved : microgrid_droop_lmi_certified_stability := by
  refine ⟨pCert, qCert, 44, 2/11, rfl, rfl, ?_, ?_, microgrid_identity, rfl, rfl,
    by norm_num, by norm_num, ?_⟩
  · decide
  · decide
  intro a x hx t ht
  let k : ℝ := 2/11
  let energy (s : ℝ) := x s ⬝ᵥ (pCert.realMatrix *ᵥ x s)
  let weighted (s : ℝ) := Real.exp (k * s) * energy s
  have hcont : ContinuousOn weighted (Ici 0) := by
    have hcoord (i : Fin 3) : ContinuousOn (fun s => x s i) (Ici 0) :=
      (continuous_apply i).comp_continuousOn hx.continuousOn
    dsimp [weighted, energy, dotProduct, Matrix.mulVec]
    fun_prop
  have hder (s : ℝ) (hs : s ∈ interior (Ici (0 : ℝ))) :
      HasDerivAt weighted (Real.exp (k * s) * (k * energy s - 2 * ∑ i, x s i ^ 2)) s := by
    rw [interior_Ici] at hs
    have hdx := (isGlobalForwardSolution_iff_ici.mpr hx).2 s hs
    have henergy := RatLDLT.lyapunov_hasDerivAt _ _ _ microgrid_identity x s (hasDerivAt_pi.mp hdx)
    rw [microgrid_dissipation] at henergy
    convert (exp_linear_deriv k s).mul henergy using 1
    dsimp [energy, weighted]
    ring
  have hanti : AntitoneOn weighted (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hcont
      (fun s hs => (hder s hs).hasDerivWithinAt) (fun s _ => by
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        dsimp [k, energy]
        linarith only [(microgrid_energy_bounds (x s)).2])
  have hwt := hanti (show 0 ∈ Ici (0 : ℝ) from le_refl (0 : ℝ)) ht ht
  change Real.exp (k * t) * energy t ≤ Real.exp (k * 0) * energy 0 at hwt
  simp only [mul_zero, Real.exp_zero, one_mul] at hwt
  have hdec : energy t ≤ Real.exp (-(k * t)) * energy 0 := by
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [hwt])
  have hupper : energy 0 ≤ 11 * ∑ i, a i ^ 2 := by
    simpa only [energy, hx.1] using (microgrid_energy_bounds (x 0)).2
  have hscaled := mul_le_mul_of_nonneg_left hupper (Real.exp_pos (-(k * t))).le
  have hlower := (microgrid_energy_bounds (x t)).1
  change (∑ i, x t i ^ 2) / 4 ≤ energy t at hlower
  norm_num only [Rat.cast_ofNat, Rat.cast_div]
  change (∑ i, x t i ^ 2) ≤ 44 * Real.exp (-k * t) * ∑ i, a i ^ 2
  rw [neg_mul]
  linarith only [hlower, hdec, hscaled]

private theorem normal_certificate (p : Plane) :
    normalCert.eval p = barrierNormal p ⬝ᵥ barrierNormal p ∧
    (p ≠ obstacleCenter → 0 < normalCert.eval p) := by
  constructor
  · norm_num [normalCert, RatSOSCert.eval, barrierNormal, dotProduct, Fin.sum_univ_two]
    ring
  · intro h
    have hdiff : p 0 ≠ obstacleCenter 0 ∨ p 1 ≠ obstacleCenter 1 := by
      by_contra! heq
      apply h
      funext i
      fin_cases i <;> tauto
    norm_num only [normalCert, RatSOSCert.eval, Fin.sum_univ_two, Rat.cast_ofNat]
    rcases hdiff with h0 | h1
    · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h0), sq_nonneg (p 1 - obstacleCenter 1)]
    · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h1), sq_nonneg (p 0 - obstacleCenter 0)]

private theorem filter_projection (u p : Plane) (hp : p ≠ obstacleCenter) :
    barrierMargin p (safetyFilter u p) = max 0 (barrierMargin p u) ∧
    0 ≤ barrierMargin p (safetyFilter u p) ∧
    ∀ v : Plane, 0 ≤ barrierMargin p v →
      (∑ i, (safetyFilter u p i - u i)^2) ≤ ∑ i, (v i - u i)^2 := by
  by_cases h : 0 ≤ barrierMargin p u
  · rw [show safetyFilter u p = u by simp [safetyFilter, h], max_eq_right h]
    refine ⟨rfl, h, fun v _ => ?_⟩
    simpa using Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (v i - u i))
  let n := barrierNormal p
  let c := -(barrierMargin p u / normalCert.eval p)
  have hd := (normal_certificate p).2 hp
  have hc : 0 ≤ c := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hd.le)
  have hmul : c * normalCert.eval p = -barrierMargin p u := by
    dsimp [c]
    rw [neg_mul, div_mul_cancel₀ _ hd.ne']
  rw [(normal_certificate p).1] at hmul
  change c * (n ⬝ᵥ n) = -barrierMargin p u at hmul
  have hw (i : Fin 2) : safetyFilter u p i = u i + c * n i := by
    simp [safetyFilter, h, c, n, sub_eq_add_neg]
  have hz : barrierMargin p (safetyFilter u p) = 0 := by
    change n ⬝ᵥ safetyFilter u p + _ = 0
    change c * (n ⬝ᵥ n) = -(n ⬝ᵥ u + _) at hmul
    simp only [dotProduct, Fin.sum_univ_two, hw] at hmul ⊢
    linarith only [hmul]
  refine ⟨by rw [hz, max_eq_left (le_of_not_ge h)], hz.ge, ?_⟩
  intro v hv
  have hh : 0 ≤ n 0 * (v 0 - safetyFilter u p 0) + n 1 * (v 1 - safetyFilter u p 1) := by
    change 0 ≤ n ⬝ᵥ v + _ at hv
    change n ⬝ᵥ safetyFilter u p + _ = 0 at hz
    simp only [dotProduct, Fin.sum_univ_two] at hv hz
    linarith only [hv, hz]
  have hcross := mul_nonneg hc hh
  have hs0 := sq_nonneg (v 0 - safetyFilter u p 0)
  have hs1 := sq_nonneg (v 1 - safetyFilter u p 1)
  simp only [Fin.sum_univ_two, hw] at hcross hs0 hs1 ⊢
  linarith only [hcross, hs0, hs1]

private theorem barrier_deriv {p : ℝ → Plane} {v : Plane} {s : ℝ}
    (hp : HasDerivWithinAt p v (Ici 0) s) :
    HasDerivWithinAt (fun t => barrier (p t)) (barrierNormal (p s) ⬝ᵥ v) (Ici 0) s := by
  have h (i : Fin 2) := ((hasDerivWithinAt_pi.mp hp i).sub_const (obstacleCenter i)).pow 2
  convert ((h 0).add (h 1)).sub_const ((safeRadius : ℝ)^2) using 1
  · rfl
  · simp [barrierNormal, dotProduct, Fin.sum_univ_two]

private theorem filter_invariant (nominal : Plane → Plane) (a : Plane) (p : ℝ → Plane)
    (ha : 0 ≤ barrier a) (hp : IsForwardSolutionIci (fun z => safetyFilter (nominal z) z) a p)
    (T : ℝ) (hT : 0 ≤ T) : 0 ≤ barrier (p T) := by
  let W (s : ℝ) := Real.exp (2 * s) * barrier (p s)
  let v (s : ℝ) := safetyFilter (nominal (p s)) (p s)
  have dW (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt W (Real.exp (2 * s) * barrierMargin (p s) (v s)) (Ici 0) s := by
    convert (exp_linear_deriv 2 s).hasDerivWithinAt.mul (barrier_deriv (hp.2 s hs)) using 1
    dsimp [barrierMargin, barrierGain, v]
    push_cast
    ring
  let S := (fun s => barrier (p s)) ⁻¹' Ici 0
  have hb : ContinuousOn (fun s => barrier (p s)) (Ici 0) :=
    fun s hs => (barrier_deriv (hp.2 s hs)).continuousWithinAt
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (hb.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ S by
    change 0 ≤ barrier (p 0)
    rwa [hp.1]) ?_ (right_mem_Icc.mpr hT)
  rintro t ⟨hbar, ht, _⟩
  have hne : p t ≠ obstacleCenter := by
    intro heq
    change 0 ≤ barrier (p t) at hbar
    norm_num [heq, barrier, safeRadius] at hbar
  have sub : Ioi t ⊆ Ici (0 : ℝ) := fun _ hs => ht.trans hs.le
  have hav : {s | p s ≠ obstacleCenter} ∈ 𝓝[>] t :=
    ((hp.continuousOn t ht).mono sub).tendsto (isOpen_ne.mem_nhds hne)
  obtain ⟨b, htb, hab⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hav
  apply mem_of_superset (Ioo_mem_nhdsGT htb)
  intro y hy
  have hsub : Icc t y ⊆ Ici 0 := fun _ hs => ht.trans hs.1
  have hmono : MonotoneOn W (Icc t y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t y)
      (fun s hs => ((dW s (hsub hs)).mono hsub).continuousWithinAt)
      (fun s hs => (dW s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
    intro s hs
    rw [interior_Icc] at hs
    exact mul_nonneg (Real.exp_pos _).le
      (filter_projection _ _ (hab ⟨hs.1, hs.2.trans hy.2⟩)).2.1
  have hle := hmono (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1.le
  have hpos : 0 ≤ W y := (mul_nonneg (Real.exp_pos _).le hbar).trans hle
  exact nonneg_of_mul_nonneg_right hpos (Real.exp_pos _)

theorem robot_obstacle_safety_filter_certified_proved : robot_obstacle_safety_filter_certified := by
  refine ⟨by norm_num [safeRadius], by norm_num [barrierGain], by decide, normal_certificate,
    fun u p => ⟨fun h => by simp [safetyFilter, h], filter_projection u p⟩, filter_invariant⟩

end Papers.CertifiedEngineering
