import Papers.RobustTubeMPC.Statement
import ControlPaperLib.CertificateCheckers.MatrixCertificates
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Papers.RobustTubeMPC

open Set Filter ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open scoped Matrix BigOperators Topology

variable {n m N : ℕ} {d : TubeData n m}

private theorem shifted_feasible (hd : TubeHypotheses d)
    {p : NominalPlan n m (N + 1)} (hp : IsFeasibleNominalPlan d p) :
    IsFeasibleNominalPlan d (shiftedPlan d p) := by
  obtain ⟨hv, hf⟩ := hd.2.2 _ hp.2
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simpa only [shiftedPlan, Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last,
        and_true] using And.intro (hd.2.1 hp.2) hv
    | cast j =>
      simpa only [shiftedPlan, Fin.lastCases_castSucc, Fin.succ_castSucc] using hp.1 j.succ
  · simpa only [shiftedPlan, Fin.lastCases_last] using hf

private theorem shifted_start (d : TubeData n m) (p : NominalPlan n m (N + 1)) :
    (shiftedPlan d p).z 0 = p.z 1 := by
  change (shiftedPlan d p).z (0 : Fin (N + 1)).castSucc = _
  simp only [shiftedPlan, Fin.lastCases_castSucc, Fin.succ_zero_eq_one]

private theorem successor_error (hd : TubeHypotheses d) {p : NominalPlan n m (N + 1)}
    (hp : IsFeasibleNominalPlan d p) {x : Vec n} (he : x - p.z 0 ∈ d.Z) :
    ∀ w ∈ d.Wset, (nominal d x (applied d x p) + w) - p.z 1 ∈ d.Z := by
  intro w hw
  have hfirst : p.z 1 = nominal d (p.z 0) (p.v 0) := by
    simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one] using (hp.1 0).2.2
  rw [hfirst, show nominal d x (applied d x p) + w - nominal d (p.z 0) (p.v 0) =
      (d.A + d.B * d.K) *ᵥ (x - p.z 0) + w by
    rw [nominal, applied, nominal, Matrix.mulVec_add, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_sub d.A]
    abel]
  exact hd.1 _ he _ hw

theorem tubeMPC_recursive_feasibility_and_constraint_satisfaction_proved :
    tubeMPC_recursive_feasibility_and_constraint_satisfaction := by
  intro n m N d hd p₀ x₀ hp₀ he₀
  refine ⟨⟨shifted_feasible hd hp₀, successor_error hd hp₀ he₀⟩, ?_⟩
  intro w hw
  let p : ℕ → NominalPlan n m (N + 1) := Nat.rec p₀ (fun _ => shiftedPlan d)
  let x := discreteFlow (fun x q w => nominal d x (applied d x q) + w) x₀ p w
  let u := fun k => applied d (x k) (p k)
  have inv (k) : IsFeasibleNominalPlan d (p k) ∧ x k - (p k).z 0 ∈ d.Z := by
    induction k with
    | zero => exact ⟨hp₀, he₀⟩
    | succ k ih =>
      refine ⟨shifted_feasible hd ih.1, ?_⟩
      change x (k + 1) - (shiftedPlan d (p k)).z 0 ∈ d.Z
      rw [shifted_start]
      exact successor_error hd ih.1 ih.2 _ (hw k)
  refine ⟨p, x, u, rfl, rfl, fun k => ?_⟩
  obtain ⟨hp, he⟩ := inv k
  obtain ⟨hz, hv, _⟩ := hp.1 0
  refine ⟨⟨hp, he, rfl, rfl⟩, ?_, image_add_mem_of_linear_pontryaginDiff _ hv he⟩
  simpa only [Fin.castSucc_zero, add_sub_cancel] using add_mem_of_mem_pontryaginDiff hz he

private theorem shifted_cost {ℓ : Vec n → Vec m → ℝ} {Vf : Vec n → ℝ}
    (hf : ∀ z ∈ d.Xf, 0 ≤ Vf z ∧ Vf (nominal d z (d.κf z)) - Vf z ≤ -ℓ z (d.κf z))
    {p : NominalPlan n m (N + 1)} (hp : IsFeasibleNominalPlan d p) :
    planCost ℓ Vf (shiftedPlan d p) ≤ planCost ℓ Vf p - ℓ (p.z 0) (p.v 0) := by
  -- The common N stages cancel, leaving the first move and the terminal step.
  unfold planCost
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => ℓ (p.z i.castSucc) (p.v i))]
  simp only [shiftedPlan, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]
  linarith only [(hf _ hp.2).2]

theorem tubeMPC_nominal_lyapunov_descent_and_ultimate_bound_proved :
    tubeMPC_nominal_lyapunov_descent_and_ultimate_bound := by
  intro n m N d ℓ Vf c₁ _ hc hℓ hf p x w u hstep J hupdate
  have feasible (k) := (hstep k).2.1
  have hJ (k) : 0 ≤ J (p k) := by
    refine add_nonneg (Finset.sum_nonneg ?_) (hf _ (feasible k).2).1
    intro i _
    obtain ⟨hz, hv, _⟩ := (feasible k).1 i
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hℓ _ hz _ hv)
  have descent (k) : J (p (k + 1)) - J (p k) ≤ -ℓ ((p k).z 0) ((p k).v 0) ∧
      -ℓ ((p k).z 0) ((p k).v 0) ≤ -(c₁ * ‖(p k).z 0‖ ^ 2) := by
    obtain ⟨hz, hv, _⟩ := (feasible k).1 0
    refine ⟨?_, neg_le_neg (hℓ _ hz _ hv)⟩
    have h := (hupdate k).trans (shifted_cost hf (feasible k))
    linarith only [h]
  have bound (t : ℕ) : ∑ k ∈ Finset.range t, c₁ * ‖(p k).z 0‖ ^ 2 ≤ J (p 0) := by
    calc
      _ ≤ ∑ k ∈ Finset.range t, (J (p k) - J (p (k + 1))) := by
        apply Finset.sum_le_sum
        intro k _
        linarith only [(descent k).1.trans (descent k).2]
      _ = J (p 0) - J (p t) := Finset.sum_range_sub' (fun k => J (p k)) t
      _ ≤ J (p 0) := sub_le_self _ (hJ t)
  have hs := summable_of_sum_range_le (fun k => mul_nonneg hc.le (sq_nonneg _)) bound
  have hsq : Tendsto (fun k => ‖(p k).z 0‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ hc.ne', zero_div] using hs.tendsto_atTop_zero.div_const c₁
  have hnorm : Tendsto (fun k => ‖(p k).z 0‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  refine ⟨descent, hs, hs.tsum_le_of_sum_range_le bound,
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm, ?_⟩
  intro rZ hZ ε hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hnorm.eventually (gt_mem_nhds hε))
  refine ⟨k₀, fun k hk => ?_⟩
  have he := hZ (hstep k).2.2.1
  rw [Metric.mem_closedBall, dist_zero_right] at he
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he (hk₀ k hk).le)

theorem nominal_mpc_constraint_violation_without_tightening_proved :
    nominal_mpc_constraint_violation_without_tightening := by
  intro wBar hw Xset singletonError f z x
  have hz (k) : z k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change z k + 0 + 0 = 1
      rw [ih, add_zero, add_zero]
  have hx : x 1 = 1 + wBar := by
    change (1 : ℝ) + 0 + wBar = _
    rw [add_zero]
  refine ⟨?_, rfl, fun k => ?_, hx, ?_⟩
  · ext y
    simp [pontryaginDiff, singletonError]
  · rw [hz]
    norm_num [Xset]
  · rw [hx, abs_of_pos (by linarith : 0 < 1 + wBar)]
    exact lt_add_of_pos_right _ hw

private theorem energy_eq (e : Vec 2) :
    energy e = e 0 ^ 2 + e 1 ^ 2 + 5 / 2 * (2 * e 0 + e 1) ^ 2 := by
  norm_num [energy, RatLDLT.realMatrix, doubleIntegratorCert, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

private theorem closed_loop :
    doubleIntegrator.A + doubleIntegrator.B * doubleIntegrator.K = !![1/2, 1/4; -1, -1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [doubleIntegrator, Matrix.mul_apply]

private theorem energy_contraction (e : Vec 2) :
    energy ((doubleIntegrator.A + doubleIntegrator.B * doubleIntegrator.K) *ᵥ e) ≤
      (1 / 2 : ℝ) ^ 2 * energy e := by
  rw [closed_loop, energy_eq, energy_eq]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith only [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (2 * e 0 + e 1)]

private theorem error_coord {e : Vec 2} (he : e ∈ doubleIntegrator.Z) (i : Fin 2) :
    |e i| ≤ 1 := by
  change energy e ≤ 1 at he
  rw [energy_eq] at he
  have hs : e 0 ^ 2 + e 1 ^ 2 ≤ 1 :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) (sq_nonneg _))).trans he
  apply (sq_le_one_iff_abs_le_one _).mp
  fin_cases i
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs

private theorem tight_state {z : Vec 2} (hz : ∀ i, |z i| ≤ 1) : z ∈ Xtight doubleIntegrator := by
  intro e he i
  exact (abs_add_le (z i) (e i)).trans ((add_le_add (hz i) (error_coord he i)).trans (by norm_num))

private theorem tight_input {v : Vec 1} (hv : |v 0| ≤ 1) : v ∈ Utight doubleIntegrator := by
  rintro _ ⟨e, he, rfl⟩ i
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (error_coord he 0)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (error_coord he 1)
  fin_cases i
  norm_num [doubleIntegrator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_le]
  constructor <;> linarith

private theorem initial_feasible : IsFeasibleNominalPlan doubleIntegrator initialPlan := by
  constructor
  · intro i
    fin_cases i
    refine ⟨tight_state ?_, tight_input ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [initialPlan]
    · norm_num [initialPlan]
    · funext j
      fin_cases j <;> norm_num [initialPlan, nominal, doubleIntegrator, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  · norm_num [initialPlan, doubleIntegrator, Fin.last]

section

attribute [local semireducible] Rat.add Rat.mul Rat.inv

theorem tubeMPC_rational_certified_double_integrator_proved :
    tubeMPC_rational_certified_double_integrator := by
  dsimp only [tubeMPC_rational_certified_double_integrator]
  have hcert : doubleIntegratorCert.verify = true := by decide
  have hP := doubleIntegratorCert.realMatrix_posDef hcert
  have hz : (0 : Vec 2) ∈ Xtight doubleIntegrator := tight_state (by simp)
  have hv : (0 : Vec 1) ∈ Utight doubleIntegrator := tight_input (by simp)
  refine ⟨hcert, hP, ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    ⟨?_, ?_, ?_⟩, hz, hv, initial_feasible, ?_⟩
  · rw [closed_loop]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro e
    simpa using energy_contraction e
  · exact quadratic_ellipsoid_rpi hP.posSemidef (η := 1) (r := 1) (wBound := 1 / 16)
      (by norm_num) energy_contraction (by norm_num)
  · exact singleton_subset_iff.mpr hz
  · intro z hz'
    change z = 0 at hz'
    subst z
    exact ⟨hv, by simp [doubleIntegrator, nominal]⟩
  · change energy (![1/4, -1/4] - initialPlan.z 0) ≤ 1
    norm_num [energy_eq, initialPlan]

end

end Papers.RobustTubeMPC
