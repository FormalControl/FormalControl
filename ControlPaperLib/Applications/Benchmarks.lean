import ControlPaperLib.CertificateCheckers.MatrixCertificates
import ControlPaperLib.DigitalImplementation.Assumptions
import ControlPaperLib.Foundations.LinearControl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Chemical, electrical, and mechanical control benchmarks -/

set_option autoImplicit false

namespace ControlPaperLib.Applications

open ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open ControlPaperLib.DigitalImplementation Matrix
open scoped BigOperators

/-- Well-mixed, first-order exothermic reactor. Temperatures are absolute. -/
structure ExothermicCSTR where
  dilution : ℝ
  cIn : ℝ
  tIn : ℝ
  preExp : ℝ
  actEnergy : ℝ
  gasConst : ℝ
  heatCoeff : ℝ
  coolCoeff : ℝ
  jacketSat : InputSaturationSpec
  dilution_pos : 0 < dilution
  cIn_pos : 0 < cIn
  tIn_pos : 0 < tIn
  preExp_pos : 0 < preExp
  actEnergy_pos : 0 < actEnergy
  gasConst_pos : 0 < gasConst
  heatCoeff_pos : 0 < heatCoeff
  coolCoeff_pos : 0 < coolCoeff
  jacketMin_pos : 0 < jacketSat.uMin

/-- Material and heat balances in concentration and reactor temperature.
    `Tc` is the applied jacket temperature after actuator saturation. -/
noncomputable def ExothermicCSTR.vectorField (p : ExothermicCSTR) (Tc : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let rate := arrhenius p.preExp p.actEnergy p.gasConst (x 1) * x 0
  ![p.dilution * (p.cIn - x 0) - rate,
    p.dilution * (p.tIn - x 1) + p.heatCoeff * rate - p.coolCoeff * (x 1 - Tc)]

theorem ExothermicCSTR.mass_balance_inward_zero (p : ExothermicCSTR) (Tc : ℝ)
    {x : Fin 2 → ℝ} (hx : x 0 = 0) :
    p.vectorField Tc x 0 = p.dilution * p.cIn ∧ 0 < p.vectorField Tc x 0 := by
  simp [vectorField, hx, mul_pos p.dilution_pos p.cIn_pos]

theorem ExothermicCSTR.rate_upper_bound (p : ExothermicCSTR) {T : ℝ} (hT : 0 < T) :
    arrhenius p.preExp p.actEnergy p.gasConst T < p.preExp :=
  arrhenius_lt_preExp p.preExp_pos p.actEnergy_pos p.gasConst_pos hT

/-- A reduced small-signal droop model. The active-power response has static
    frequency gain `powerGain`; the decoupled reactive-power response has
    static voltage gain `reactiveGain`. Each loop has a first-order lag. -/
structure MicrogridDroopModel where
  freqRate : ℝ
  powerRate : ℝ
  voltageRate : ℝ
  activeDroop : ℝ
  reactiveDroop : ℝ
  powerGain : ℝ
  reactiveGain : ℝ
  freqRate_pos : 0 < freqRate
  powerRate_pos : 0 < powerRate
  voltageRate_pos : 0 < voltageRate
  activeDroop_pos : 0 < activeDroop
  reactiveDroop_pos : 0 < reactiveDroop
  powerGain_pos : 0 < powerGain
  reactiveGain_pos : 0 < reactiveGain

/-- States are frequency deviation, filtered active-power deviation, and voltage deviation. -/
noncomputable def MicrogridDroopModel.A (p : MicrogridDroopModel) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p.freqRate, -p.freqRate * p.activeDroop, 0;
     p.powerRate * p.powerGain, -p.powerRate, 0;
     0, 0, -p.voltageRate * (1 + p.reactiveDroop * p.reactiveGain)]

def MicrogridDroopModel.unit : MicrogridDroopModel :=
  ⟨1, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

def canonicalMicrogridMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, -1, 0; 1, -1, 0; 0, 0, -2]

theorem MicrogridDroopModel.unit_A : MicrogridDroopModel.unit.A =
    ratMatReal canonicalMicrogridMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, unit, canonicalMicrogridMatrix, ratMatReal]

private def diagonalLDLT {n : ℕ} (d : Fin n → ℚ) : RatLDLT n :=
  ⟨diagonal d, 1, d⟩

def canonicalMicrogridCert : RatContinuousLyapunovCert 3 :=
  ⟨canonicalMicrogridMatrix, ⟨1, 1, fun _ => 1⟩, diagonalLDLT ![2, 2, 4]⟩

theorem canonicalMicrogridCert_verify : canonicalMicrogridCert.verify = true := by decide +kernel

/-- Bounds on the dissipation matrix Q, with Q - I and 5I - Q both positive definite. -/
def canonicalMicrogridRayleighCert : RatRayleighCert 3 :=
  ⟨canonicalMicrogridCert.qCert.A, 1, 5, diagonalLDLT ![1, 1, 3], diagonalLDLT ![3, 3, 1]⟩

theorem canonicalMicrogridRayleighCert_verify : canonicalMicrogridRayleighCert.verify = true := by
  decide +kernel

theorem canonicalMicrogrid_exp_decay {a : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolutionIci (fun z => ratMatReal canonicalMicrogridMatrix *ᵥ z) a x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (x t i)^2 ≤ Real.exp (-t) * ∑ i, (a i)^2 := by
  obtain ⟨hs, he, _, _⟩ := canonicalMicrogridCert.sound canonicalMicrogridCert_verify
  have hL : SatisfiesContinuousLyapunov (ratMatReal canonicalMicrogridMatrix)
      canonicalMicrogridCert.pCert.realMatrix canonicalMicrogridCert.qCert.realMatrix :=
    ⟨hs, by simpa only [canonicalMicrogridCert, neg_add, neg_mul, sub_eq_add_neg] using he⟩
  have hP (v : Fin 3 → ℝ) : (1 : ℝ) * ∑ i, (v i)^2 ≤
      v ⬝ᵥ (canonicalMicrogridCert.pCert.realMatrix *ᵥ v) ∧
      v ⬝ᵥ (canonicalMicrogridCert.pCert.realMatrix *ᵥ v) ≤ 1 * ∑ i, (v i)^2 := by
    change _ ≤ v ⬝ᵥ (ratMatReal (1 : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ v) ∧ _
    rw [ratMatReal_one, one_mulVec]
    simp [dotProduct, sq, canonicalMicrogridCert, ← ratMatReal_ldlt]
  have hQ (v : Fin 3 → ℝ) : (1 : ℝ) * ∑ i, (v i)^2 ≤
      v ⬝ᵥ (canonicalMicrogridCert.qCert.realMatrix *ᵥ v) := by
    simpa only [canonicalMicrogridRayleighCert, Rat.cast_one, ratMatReal_ldlt] using
      (canonicalMicrogridRayleighCert.sound canonicalMicrogridRayleighCert_verify v).1
  simpa using continuous_lyapunov_exp_decay hL one_pos one_pos hP hQ hx ht

noncomputable def brockettIntegrator (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![u 0, u 1, x 0 * u 1 - x 1 * u 0]

noncomputable def unicycleKinematics (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![u 0 * Real.cos (x 2), u 0 * Real.sin (x 2), u 1]

theorem brockettIntegrator_equilibrium_zero : brockettIntegrator 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [brockettIntegrator]

theorem unicycleKinematics_equilibrium_zero : unicycleKinematics 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [unicycleKinematics]

theorem brockettIntegrator_rank_drop_at_zero (u : Fin 2 → ℝ) :
    brockettIntegrator 0 u 2 = 0 := by simp [brockettIntegrator]

theorem unicycleKinematics_lateral_zero_at_zero {x : Fin 3 → ℝ} (hx : x 2 = 0)
    (u : Fin 2 → ℝ) : unicycleKinematics x u 1 = 0 := by simp [unicycleKinematics, hx]

/-- Exact zero-order-hold discretization in position and velocity, with full-state output. -/
noncomputable def doubleIntegratorDiscrete (h : ℝ) : LTISystem 2 1 2 where
  A := !![1, h; 0, 1]
  B := !![h^2 / 2; h]
  C := 1
  D := 0

theorem doubleIntegratorDiscrete_controllabilityGramian_posDef {h : ℝ} (hh : h ≠ 0) :
    (controllabilityGramian (doubleIntegratorDiscrete h).A (doubleIntegratorDiscrete h).B 2).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      controllabilityGramian_transpose (doubleIntegratorDiscrete h).A (doubleIntegratorDiscrete h).B 2
  · simp only [star_trivial]
    apply (controllabilityGramian_posDef_iff_no_unobservable_dual _ _ 2).mp
    intro v hv
    by_contra! hall
    have h₀ := congrFun (hall 0 (by decide)) 0
    have h₁ := congrFun (hall 1 (by decide)) 0
    simp [doubleIntegratorDiscrete, mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
    have hdiff : h^2 * v 0 = 0 := by linarith only [h₀, h₁]
    have hv₀ := (mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero _ hh)
    have hv₁ : v 1 = 0 := by simpa [hv₀, hh] using h₀
    apply hv
    funext i
    fin_cases i <;> assumption

/-- Incremental boost converter with winding loss and a resistive load.
    The closed switch isolates the inductor from the capacitor. -/
def boostConverterModeMatrix (closed : Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  if closed then !![-1, 0; 0, -2] else !![-1, -1; 2, -2]

def boostConverterModeCert (closed : Bool) : RatContinuousLyapunovCert 2 :=
  ⟨boostConverterModeMatrix closed,
    diagonalLDLT (if closed then ![1, 1] else ![2, 1]),
    diagonalLDLT (if closed then ![2, 4] else ![4, 4])⟩

theorem boostConverterModeCert_verify (closed : Bool) :
    (boostConverterModeCert closed).verify = true := by cases closed <;> decide +kernel

/-- The strict continuous-time Lyapunov characterization of a Hurwitz matrix. -/
theorem boostConverterModeMatrix_hurwitz (closed : Bool) :
    let A := ratMatReal (boostConverterModeMatrix closed)
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, Pᵀ = P ∧ P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  let c := boostConverterModeCert closed
  have hv : c.verify = true := boostConverterModeCert_verify closed
  obtain ⟨hs, he, _, _⟩ := c.sound hv
  obtain ⟨⟨hp, hq⟩, _⟩ := (by simpa only [RatContinuousLyapunovCert.verify, Bool.and_eq_true]
    using hv)
  refine ⟨c.pCert.realMatrix, hs, c.pCert.realMatrix_posDef hp, ?_⟩
  change (-( (ratMatReal c.A)ᵀ * c.pCert.realMatrix + c.pCert.realMatrix * ratMatReal c.A)).PosDef
  rw [neg_add, ← neg_mul, ← sub_eq_add_neg, he]
  exact c.qCert.realMatrix_posDef hq

end ControlPaperLib.Applications
