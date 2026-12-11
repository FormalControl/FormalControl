import ControlPaperLib.Foundations.Dynamics
import ControlPaperLib.CertificateCheckers.Core
import ControlPaperLib.DigitalImplementation.Assumptions
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Papers.CertifiedEngineering

open ControlPaperLib.Foundations ControlPaperLib.CertificateCheckers
open ControlPaperLib.DigitalImplementation
open scoped Matrix BigOperators

abbrev Plane := Fin 2 → ℝ

/-- Rational coefficients for the material and sensible heat balances. -/
structure CSTRParams where
  dilution : ℚ
  cIn : ℚ
  tIn : ℚ
  A : ℚ
  Ea : ℚ
  R : ℚ
  heatCoeff : ℚ
  coolCoeff : ℚ
  jacketSat : InputSaturationSpec
  dilution_pos : 0 < dilution
  cIn_pos : 0 < cIn
  tIn_pos : 0 < tIn
  A_pos : 0 < A
  Ea_pos : 0 < Ea
  R_pos : 0 < R
  heatCoeff_pos : 0 < heatCoeff
  coolCoeff_pos : 0 < coolCoeff
  jacketMin_pos : 0 < jacketSat.uMin

noncomputable def cstrField (p : CSTRParams) (Tc : ℝ) (x : Plane) : Plane :=
  let rate := ControlPaperLib.Foundations.arrhenius p.A p.Ea p.R (x 1) * x 0
  ![p.dilution * ((p.cIn : ℝ) - x 0) - rate,
    p.dilution * ((p.tIn : ℝ) - x 1) + p.heatCoeff * rate - p.coolCoeff * (x 1 - Tc)]

/-- Enclose the appropriate balance with its boundary coordinate held fixed.
    K encloses the rate constant and J encloses the applied jacket temperature. -/
def cstrFaceCheck (p : CSTRParams) (B : RatBox 2) (K J : RatInterval) : Bool :=
  let feed (c : RatInterval) := RatInterval.scale p.dilution ((RatInterval.point p.cIn).sub c)
  let mass (c : RatInterval) := (feed c).sub (K.mul c)
  let heat := RatInterval.scale p.heatCoeff (K.mul (B 0))
  let thermal (T : RatInterval) :=
    ((RatInterval.scale p.dilution ((RatInterval.point p.tIn).sub T)).add heat).sub
      (RatInterval.scale p.coolCoeff (T.sub J))
  (mass (.point (B 0).lo)).pos && (mass (.point (B 0).hi)).neg_strict &&
    (thermal (.point (B 1).lo)).pos && (thermal (.point (B 1).hi)).neg_strict

/-- Separate the endpoint estimates from the rational operations. Monotonicity
    of the Arrhenius law extends the estimates over the whole temperature interval. -/
def cstrRateBounds (p : CSTRParams) (B : RatBox 2) (K : RatInterval) : Prop :=
  (K.lo : ℝ) ≤ arrhenius p.A p.Ea p.R (B 1).lo ∧
    arrhenius p.A p.Ea p.R (B 1).hi ≤ (K.hi : ℝ)

def cstrBoxSafety (p : CSTRParams) (Tc : ℝ) (B : RatBox 2) (tSafe : ℝ) : Prop :=
  (∀ x : Plane, B.mem x → ∀ i : Fin 2,
    (x i = ((B i).lo : ℝ) → 0 < cstrField p Tc x i) ∧
    (x i = ((B i).hi : ℝ) → cstrField p Tc x i < 0)) ∧
  ∀ (x₀ : Plane) (x : ℝ → Plane), B.mem x₀ → IsForwardSolutionIci (cstrField p Tc) x₀ x →
    ∀ t ≥ 0, B.mem (x t) ∧ x t 1 ≤ ((B 1).hi : ℝ) ∧ x t 1 ≤ tSafe

def cstr_box_invariance_of_certificate : Prop :=
  ∀ (p : CSTRParams) (B : RatBox 2) (K J : RatInterval) (Tc tSafe : ℝ),
    0 < (B 0).lo → 0 < (B 1).lo → ((B 1).hi : ℝ) ≤ tSafe →
    IsWithinSaturation p.jacketSat Tc → J.mem Tc → cstrRateBounds p B K →
    cstrFaceCheck p B K J = true → cstrBoxSafety p Tc B tSafe

/-- Time in minutes, concentration in mol/L, temperature in kelvin, and
    activation energy in J/mol. The nominal jacket setpoint is 290 K. -/
noncomputable def cstrExample : CSTRParams where
  dilution := 1/10
  cIn := 4/5
  tIn := 330
  A := 1/2
  Ea := 8000
  R := 8314/1000
  heatCoeff := 24
  coolCoeff := 1/5
  jacketSat := ⟨285, 295, by norm_num⟩
  dilution_pos := by norm_num
  cIn_pos := by norm_num
  tIn_pos := by norm_num
  A_pos := by norm_num
  Ea_pos := by norm_num
  R_pos := by norm_num
  heatCoeff_pos := by norm_num
  coolCoeff_pos := by norm_num
  jacketMin_pos := by norm_num

def cstrExampleBox : RatBox 2 :=
  ![⟨1/10, 1, by norm_num⟩, ⟨300, 360, by norm_num⟩]

def cstrExampleRate : RatInterval := ⟨0, 1/2, by norm_num⟩

/-- Includes the general checker and its discharge on a specific reactor.
    Outward worst-case mass derivatives are bounded inward by 1/50 on each
    face; temperature derivatives are at least 1 below and at most -5 above. -/
def cstr_thermal_runaway_certified_safety : Prop :=
  cstr_box_invariance_of_certificate ∧
  IsWithinSaturation cstrExample.jacketSat 290 ∧
  cstrRateBounds cstrExample cstrExampleBox cstrExampleRate ∧
  cstrFaceCheck cstrExample cstrExampleBox cstrExampleRate (.point 290) = true ∧
  cstrBoxSafety cstrExample 290 cstrExampleBox 360

/-- Normalized two-inverter relative mode, in the order phase, filtered active
    power, frequency. Unit line stiffness, power-filter time constant, droop
    gain and virtual inertia, with frequency damping 2, give δ' = ω,
    P' = δ - P, and ω' = -P - 2ω. -/
noncomputable def microgridMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 1, -1, 0; 0, -1, -2]

def pCert : RatLDLT 3 where
  A := !![7, -1, 3; -1, 2, -1; 3, -1, 2]
  L := !![1, 0, 0; -1/7, 1, 0; 3/7, -4/13, 1]
  d := ![7, 13/7, 7/13]

def qCert : RatLDLT 3 where
  A := 2 • (1 : Matrix (Fin 3) (Fin 3) ℚ)
  L := 1
  d := ![2, 2, 2]

/-- The energy bounds |x|²/4 ≤ xᵀPx ≤ 11|x|² and Q = 2I give
    the squared-state gain 44 and decay rate 2/11. -/
def microgrid_droop_lmi_certified_stability : Prop :=
  ∃ (P Q : RatLDLT 3) (C lam : ℚ), P = pCert ∧ Q = qCert ∧
    P.verify = true ∧ Q.verify = true ∧
    Q.realMatrix = -(microgridMatrixᵀ * P.realMatrix + P.realMatrix * microgridMatrix) ∧
    C = 44 ∧ lam = 2/11 ∧ 0 < C ∧ 0 < lam ∧
    ∀ (x₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
      IsForwardSolutionIci (fun z => microgridMatrix *ᵥ z) x₀ x →
      ∀ t ≥ 0, (∑ i, (x t i) ^ 2) ≤ (C : ℝ) * Real.exp (-(lam : ℝ) * t) * (∑ i, (x₀ i) ^ 2)

noncomputable def obstacleCenter : Plane := ![1, -1]
def safeRadius : ℚ := 1/2
def barrierGain : ℚ := 2

noncomputable def barrier (p : Plane) : ℝ :=
  (p 0 - obstacleCenter 0)^2 + (p 1 - obstacleCenter 1)^2 - (safeRadius : ℝ)^2

noncomputable def barrierNormal (p : Plane) : Plane :=
  fun i => 2 * (p i - obstacleCenter i)

noncomputable def barrierMargin (p u : Plane) : ℝ :=
  barrierNormal p ⬝ᵥ u + barrierGain * barrier p

/-- The denominator of the half-space projection has a rational SOS
    certificate with weights 4 and terms given by the two displacements. -/
noncomputable def normalCert : RatSOSCert 2 Plane where
  weights := fun _ => 4
  terms := fun i p => p i - obstacleCenter i

noncomputable def safetyFilter (u_nom p : Plane) : Plane :=
  if 0 ≤ barrierMargin p u_nom then u_nom
  else fun i => u_nom i - barrierMargin p u_nom / normalCert.eval p * barrierNormal p i

/-- The projected margin, the least-change property, and forward invariance
    for planar velocity kinematics under any nominal state feedback. -/
def robot_obstacle_safety_filter_certified : Prop :=
  0 < safeRadius ∧ 0 < barrierGain ∧ normalCert.verifyWeights = true ∧
  (∀ p : Plane, normalCert.eval p = barrierNormal p ⬝ᵥ barrierNormal p ∧
    (p ≠ obstacleCenter → 0 < normalCert.eval p)) ∧
  (∀ u p : Plane, (0 ≤ barrierMargin p u → safetyFilter u p = u) ∧
    (p ≠ obstacleCenter →
      barrierMargin p (safetyFilter u p) = max 0 (barrierMargin p u) ∧
      0 ≤ barrierMargin p (safetyFilter u p) ∧
      ∀ v : Plane, 0 ≤ barrierMargin p v →
        (∑ i, (safetyFilter u p i - u i)^2) ≤ ∑ i, (v i - u i)^2)) ∧
  ∀ (nominal : Plane → Plane) (p₀ : Plane) (p : ℝ → Plane), 0 ≤ barrier p₀ →
    IsForwardSolutionIci (fun z => safetyFilter (nominal z) z) p₀ p →
    ∀ t ≥ 0, 0 ≤ barrier (p t)

end Papers.CertifiedEngineering
