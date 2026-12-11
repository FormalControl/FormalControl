import Mathlib.Computability.TuringMachine.Computable
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false

namespace Conjectures.BlondelTsitsiklisSOF

open Matrix

def IsHurwitz {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, P.transpose = P ∧ P.PosDef ∧
    (-(M.transpose * P + P * M)).PosDef

def StaticOutputFeedbackStabilizable {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∃ K : Matrix (Fin m) (Fin p) ℝ, IsHurwitz (A + B * K * C)

structure RationalPlant where
  n : ℕ
  m : ℕ
  p : ℕ
  A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ
  B : Matrix (Fin (n+1)) (Fin (m+1)) ℚ
  C : Matrix (Fin (p+1)) (Fin (n+1)) ℚ

def RationalPlant.stabilizable (s : RationalPlant) : Prop :=
  StaticOutputFeedbackStabilizable (s.A.map Rat.cast) (s.B.map Rat.cast) (s.C.map Rat.cast)

/-- Each binary digit has a leading one; a single zero terminates the integer. -/
private def natCode (a : ℕ) : List Bool :=
  (a.bits.flatMap fun b => [true, b]) ++ [false]

private def ratCode (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ natCode q.num.natAbs ++ natCode q.den

private def matrixCode {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) : List Bool :=
  (List.ofFn fun i => (List.ofFn fun j => ratCode (A i j)).flatten).flatten

/-- Actual dimensions and all reduced rationals in row-major order. -/
def RationalPlant.encode (s : RationalPlant) : List Bool :=
  natCode (s.n+1) ++ natCode (s.m+1) ++ natCode (s.p+1) ++
    matrixCode s.A ++ matrixCode s.B ++ matrixCode s.C

/-- One machine for all positive dimensions, with a polynomial in the input bit length. -/
def SOFPolynomialTimeDecision : Prop :=
  ∃ answer : RationalPlant → Bool,
    (∀ s, answer s = true ↔ s.stabilizable) ∧
    ∃ M : Turing.TM2ComputableInPolyTime RationalPlant.encode (fun b : Bool => [b]) answer,
      ∀ k, Finite (M.tm.Γ k)

structure BetweennessInstance where
  size : ℕ
  triples : List (Fin size × Fin size × Fin size)

def BetweennessInstance.satisfiable (I : BetweennessInstance) : Prop :=
  ∃ rank : Fin I.size ≃ Fin I.size, ∀ t ∈ I.triples,
    (rank t.1 < rank t.2.1 ∧ rank t.2.1 < rank t.2.2) ∨
    (rank t.2.2 < rank t.2.1 ∧ rank t.2.1 < rank t.1)

private def BetweennessInstance.encode (I : BetweennessInstance) : List Bool :=
  natCode I.size ++ I.triples.flatMap (fun t =>
    natCode t.1.val ++ natCode t.2.1.val ++ natCode t.2.2.val)

/-- The historical unrestricted hardness question, using Betweenness as the NP-complete
source language. Löfberg (2026) reports this reduction even for one input. -/
def BlondelTsitsiklisSOFHardness : Prop :=
  ∃ reduce : BetweennessInstance → RationalPlant,
    (∀ I, I.satisfiable ↔ (reduce I).stabilizable) ∧
    ∃ M : Turing.TM2ComputableInPolyTime BetweennessInstance.encode RationalPlant.encode reduce,
      ∀ k, Finite (M.tm.Γ k)

end Conjectures.BlondelTsitsiklisSOF
