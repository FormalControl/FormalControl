import ControlPaperLib.Composition.PassivityAndSmallGain
import ControlPaperLib.OptimalControl.BellmanAndMPC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Willems dissipativity for finite concatenations of transitions

Each control selects a transition and its total supply. A transition may represent a whole
continuous trajectory segment, with the integral of the supply rate as its cost.
The real extrema are used only under the corresponding boundedness and reachability hypotheses.

Reference: J. C. Willems, Dissipative dynamical systems, Part I: General theory (1972).
-/

set_option autoImplicit false

namespace ControlPaperLib.Composition

open ControlPaperLib.OptimalControl Set MeasureTheory

noncomputable section

variable {X U : Type*} {N : ℕ}

/-- A nonnegative storage satisfies the dissipation inequality for each transition. -/
def IsStorageFunction (f : X → U → X) (w : X → U → ℝ) (S : X → ℝ) : Prop :=
  (∀ x, 0 ≤ S x) ∧ ∀ x u, S (f x u) - S x ≤ w x u

/-- Net supply along a finite sequence of transitions. -/
def totalSupply (f : X → U → X) (w : X → U → ℝ) (x : X) (u : Fin N → U) : ℝ :=
  ∑ i, w (rollout f x u i.castSucc) (u i)

/-- Amounts extractable from a given initial state, including the empty sequence. -/
def extractedSupplies (f : X → U → X) (w : X → U → ℝ) (x : X) : Set ℝ :=
  {r | ∃ (N : ℕ) (u : Fin N → U), r = -totalSupply f w x u}

/-- The supremum of extractable supply from a state. -/
def availableStorage (f : X → U → X) (w : X → U → ℝ) (x : X) : ℝ :=
  sSup (extractedSupplies f w x)

/-- Reachability by a finite control sequence, possibly empty. -/
def ReachableFrom (f : X → U → X) (x₀ x : X) : Prop :=
  ∃ (N : ℕ) (u : Fin N → U), rollout f x₀ u (Fin.last N) = x

/-- Supplies of all trajectories from the reference state to the target. -/
def steeringSupplies (f : X → U → X) (w : X → U → ℝ) (x₀ x : X) : Set ℝ :=
  {r | ∃ (N : ℕ) (u : Fin N → U), rollout f x₀ u (Fin.last N) = x ∧
    r = totalSupply f w x₀ u}

/-- The infimum of supply required to steer from the reference state to the target. -/
def requiredSupply (f : X → U → X) (w : X → U → ℝ) (x₀ x : X) : ℝ :=
  sInf (steeringSupplies f w x₀ x)

variable {f : X → U → X} {w : X → U → ℝ} {S : X → ℝ} {x₀ x : X}

/-- Finite-horizon dissipation is the Bellman lower bound with value function `-S`. -/
theorem IsStorageFunction.dissipation (hS : IsStorageFunction f w S) (x : X) (u : Fin N → U) :
    S (rollout f x u (Fin.last N)) - S x ≤ totalSupply f w x u := by
  have h := bellman_verification_lower_bound (f := f) (stageCost := w)
    (V := fun _ => -S) (termCost := -S) (fun _ => le_rfl)
    (fun _ y a => by simp only [Pi.neg_apply]; linarith only [hS.2 y a]) x u
  simp only [finiteHorizonCost, Pi.neg_apply] at h
  unfold totalSupply
  linarith only [h]

section AvailableStorage

theorem zero_mem_extractedSupplies (f : X → U → X) (w : X → U → ℝ) (x : X) :
    0 ∈ extractedSupplies f w x :=
  ⟨0, Fin.elim0, by simp [totalSupply]⟩

theorem availableStorage_nonneg (hb : BddAbove (extractedSupplies f w x)) :
    0 ≤ availableStorage f w x :=
  le_csSup hb (zero_mem_extractedSupplies f w x)

private theorem prepend_extraction {r : ℝ} (a : U) (hr : r ∈ extractedSupplies f w (f x a)) :
    r - w x a ∈ extractedSupplies f w x := by
  obtain ⟨n, u, rfl⟩ := hr
  let v := Fin.cons (α := fun _ => U) a u
  have shared (i : Fin (n + 1)) : rollout f x v i.succ = rollout f (f x a) u i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [rollout_succ, ← Fin.succ_castSucc, ih, rollout_succ, show v j.succ = u j from
        Fin.cons_succ ..]
  refine ⟨n + 1, v, ?_⟩
  unfold totalSupply
  rw [Fin.sum_univ_succ (fun i => w (rollout f x v i.castSucc) (v i))]
  simp only [Fin.castSucc_zero, rollout_zero, ← Fin.succ_castSucc, shared]
  simp only [v, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Extending each continuation by its first control gives the storage inequality. -/
theorem availableStorage_isStorageFunction (hb : ∀ x, BddAbove (extractedSupplies f w x)) :
    IsStorageFunction f w (availableStorage f w) := by
  refine ⟨fun x => availableStorage_nonneg (hb x), fun x a => ?_⟩
  rw [sub_le_comm, sub_le_iff_le_add]
  exact csSup_le ⟨0, zero_mem_extractedSupplies f w _⟩ fun _ hr =>
    sub_le_iff_le_add.mp (le_csSup (hb x) (prepend_extraction a hr))

theorem IsStorageFunction.mem_upperBounds (hS : IsStorageFunction f w S) (x : X) :
    S x ∈ upperBounds (extractedSupplies f w x) := by
  rintro _ ⟨n, u, rfl⟩
  linarith only [hS.dissipation x u, hS.1 (rollout f x u (Fin.last n))]

/-- Available storage is the least nonnegative storage. -/
theorem availableStorage_le_storage (hS : IsStorageFunction f w S) (x : X) :
    availableStorage f w x ≤ S x :=
  csSup_le ⟨0, zero_mem_extractedSupplies f w x⟩ (fun _ hr => hS.mem_upperBounds x hr)

/-- A storage exists exactly when extraction is bounded at every state. -/
theorem exists_storage_iff_availableStorage_bddAbove (f : X → U → X) (w : X → U → ℝ) :
    (∃ S, IsStorageFunction f w S) ↔ ∀ x, BddAbove (extractedSupplies f w x) :=
  ⟨fun ⟨S, hS⟩ x => ⟨S x, hS.mem_upperBounds x⟩, fun hb =>
    ⟨_, availableStorage_isStorageFunction hb⟩⟩

end AvailableStorage

section RequiredSupply

private theorem steering_nonempty (hx : ReachableFrom f x₀ x) :
    (steeringSupplies f w x₀ x).Nonempty := by
  obtain ⟨n, u, hu⟩ := hx
  exact ⟨_, n, u, hu, rfl⟩

private theorem steering_lower_bound (hS : IsStorageFunction f w S) (h₀ : S x₀ = 0) (x : X) :
    S x ∈ lowerBounds (steeringSupplies f w x₀ x) := by
  rintro _ ⟨n, u, rfl, rfl⟩
  simpa only [h₀, sub_zero] using hS.dissipation x₀ u

/-- Every normalized storage is bounded above by the supply needed to reach the state. -/
theorem storage_le_requiredSupply (hS : IsStorageFunction f w S) (h₀ : S x₀ = 0)
    (hx : ReachableFrom f x₀ x) : S x ≤ requiredSupply f w x₀ x :=
  le_csInf (steering_nonempty hx) fun _ hr => steering_lower_bound hS h₀ x hr

private theorem append_steering {r : ℝ} (a : U) (hr : r ∈ steeringSupplies f w x₀ x) :
    r + w x a ∈ steeringSupplies f w x₀ (f x a) := by
  obtain ⟨n, u, rfl, rfl⟩ := hr
  let v := Fin.snoc (α := fun _ => U) u a
  have shared (i : Fin (n + 1)) : rollout f x₀ v i.castSucc = rollout f x₀ u i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← Fin.succ_castSucc, rollout_succ, ih, rollout_succ,
        show v j.castSucc = u j from Fin.snoc_castSucc ..]
  refine ⟨n + 1, v, ?_, ?_⟩
  · change rollout _ _ _ (Fin.last n).succ = _
    rw [rollout_succ, shared, show v (Fin.last n) = a from Fin.snoc_last ..]
  · unfold totalSupply
    rw [Fin.sum_univ_castSucc (fun i => w (rollout f x₀ v i.castSucc) (v i))]
    simp only [shared]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]

/-- A storage vanishing at the reference state ensures that every steering supply is
nonnegative. Global reachability then makes required supply a storage on the whole space. -/
theorem requiredSupply_isStorageFunction (hS : IsStorageFunction f w S) (h₀ : S x₀ = 0)
    (hreach : ∀ x, ReachableFrom f x₀ x) : IsStorageFunction f w (requiredSupply f w x₀) := by
  refine ⟨fun x => (hS.1 x).trans (storage_le_requiredSupply hS h₀ (hreach x)), fun x a => ?_⟩
  rw [sub_le_comm]
  refine le_csInf (steering_nonempty (hreach x)) fun r hr => ?_
  exact sub_le_iff_le_add.mpr (csInf_le ⟨_, steering_lower_bound hS h₀ _⟩ (append_steering a hr))

theorem requiredSupply_self (hS : IsStorageFunction f w S) (h₀ : S x₀ = 0) :
    requiredSupply f w x₀ x₀ = 0 := by
  have hx : ReachableFrom f x₀ x₀ := ⟨0, Fin.elim0, rfl⟩
  exact le_antisymm (csInf_le ⟨_, steering_lower_bound hS h₀ x₀⟩
    ⟨0, Fin.elim0, rfl, by simp [totalSupply]⟩) (h₀ ▸ storage_le_requiredSupply hS h₀ hx)

/-- Willems' bounds for a storage normalized at the reference state. -/
theorem storage_sandwich (hS : IsStorageFunction f w S) (h₀ : S x₀ = 0)
    (hx : ReachableFrom f x₀ x) :
    0 ≤ availableStorage f w x ∧ availableStorage f w x ≤ S x ∧
      S x ≤ requiredSupply f w x₀ x :=
  ⟨availableStorage_nonneg ⟨_, hS.mem_upperBounds x⟩, availableStorage_le_storage hS x,
    storage_le_requiredSupply hS h₀ hx⟩

end RequiredSupply

theorem isStorageFunction_convex {S₁ S₂ : X → ℝ} (h₁ : IsStorageFunction f w S₁)
    (h₂ : IsStorageFunction f w S₂) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsStorageFunction f w (θ • S₁ + (1 - θ) • S₂) := by
  have hθ' := sub_nonneg.mpr hθ.2
  constructor
  · intro x
    exact add_nonneg (mul_nonneg hθ.1 (h₁.1 x)) (mul_nonneg hθ' (h₂.1 x))
  · intro x a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (h₁.2 x a) hθ.1,
      mul_le_mul_of_nonneg_left (h₂.2 x a) hθ']

section ContinuousTime

/-- Integrating the right derivative bound needs only integrability of the supply on the
segment. No continuity of the storage derivative is required. -/
theorem SatisfiesDissipation.sub_le_integral {V supply : ℝ → ℝ} (h : SatisfiesDissipation V supply)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hint : IntegrableOn supply (Icc s t)) :
    V t - V s ≤ ∫ τ in s..t, supply τ := by
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    (g' := derivWithin V (Ici 0)) hst _ _ hint
  · intro τ hτ
    have hτ₀ := hs.trans hτ.1
    obtain ⟨d, hd, hle⟩ := h τ hτ₀
    rwa [hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ₀)]
  · intro τ hτ
    obtain ⟨_, hd, _⟩ := h τ (hs.trans hτ.1)
    exact hd.continuousWithinAt.mono fun _ hy => hs.trans hy.1
  · intro τ hτ
    have hτ₀ := hs.trans hτ.1
    obtain ⟨_, hd, _⟩ := h τ hτ₀
    exact hd.differentiableWithinAt.hasDerivWithinAt.mono fun _ hy => hτ₀.trans hy.le

theorem continuous_integral_dissipation_of_satisfiesDissipation {V supply : ℝ → ℝ}
    (h : SatisfiesDissipation V supply) (hc : Continuous supply) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : V t - V s ≤ ∫ τ in s..t, supply τ :=
  h.sub_le_integral hs hst hc.integrableOn_Icc

/-- Treat a continuous segment selected by a control as one transition. -/
theorem isStorageFunction_of_satisfiesDissipation (z : X → U → ℝ → X)
    (supply : X → U → ℝ → ℝ) (T : X → U → ℝ) (hS : ∀ x, 0 ≤ S x)
    (hstart : ∀ x a, z x a 0 = x) (hT : ∀ x a, 0 ≤ T x a)
    (hint : ∀ x a, IntegrableOn (supply x a) (Icc 0 (T x a)))
    (hd : ∀ x a, SatisfiesDissipation (S ∘ z x a) (supply x a)) :
    IsStorageFunction (fun x a => z x a (T x a))
      (fun x a => ∫ τ in (0 : ℝ)..T x a, supply x a τ) S := by
  refine ⟨hS, fun x a => ?_⟩
  simpa only [Function.comp_apply, hstart] using
    (hd x a).sub_le_integral le_rfl (hT x a) (hint x a)

end ContinuousTime
end
end ControlPaperLib.Composition
