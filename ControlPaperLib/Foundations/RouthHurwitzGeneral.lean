import ControlPaperLib.Foundations.RouthHurwitz

/-! # The Routh–Hurwitz and Liénard–Chipart criteria

We use descending coefficient rows. A one-row elimination corresponds to the
Routh reduction. Its stability equivalence follows from an estimate on the
product of the linear factors and their reflections across the imaginary axis.

For the alternating minors we eliminate two rows at a time. This yields a
continued fraction in the squared variable without any division by the
omitted minors. Its imaginary part excludes nonreal roots in the closed
right half-plane. Positive coefficients exclude the remaining real roots.

Reference: F. R. Gantmacher, The Theory of Matrices, Vol. II, Ch. XV.
-/

set_option autoImplicit false

namespace ControlPaperLib.Foundations

open Matrix Polynomial
open scoped ComplexConjugate

noncomputable section

private def down (n : ℕ) (p : ℝ[X]) (j : ℕ) : ℝ :=
  if j ≤ n then p.coeff (n - j) else 0

/-- The Hurwitz matrix in descending coefficients, with zero padding at both ends.
The first two rows start with the next-to-leading and leading coefficients. -/
def hurwitzMatrix (n : ℕ) (p : ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val ≤ 2 * j.val + 1 then down n p (2 * j.val + 1 - i.val) else 0

/-- Entry formula with explicit guards for the two ends of the coefficient list. -/
theorem hurwitzMatrix_apply {n : ℕ} (p : ℝ[X]) (i j : Fin n) :
    hurwitzMatrix n p i j =
      if i.val ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 ≤ n + i.val then
        p.coeff (n - (2 * j.val + 1 - i.val)) else 0 := by
  unfold hurwitzMatrix down
  split_ifs <;> first | rfl | omega

/-- The leading principal minor of order `k`. The empty minor is one and orders
above the size of the matrix are assigned zero. -/
def hurwitzMinor (n : ℕ) (p : ℝ[X]) (k : ℕ) : ℝ :=
  if h : k ≤ n then ((hurwitzMatrix n p).submatrix (Fin.castLE h) (Fin.castLE h)).det else 0

private abbrev Row := ℕ → ℝ

private def topRow (n : ℕ) (p : ℝ[X]) : Row := fun j => down n p (2 * j)
private def nextRow (n : ℕ) (p : ℝ[X]) : Row := fun j => down n p (2 * j + 1)

private def rows (k : ℕ) (a b : Row) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if i.val / 2 ≤ j.val then
    (if i.val % 2 = 0 then b else a) (j.val - i.val / 2) else 0

private def minor (k : ℕ) (a b : Row) := (rows k a b).det

private theorem minor_eq {n k : ℕ} (hk : k ≤ n) (p : ℝ[X]) :
    hurwitzMinor n p k = minor k (topRow n p) (nextRow n p) := by
  rw [hurwitzMinor, dite_eq_left hk, minor]
  congr 1
  ext i j
  simp only [submatrix_apply, hurwitzMatrix, Fin.val_castLE, rows]
  split_ifs <;> first | rfl | omega | congr 1; omega

private def remRow (a b : Row) (c : ℝ) : Row := fun j => a (j + 1) - c * b (j + 1)

private theorem eliminate (k : ℕ) (a b : Row) (c : ℝ) :
    minor (k + 1) a b = minor (k + 1) (fun j => a j - c * b j) b := by
  apply det_eq_of_forall_row_eq_smul_add_pred (fun i => if i.val % 2 = 0 then c else 0)
  · intro j
    simp [rows]
  intro i j
  simp only [rows, Fin.val_succ, Fin.val_castSucc]
  by_cases hi : i.val % 2 = 0
  · rw [show (i.val + 1) / 2 = i.val / 2 by omega,
      ite_eq_right (show (i.val + 1) % 2 ≠ 0 by omega),
      ite_eq_right (show (i.val + 1) % 2 ≠ 0 by omega), ite_eq_left hi, ite_eq_left hi]
    split <;> ring
  · simp [hi, show (i.val + 1) % 2 = 0 by omega]

private theorem reduce_minor (k : ℕ) (a b : Row) (c : ℝ) (hc : a 0 = c * b 0) :
    minor (k + 1) a b = b 0 * minor k b (remRow a b c) := by
  let d : Row := fun j => a j - c * b j
  have hd : d 0 = 0 := sub_eq_zero.mpr hc
  rw [eliminate k a b c]
  change (rows (k + 1) d b).det = _
  rw [det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have h0 : rows (k + 1) d b 0 0 = b 0 := by simp [rows]
    rw [h0, minor]
    congr 2
    ext i j
    simp only [submatrix_apply, rows, Fin.val_succ]
    change _ = if i.val / 2 ≤ j.val then
      (if i.val % 2 = 0 then fun l => d (l + 1) else b) (j.val - i.val / 2) else 0
    split_ifs <;> first | rfl | omega | (convert hd using 2; omega) | (congr 1; omega)
  · intro i _ hi
    have : i.val ≠ 0 := Fin.val_ne_of_ne hi
    have hz : rows (k + 1) d b i 0 = 0 := by
      simp only [rows, Fin.val_zero, Nat.zero_sub]
      split_ifs <;> first | rfl | omega
    rw [hz, mul_zero, zero_mul]
  · simp

-- On an even number of rows each first row of a pair can also be modified
-- using the following row. Reverse both indices to use predecessor elimination.
private theorem adjust_minor {k : ℕ} (hk : k % 2 = 0) (a b : Row) (c : ℝ) :
    minor k a (fun j => b j + c * a j) = minor k a b := by
  cases k with
  | zero => simp [minor]
  | succ k =>
    unfold minor
    rw [← det_submatrix_equiv_self Fin.revPerm, ← det_submatrix_equiv_self Fin.revPerm (rows _ a b)]
    apply det_eq_of_forall_row_eq_smul_add_pred (fun i => if i.rev.val % 2 = 0 then c else 0)
    · intro j
      simp [rows, show k % 2 ≠ 0 by omega]
    intro i j
    simp only [submatrix_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, rows,
      Fin.val_castSucc, Fin.val_succ]
    by_cases hi : i.rev.val % 2 = 0
    · rw [show (i.rev.val + 1) / 2 = i.rev.val / 2 by omega,
        ite_eq_right (show (i.rev.val + 1) % 2 ≠ 0 by omega),
        ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      split <;> ring
    · simp only [ite_eq_right hi, zero_mul, add_zero]

private def value (m : ℕ) (a : Row) (t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (a j : ℂ) * t ^ (m - j)

private theorem value_rem (m : ℕ) (a b : Row) (c : ℝ) (hc : a 0 = c * b 0) (t : ℂ) :
    value m (remRow a b c) t = value (m + 1) a t - c * value (m + 1) b t := by
  unfold value
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ' _ (m + 1)]
  simp only [hc, Complex.ofReal_mul, mul_assoc, sub_self, add_zero, remRow, Complex.ofReal_sub,
    Nat.add_sub_add_right, sub_mul]

private theorem value_pad (m : ℕ) (a : Row) (ha : a (m + 1) = 0) (t : ℂ) :
    value (m + 1) a t = t * value m a t := by
  unfold value
  rw [Finset.sum_range_succ, ha, Complex.ofReal_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show m + 1 - j = m - j + 1 by omega, pow_succ]
  ring

private theorem value_adjust (m : ℕ) (a b : Row) (c : ℝ) (t : ℂ) :
    value m (fun j => b j + c * a j) t = value m b t + c * value m a t := by
  simp [value, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

-- The sign of Im(B / A) is encoded without division, so the identity also
-- makes sense at zeros of A. The first condition rules out common zeros.
private def Oriented (t A B : ℂ) : Prop :=
  (A ≠ 0 ∨ B ≠ 0) ∧ ∃ u : ℝ, 0 ≤ u ∧ (B * conj A).im = u * t.im

private theorem orient_step {t A B D R S : ℂ} {c r : ℝ} (hr : 0 < r)
    (hD : D = B + c * A) (hR : R = A - D) (hS : S = D - r * (t * R))
    (h : Oriented t R S) : Oriented t A B := by
  obtain ⟨hne, u, hu, he⟩ := h
  constructor
  · by_contra! hz
    rw [hz.1, hz.2, mul_zero, add_zero] at hD
    rw [hz.1, hD, sub_zero] at hR
    rw [hD, hR, mul_zero, mul_zero, sub_zero] at hS
    exact hne.elim (· hR) (· hS)
  refine ⟨u + r * Complex.normSq R, add_nonneg hu (mul_nonneg hr.le
    (Complex.normSq_nonneg _)), ?_⟩
  have e : (B * conj A).im = (D * conj R).im := by
    rw [hR, hD]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_im,
      Complex.conj_re, Complex.ofReal_im, Complex.ofReal_re]
    ring
  rw [e, show D = S + r * (t * R) by rw [hS]; ring, add_mul, mul_assoc (r : ℂ),
    mul_assoc t, Complex.mul_conj, Complex.add_im, he]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

-- Adding a multiple of A to B makes their leading coefficients equal.
-- Two eliminations give R = A - D and S = D - u t R, where D = B + c A.
-- The second minor is a₀ r₀, so the next pair has a positive leading
-- coefficient even when b₀ vanishes.
private theorem oriented_of_even (m : ℕ) (a b : Row) (ha : 0 < a 0)
    (hs : ∀ j > m, a j = 0 ∧ b j = 0)
    (h : ∀ k < m, 0 < minor (2 * k + 2) a b) (t : ℂ) :
    Oriented t (value m a t) (value m b t) := by
  induction m generalizing a b with
  | zero =>
    refine ⟨.inl ?_, 0, le_rfl, ?_⟩ <;> simp [value, ha.ne']
  | succ m ih =>
    let c := (a 0 - b 0) / a 0
    let d : Row := fun j => b j + c * a j
    have hd : d 0 = a 0 := by
      dsimp [d, c]
      rw [div_mul_cancel₀ _ ha.ne']
      ring
    let r := remRow a d 1
    have he (k : ℕ) (hk : k < m + 1) : 0 < minor (2 * k + 1) d r := by
      have hx := h k hk
      rw [← adjust_minor (by omega) a b c,
        reduce_minor (2 * k + 1) a d 1 (by rw [hd, one_mul]), hd] at hx
      exact pos_of_mul_pos_right hx ha.le
    have hr : 0 < r 0 := by
      simpa [minor, det_fin_one, rows] using he 0 (Nat.succ_pos _)
    let u := d 0 / r 0
    have hu : 0 < u := div_pos (hd.symm ▸ ha) hr
    have hd' : d 0 = u * r 0 := (div_mul_cancel₀ _ hr.ne').symm
    let s := remRow d r u
    have hds (j : ℕ) (hj : m + 1 < j) : d j = 0 := by simp [d, (hs j hj).1, (hs j hj).2]
    have hrs (j : ℕ) (hj : m < j) : r j = 0 := by
      simp [r, remRow, (hs (j + 1) (by omega)).1, hds (j + 1) (by omega)]
    have hss (j : ℕ) (hj : m < j) : r j = 0 ∧ s j = 0 := by
      exact ⟨hrs j hj, by simp [s, remRow, hds (j + 1) (by omega), hrs (j + 1) (by omega)]⟩
    have h' (k : ℕ) (hk : k < m) : 0 < minor (2 * k + 2) r s := by
      have hx := he (k + 1) (by omega)
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega,
        reduce_minor _ d r u hd'] at hx
      exact pos_of_mul_pos_right hx hr.le
    apply orient_step hu (value_adjust (m + 1) a b c t) _ _ (ih r s hr hss h')
    · simpa only [Complex.ofReal_one, one_mul] using
        value_rem m a d 1 (by rw [hd, one_mul]) t
    · rw [value_rem m d r u hd' t, value_pad m r (hrs _ (by omega))]

private abbrev atC (p : ℝ[X]) (z : ℂ) := (p.map (algebraMap ℝ ℂ)).eval z

private def reflected (n : ℕ) (p : ℝ[X]) (z : ℂ) := (-1 : ℂ) ^ n * atC p (-z)

private theorem sum_pairs (f : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j =
      ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private theorem eval_down {n N : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (hn : n ≤ N) (z : ℂ) :
    z ^ (N - n) * atC p z = value N (down n p) z := by
  rw [atC, eval_map, eval₂_eq_sum_range' _ (show p.natDegree < n + 1 by omega),
    ← Finset.sum_range_reflect, Finset.mul_sum, value]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [down, ite_eq_left (by omega), Complex.coe_algebraMap, mul_left_comm, ← pow_add,
      show N - n + (n + 1 - 1 - i) = N - i by omega]
    rfl
  · intro i _ hi
    rw [Finset.mem_range] at hi
    simp [down, show ¬i ≤ n by omega]

private theorem eval_pair {n m : ℕ} {p : ℝ[X]} (hp : p.natDegree = n)
    (hm : n ≤ 2 * m + 1) (z : ℂ) :
    z ^ (2 * m + 1 - n) * atC p z =
      z * value m (topRow n p) (z ^ 2) + value m (nextRow n p) (z ^ 2) := by
  rw [eval_down hp hm, value, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_pairs,
    value, value, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega,
    show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, pow_succ, pow_mul]
  unfold topRow nextRow
  ring

private theorem eval_reflected_pair {n m : ℕ} {p : ℝ[X]} (hp : p.natDegree = n)
    (hm : n ≤ 2 * m + 1) (z : ℂ) :
    z ^ (2 * m + 1 - n) * reflected n p z =
      z * value m (topRow n p) (z ^ 2) - value m (nextRow n p) (z ^ 2) := by
  have he := eval_pair hp hm (-z)
  rw [neg_sq, neg_pow, mul_assoc] at he
  have hs : (-1 : ℂ) ^ n = -(-1 : ℂ) ^ (2 * m + 1 - n) := by
    have h : (-1 : ℂ) ^ (2 * m + 1 - n) * (-1) ^ n = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hm, pow_succ, pow_mul]
      norm_num
    calc
      _ = ((-1 : ℂ) ^ (2 * m + 1 - n)) ^ 2 * (-1) ^ n := by
        rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
      _ = _ := by rw [sq, mul_assoc, h, mul_neg_one]
  rw [reflected, hs, mul_left_comm, neg_mul, he]
  ring

private theorem oriented_ne {z A B : ℂ} (hx : 0 ≤ z.re) (hy : z.im ≠ 0)
    (h : Oriented (z ^ 2) A B) (c : ℝ) (hc : 0 ≤ c) :
    z * A + B + c * z * (z * A) ≠ 0 := by
  intro e
  obtain ⟨hne, u, hu, he⟩ := h
  have ha : A ≠ 0 := by
    intro ha
    apply hne.resolve_left (not_not.mpr ha)
    simpa [ha] using e
  have hb : B = -(z + c * z ^ 2) * A := by linear_combination e
  rw [hb, mul_assoc, Complex.mul_conj] at he
  simp only [sq, Complex.mul_im, Complex.neg_im, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_mul, add_zero] at he
  have : (Complex.normSq A * (1 + c * (2 * z.re)) + u * (2 * z.re)) * z.im = 0 := by
    linear_combination -he
  have hp := Complex.normSq_pos.mpr ha
  exact (mul_ne_zero (by positivity) hy) this

-- Allow the inverse Routh step here. The odd-order criterion will use
-- this extra term, without assuming positive coefficients after reduction.
private theorem even_excludes {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n)
    (ha : 0 < p.coeff n) (h : ∀ k < n / 2, 0 < hurwitzMinor n p (2 * k + 2))
    {z : ℂ} (hx : 0 ≤ z.re) (hy : z.im ≠ 0) (c : ℝ) (hc : 0 ≤ c) :
    atC p z + c * z * ((atC p z + reflected n p z) / 2) ≠ 0 := by
  have hs (j : ℕ) (hj : n / 2 < j) : topRow n p j = 0 ∧ nextRow n p j = 0 := by
    simp [topRow, nextRow, down, show ¬2 * j ≤ n by omega, show ¬2 * j + 1 ≤ n by omega]
  have hm (k : ℕ) (hk : k < n / 2) : 0 < minor (2 * k + 2) (topRow n p) (nextRow n p) := by
    rw [← minor_eq (by omega)]
    exact h k hk
  have ho := oriented_of_even (n / 2) (topRow n p) (nextRow n p)
    (by simpa [topRow, down]) hs hm (z ^ 2)
  intro he
  apply oriented_ne hx hy ho c hc
  have hn : n ≤ 2 * (n / 2) + 1 := by omega
  have e := congrArg (z ^ (2 * (n / 2) + 1 - n) * ·) he
  rw [mul_add, mul_left_comm _ ((c : ℂ) * z), ← mul_div_assoc, mul_add, eval_pair hp hn,
    eval_reflected_pair hp hn, mul_zero] at e
  linear_combination e

-- The degree parameter of the reduced polynomial is the original degree minus one.
private def reduced (n : ℕ) (p : ℝ[X]) (c : ℝ) :=
  p - C (c / 2) * (X * (p + C ((-1) ^ n) * p.comp (-X)))

private theorem neg_coeff (p : ℝ[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp, neg_pow,
      show (-1 : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) by simp,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split <;> simp_all [mul_comm]

private theorem reduced_coeff (n i : ℕ) (p : ℝ[X]) (c : ℝ) :
    (reduced n p c).coeff (i + 1) =
      p.coeff (i + 1) - if i % 2 = n % 2 then c * p.coeff i else 0 := by
  rw [reduced, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_add, coeff_C_mul, neg_coeff,
    ← mul_assoc, ← pow_add]
  split
  · rw [(Nat.even_iff.mpr (show (n + i) % 2 = 0 by omega)).neg_one_pow]
    ring
  · rw [(Nat.odd_iff.mpr (show (n + i) % 2 = 1 by omega)).neg_one_pow]
    ring

private theorem down_reduced (n j : ℕ) (p : ℝ[X]) (c : ℝ) :
    down n (reduced n p c) j = down (n + 1) p (j + 1) -
      if j % 2 = 0 then 0 else c * down (n + 1) p (j + 2) := by
  unfold down
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [ite_eq_left (by omega), ite_eq_left (by omega : j + 1 ≤ n + 1),
      ite_eq_left (by omega : j + 2 ≤ n + 1), Nat.add_sub_add_right,
      show n + 1 - (j + 2) = n - j - 1 by omega]
    conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, reduced_coeff]
    rw [show n - j - 1 + 1 = n - j by omega]
    split_ifs <;> first | rfl | omega
  · simp [reduced]
  · simp [show ¬j ≤ n by omega, show ¬j + 2 ≤ n + 1 by omega]

private theorem reduced_degree {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n + 1)
    (hb : 0 < p.coeff n) {c : ℝ} (hc : p.coeff (n + 1) = c * p.coeff n) :
    (reduced n p c).natDegree = n ∧ (reduced n p c).coeff n = p.coeff n := by
  have he : (reduced n p c).coeff n = p.coeff n := by
    simpa [down] using down_reduced n 0 p c
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ (he.trans_ne hb.ne'), he⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_ | i) hi
  · omega
  rw [reduced_coeff]
  rcases lt_trichotomy i (n + 1) with h | rfl | h
  · rw [show i = n by omega, ite_eq_left rfl, hc, sub_self]
  · rw [ite_eq_right (by omega), sub_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  · simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

private theorem minor_reduced {n k : ℕ} {p : ℝ[X]} {c : ℝ}
    (hc : p.coeff (n + 1) = c * p.coeff n) (hk : k ≤ n) :
    hurwitzMinor (n + 1) p (k + 1) = p.coeff n * hurwitzMinor n (reduced n p c) k := by
  have h₁ : topRow n (reduced n p c) = nextRow (n + 1) p := by
    funext j
    simp [topRow, nextRow, down_reduced]
  have h₂ : nextRow n (reduced n p c) = remRow (topRow (n + 1) p) (nextRow (n + 1) p) c := by
    funext j
    simp [nextRow, topRow, down_reduced, remRow,
      show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, Nat.mul_succ]
  rw [minor_eq (Nat.succ_le_succ hk), minor_eq hk, h₁, h₂,
    reduce_minor _ _ _ c (by simpa [topRow, nextRow, down] using hc)]
  simp [nextRow, down]

private theorem reduced_eval (n : ℕ) (p : ℝ[X]) (c : ℝ) (z : ℂ) :
    atC (reduced n p c) z =
      atC p z - c * z * ((atC p z - reflected (n + 1) p z) / 2) := by
  simp only [atC, reduced, reflected, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_neg, map_C, map_comp, eval_add, eval_sub, eval_comp,
    eval_C, eval_mul, eval_X, eval_neg, Complex.coe_algebraMap, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, pow_succ]
  ring

private theorem recover_eval (n : ℕ) (p : ℝ[X]) (c : ℝ) (z : ℂ) :
    atC p z = atC (reduced n p c) z +
      c * z * ((atC (reduced n p c) z + reflected n (reduced n p c) z) / 2) := by
  unfold reflected
  rw [reduced_eval, reduced_eval, reflected, reflected, neg_neg, pow_succ]
  rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> ring

-- Weighted Cauchy inequality, in the form used when multiplying two factors.
private theorem combine_norm {x u s a b : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hs : 0 < s)
    {A B : ℂ} (ha : x * Complex.normSq A ≤ u * a) (hb : x * Complex.normSq B ≤ s * b) :
    x * Complex.normSq (A + B) ≤ (u + s) * (a + b) := by
  have he : Complex.normSq (s * A - u * B) =
      s * (s * Complex.normSq A) + u * (u * Complex.normSq B) -
      2 * (s * (u * (A * conj B).re)) := by
    simp only [Complex.normSq_sub, Complex.normSq_ofReal, map_mul,
      Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    rw [mul_left_comm A (u : ℂ), Complex.re_ofReal_mul]
  have he' := Complex.normSq_nonneg (s * A - u * B)
  rw [he] at he'
  rw [Complex.normSq_add]
  apply le_of_mul_le_mul_left _ (mul_pos hu hs)
  linear_combination s * (u + s) * ha + u * (u + s) * hb + x * he'

-- At x = Re z ≥ 0, let P be a product of linear factors, Q the product
-- of their reflections, and s the sum of the distances of their roots
-- from the imaginary axis. The final inequality is sharp for one factor.
private def Bound (x s : ℝ) (P Q : ℂ) : Prop :=
  0 ≤ s ∧ (0 < s ∨ P = Q) ∧ Complex.normSq Q ≤ Complex.normSq P ∧
    x * Complex.normSq (P - Q) ≤ s * (Complex.normSq P - Complex.normSq Q)

private theorem bound_mul {x u s : ℝ} {p q P Q : ℂ} (hx : 0 ≤ x) (hu : 0 < u)
    (h : Bound x u p q) (H : Bound x s P Q) : Bound x (u + s) (p * P) (q * Q) := by
  have hs := H.1
  refine ⟨by positivity, Or.inl (by positivity), ?_, ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_mul]
    exact mul_le_mul h.2.2.1 H.2.2.1 (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rcases H.2.1 with hs' | rfl
  · have h₁ := mul_le_mul_of_nonneg_right h.2.2.2 (Complex.normSq_nonneg P)
    have h₂ := mul_le_mul_of_nonneg_right H.2.2.2 (Complex.normSq_nonneg q)
    rw [mul_assoc, ← Complex.normSq_mul, mul_assoc] at h₁
    rw [mul_assoc, ← Complex.normSq_mul, mul_assoc] at h₂
    have he := combine_norm hx hu hs' h₁ h₂
    rw [show (p - q) * P + (P - Q) * q = p * P - q * Q by ring] at he
    rw [Complex.normSq_mul p P, Complex.normSq_mul q Q]
    exact he.trans_eq (by ring)
  · rw [← sub_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
      ← mul_assoc, ← sub_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (h.2.2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs)
        (sub_nonneg.mpr h.2.2.1))) (Complex.normSq_nonneg _)

private theorem bound_root {z a : ℂ} (hx : 0 ≤ z.re) (ha : a.re < 0) :
    Bound z.re (-a.re) (z - a) (z + conj a) := by
  have he : Complex.normSq (z - a) - Complex.normSq (z + conj a) = 4 * z.re * (-a.re) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨(neg_pos.mpr ha).le, Or.inl (neg_pos.mpr ha), sub_nonneg.mp ?_, ?_⟩
  · rw [he]
    exact mul_nonneg (by positivity) (neg_pos.mpr ha).le
  · rw [he]
    apply le_of_eq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring

private theorem bound_prod (r : Multiset ℂ) (hr : ∀ a ∈ r, a.re < 0) {z : ℂ} (hx : 0 ≤ z.re) :
    Bound z.re (-r.sum.re) (r.map (z - ·)).prod (r.map (fun a => z + conj a)).prod := by
  induction r using Multiset.induction_on with
  | empty => simp [Bound]
  | cons a r ih =>
    have ha := hr a (Multiset.mem_cons_self ..)
    simp only [Multiset.sum_cons, Complex.add_re, neg_add, Multiset.map_cons, Multiset.prod_cons]
    exact bound_mul hx (neg_pos.mpr ha) (bound_root hx ha)
      (ih fun b hb => hr b (Multiset.mem_cons_of_mem hb))

private theorem bound_scale {x s : ℝ} (l : ℂ) {P Q : ℂ} (h : Bound x s P Q) :
    Bound x s (l * P) (l * Q) := by
  refine ⟨h.1, h.2.1.imp_right (congrArg (l * ·)), ?_, ?_⟩
  · rw [Complex.normSq_mul, Complex.normSq_mul]
    exact mul_le_mul_of_nonneg_left h.2.2.1 (Complex.normSq_nonneg _)
  · rw [← mul_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, ← mul_sub,
      mul_left_comm x, mul_left_comm s]
    exact mul_le_mul_of_nonneg_left h.2.2.2 (Complex.normSq_nonneg _)

private abbrev lifted (p : ℝ[X]) := p.map (algebraMap ℝ ℂ)

private theorem reflected_prod {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (z : ℂ) :
    reflected n p z = (lifted p).leadingCoeff *
      ((lifted p).roots.map (fun a => z + conj a)).prod := by
  have e : atC p (-z) = conj (atC p (-conj z)) := by
    simp only [atC, eval_map, eval₂_eq_sum_range, map_sum, map_mul, map_pow, map_neg,
      Complex.coe_algebraMap, Complex.conj_ofReal, starRingEnd_self_apply]
  let P := lifted p
  have hc : P.roots.card = n :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans ((natDegree_map _).trans hp)
  have hl : conj P.leadingCoeff = P.leadingCoeff := by
    simp [P, lifted, leadingCoeff_map]
  rw [reflected, e]
  change (-1 : ℂ) ^ n * conj (P.eval _) = P.leadingCoeff * _
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, map_mul, hl, map_multiset_prod,
    Multiset.map_map, mul_left_comm]
  congr 1
  have hm : P.roots.map (fun a => z + conj a) =
      (P.roots.map ((conj : ℂ → ℂ) ∘ (-conj z - ·))).map Neg.neg := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp [sub_eq_add_neg, add_comm]
  rw [hm, Multiset.prod_map_neg, Multiset.card_map, hc]

private theorem bound_poly {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (h : IsHurwitzPoly p)
    {z : ℂ} (hx : 0 ≤ z.re) :
    Bound z.re (-(lifted p).roots.sum.re) (atC p z) (reflected n p z) := by
  have hr (a : ℂ) (ha : a ∈ (lifted p).roots) : a.re < 0 :=
    h.2 a ((mem_roots (Polynomial.map_ne_zero h.1)).mp ha)
  rw [reflected_prod hp]
  change Bound _ _ ((lifted p).eval z) _
  rw [(IsAlgClosed.splits (lifted p)).eval_eq_prod_roots]
  exact bound_scale _ (bound_prod _ hr hx)

private theorem sum_roots_coeff {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n + 1) :
    p.coeff n = p.coeff (n + 1) * (-(lifted p).roots.sum.re) := by
  have he := (IsAlgClosed.splits (lifted p)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by rw [lifted, natDegree_map, hp]; omega), lifted,
    natDegree_map, hp, Nat.add_sub_cancel, coeff_map, leadingCoeff_map, leadingCoeff, hp] at he
  have e := congrArg Complex.re he
  simp only [Complex.coe_algebraMap, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at e
  rw [e, neg_mul, mul_neg]

private theorem bound_sub_ne {P Q z : ℂ} {s c : ℝ} (h : Bound z.re s P Q)
    (hs : s * c = 1) (hp : P ≠ 0) : P - c * z * ((P - Q) / 2) ≠ 0 := by
  intro he
  let V := P - Q
  have hv : V ≠ 0 := by
    intro h0
    exact hp (by rw [show P - Q = 0 from h0, zero_div, mul_zero, sub_zero] at he; exact he)
  have hq : Complex.normSq Q = Complex.normSq P + Complex.normSq V -
      c * z.re * Complex.normSq V := by
    have hw : (P * conj V).re = c * z.re * Complex.normSq V / 2 := by
      have hw' : P * conj V = c * z * (Complex.normSq V : ℂ) / 2 := by
        rw [← Complex.mul_conj, sub_eq_zero.mp he]
        change c * z * (V / 2) * conj V = _
        ring
      rw [hw']
      simp [Complex.div_ofNat_re]
    have hm : Q = P - V := by dsimp [V]; ring
    calc
      _ = Complex.normSq (P - V) := congrArg _ hm
      _ = _ := by rw [Complex.normSq_sub, hw]; ring
  have hn := h.2.2.2
  rw [hq] at hn
  change z.re * Complex.normSq V ≤ _ at hn
  have hspos : 0 < s := lt_of_le_of_ne h.1 fun h0 => by
    rw [← h0, zero_mul] at hs
    exact zero_ne_one hs
  have hpos := mul_pos hspos (Complex.normSq_pos.mpr hv)
  linarith only [hn, hpos, congrArg (fun x => x * z.re * Complex.normSq V) hs]

private theorem bound_add_ne {P Q z : ℂ} {s c : ℝ} (h : Bound z.re s P Q)
    (hx : 0 ≤ z.re) (hc : 0 ≤ c) (hp : P ≠ 0) : P + c * z * ((P + Q) / 2) ≠ 0 := by
  intro he
  let U := P + Q
  have hu : U ≠ 0 := by
    intro h0
    exact hp (by rw [show P + Q = 0 from h0, zero_div, mul_zero, add_zero] at he; exact he)
  have hw : (P * conj U).re = -(c * z.re * Complex.normSq U / 2) := by
    have hw' : P * conj U = -(c * z * (Complex.normSq U : ℂ) / 2) := by
      rw [← Complex.mul_conj, eq_neg_of_add_eq_zero_left he]
      change -(c * z * (U / 2)) * conj U = _
      ring
    rw [hw']
    simp [Complex.div_ofNat_re]
  have hq : Complex.normSq Q = Complex.normSq (P - U) := by
    rw [show P - U = -Q by dsimp [U]; ring, Complex.normSq_neg]
  have hn := h.2.2.1
  rw [hq, Complex.normSq_sub, hw] at hn
  have hpos := Complex.normSq_pos.mpr hu
  linarith only [hn, hpos, mul_nonneg (mul_nonneg hc hx) hpos.le]

private theorem stable_eval_ne {p : ℝ[X]} (h : IsHurwitzPoly p) {z : ℂ} (hx : 0 ≤ z.re) :
    atC p z ≠ 0 := fun he => (h.2 z he).not_ge hx

private theorem routh_step {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n + 1)
    (ha : 0 < p.coeff (n + 1)) (hb : 0 < p.coeff n) {c : ℝ}
    (hc : p.coeff (n + 1) = c * p.coeff n) :
    IsHurwitzPoly p ↔ IsHurwitzPoly (reduced n p c) := by
  obtain ⟨hd, he⟩ := reduced_degree hp hb hc
  have hcpos := pos_of_mul_pos_left (hc ▸ ha : 0 < c * p.coeff n) hb.le
  constructor
  · intro h
    have hs : -(lifted p).roots.sum.re * c = 1 := by
      apply mul_right_cancel₀ hb.ne'
      rw [one_mul, mul_assoc, ← hc, mul_comm, ← sum_roots_coeff hp]
    refine ⟨fun e => hb.ne' (by rw [← he, e, coeff_zero]), fun z hz => ?_⟩
    by_contra! hx
    change atC (reduced n p c) z = 0 at hz
    rw [reduced_eval] at hz
    exact bound_sub_ne (bound_poly hp h hx) hs (stable_eval_ne h hx) hz
  · intro h
    refine ⟨fun e => ha.ne' (by rw [e, coeff_zero]), fun z hz => ?_⟩
    by_contra! hx
    change atC p z = 0 at hz
    rw [recover_eval n p c] at hz
    exact bound_add_ne (bound_poly hd h hx) hx hcpos.le (stable_eval_ne h hx) hz

/-- Stodola's coefficient positivity for an arbitrary positive leading coefficient. -/
theorem isHurwitzPoly_coeff_pos_of_leadingCoeff_pos {p : ℝ[X]} (hl : 0 < p.leadingCoeff)
    (h : IsHurwitzPoly p) {i : ℕ} (hi : i ≤ p.natDegree) : 0 < p.coeff i := by
  have hc : IsHurwitzPoly (C p.leadingCoeff⁻¹) := by
    simp [IsHurwitzPoly, h.1, IsRoot]
  have ht := isHurwitzPoly_coeff_pos_of_monic (monic_mul_leadingCoeff_inv h.1)
    (isHurwitzPoly_mul_iff.mpr ⟨h, hc⟩) (k := i)
    (by rw [natDegree_mul_leadingCoeff_inv _ h.1]; exact hi)
  rw [coeff_mul_C] at ht
  exact pos_of_mul_pos_left ht (inv_nonneg.mpr hl.le)

/-- The first minor is the coefficient immediately below the leading term. -/
theorem hurwitzMinor_one (n : ℕ) (p : ℝ[X]) :
    hurwitzMinor (n + 1) p 1 = p.coeff n := by
  rw [minor_eq (by omega), minor, det_fin_one]
  simp [rows, nextRow, down]

private theorem all_minors {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (ha : 0 < p.coeff n) :
    IsHurwitzPoly p ↔ ∀ k < n, 0 < hurwitzMinor n p (k + 1) := by
  induction n generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero hp
    constructor
    · intro _ k hk
      omega
    · intro _
      rw [he]
      simp [IsHurwitzPoly, IsRoot, ha.ne']
  | succ n ih =>
    have hb : IsHurwitzPoly p → 0 < p.coeff n := fun h =>
      isHurwitzPoly_coeff_pos_of_leadingCoeff_pos (by rwa [leadingCoeff, hp]) h (by omega)
    by_cases h : 0 < p.coeff n
    · let c := p.coeff (n + 1) / p.coeff n
      have hc : p.coeff (n + 1) = c * p.coeff n := (div_mul_cancel₀ _ h.ne').symm
      obtain ⟨hd, he⟩ := reduced_degree hp h hc
      rw [routh_step hp ha h hc, ih hd (by rwa [he])]
      constructor
      · rintro hm (_ | k) hk
        · rwa [hurwitzMinor_one]
        · rw [minor_reduced hc (by omega)]
          exact mul_pos h (hm k (by omega))
      · intro hm k hk
        have hx := hm (k + 1) (by omega)
        rw [minor_reduced hc (by omega)] at hx
        exact pos_of_mul_pos_right hx h.le
    · refine iff_of_false (mt hb h) (fun hm => h ?_)
      simpa only [Nat.zero_add, hurwitzMinor_one] using hm 0 (Nat.succ_pos n)

/-- Routh–Hurwitz for every degree, with a positive leading coefficient. -/
theorem routhHurwitz_iff {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (hl : 0 < p.leadingCoeff) :
    IsHurwitzPoly p ↔ ∀ k : Fin n, 0 < hurwitzMinor n p (k.val + 1) := by
  rw [all_minors hp (by simpa only [leadingCoeff, hp] using hl)]
  exact ⟨fun h k => h k.val k.isLt, fun h k hk => h ⟨k, hk⟩⟩

/-- The monic Routh–Hurwitz criterion, including the constant polynomial one. -/
theorem routhHurwitz_iff_of_monic {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (hm : p.Monic) :
    IsHurwitzPoly p ↔ ∀ k : Fin n, 0 < hurwitzMinor n p (k.val + 1) :=
  routhHurwitz_iff hp (by rw [hm.leadingCoeff]; exact zero_lt_one)

private theorem stable_of_excludes {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n)
    (ha : ∀ i ≤ n, 0 < p.coeff i)
    (he : ∀ z : ℂ, 0 ≤ z.re → z.im ≠ 0 → atC p z ≠ 0) : IsHurwitzPoly p := by
  have h0 := ha 0 (Nat.zero_le _)
  refine ⟨fun e => h0.ne' (by rw [e, coeff_zero]), fun z hz => ?_⟩
  by_contra! hx
  by_cases hy : z.im = 0
  · have hr : 0 < p.eval z.re := by
      rw [eval_eq_sum_range, hp]
      refine Finset.sum_pos' (fun i hi => mul_nonneg (ha i ?_).le (pow_nonneg hx _))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simpa using h0⟩
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have ez : z = (algebraMap ℝ ℂ) z.re := Complex.ext rfl hy
    apply hr.ne'
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← Complex.coe_algebraMap, ← eval_map_apply, ← ez]
    exact hz
  · exact he z hx hy hz

/-- Liénard–Chipart with the even orders 2, 4, ... of the Hurwitz minors. -/
theorem lienardChipart_even {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (hl : 0 < p.leadingCoeff) :
    IsHurwitzPoly p ↔ (∀ i ≤ n, 0 < p.coeff i) ∧
      ∀ k : Fin n, Even (k.val + 1) → 0 < hurwitzMinor n p (k.val + 1) := by
  constructor
  · intro h
    exact ⟨fun _ hi => isHurwitzPoly_coeff_pos_of_leadingCoeff_pos hl h (by omega),
      fun k _ => (routhHurwitz_iff hp hl).mp h k⟩
  rintro ⟨ha, hm⟩
  have he (k : ℕ) (hk : k < n / 2) : 0 < hurwitzMinor n p (2 * k + 2) :=
    hm ⟨2 * k + 1, by omega⟩ (Nat.even_iff.mpr (by dsimp; omega))
  apply stable_of_excludes hp ha
  intro z hx hy
  simpa using even_excludes hp (ha n le_rfl) he hx hy 0 le_rfl

/-- Liénard–Chipart with the odd orders 1, 3, ... of the Hurwitz minors. -/
theorem lienardChipart_odd {n : ℕ} {p : ℝ[X]} (hp : p.natDegree = n) (hl : 0 < p.leadingCoeff) :
    IsHurwitzPoly p ↔ (∀ i ≤ n, 0 < p.coeff i) ∧
      ∀ k : Fin n, Odd (k.val + 1) → 0 < hurwitzMinor n p (k.val + 1) := by
  constructor
  · intro h
    exact ⟨fun _ hi => isHurwitzPoly_coeff_pos_of_leadingCoeff_pos hl h (by omega),
      fun k _ => (routhHurwitz_iff hp hl).mp h k⟩
  rintro ⟨ha, hm⟩
  cases n with
  | zero => exact (routhHurwitz_iff hp hl).mpr fun k => Fin.elim0 k
  | succ n =>
    let c := p.coeff (n + 1) / p.coeff n
    have hb := ha n (by omega)
    have hc : p.coeff (n + 1) = c * p.coeff n := (div_mul_cancel₀ _ hb.ne').symm
    obtain ⟨hd, he⟩ := reduced_degree hp hb hc
    have hm' (k : ℕ) (hk : k < n / 2) : 0 < hurwitzMinor n (reduced n p c) (2 * k + 2) := by
      have hx : 0 < hurwitzMinor (n + 1) p (2 * k + 2 + 1) :=
        hm ⟨2 * k + 2, by omega⟩ (Nat.odd_iff.mpr (by dsimp; omega))
      rw [minor_reduced hc (by omega)] at hx
      exact pos_of_mul_pos_right hx hb.le
    apply stable_of_excludes hp ha
    intro z hx hy
    rw [recover_eval n p c z]
    exact even_excludes hd (by rwa [he]) hm' hx hy c (div_pos (ha _ le_rfl) hb).le

/-- Expansion along the final column, in every positive degree. -/
theorem hurwitzMinor_last (n : ℕ) (p : ℝ[X]) :
    hurwitzMinor (n + 1) p (n + 1) = p.coeff 0 * hurwitzMinor (n + 1) p n := by
  rw [hurwitzMinor, dite_eq_left le_rfl, hurwitzMinor, dite_eq_left (Nat.le_succ n),
    det_succ_column _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.succAbove_last, Fin.val_last, (show Even (n + n) from ⟨n, rfl⟩).neg_one_pow, one_mul]
    have he : hurwitzMatrix (n + 1) p (Fin.last n) (Fin.last n) = p.coeff 0 := by
      unfold hurwitzMatrix
      rw [Fin.val_last, ite_eq_left (by omega), down, ite_eq_left (by omega),
        show n + 1 - (2 * n + 1 - n) = 0 by omega]
    rw [submatrix_apply]
    change hurwitzMatrix (n + 1) p (Fin.last n) (Fin.last n) * _ = _
    rw [he]
    rfl
  · intro i _ hi
    have hi' : i.val ≠ n := fun h => hi (Fin.ext h)
    have he : hurwitzMatrix (n + 1) p i (Fin.last n) = 0 := by
      unfold hurwitzMatrix down
      simp only [Fin.val_last]
      split_ifs <;> first | rfl | omega
    rw [submatrix_apply]
    change _ * hurwitzMatrix (n + 1) p i (Fin.last n) * _ = _
    rw [he, mul_zero, zero_mul]
  · simp

/-- The order-one determinant in degree one. -/
theorem hurwitzMinor_deg1 (p : ℝ[X]) : hurwitzMinor 1 p 1 = p.coeff 0 :=
  hurwitzMinor_one 0 p

/-- Both leading determinants in degree two. -/
theorem hurwitzMinor_deg2 (p : ℝ[X]) :
    hurwitzMinor 2 p 1 = p.coeff 1 ∧
    hurwitzMinor 2 p 2 = p.coeff 0 * p.coeff 1 := by
  exact ⟨hurwitzMinor_one 1 p, by rw [hurwitzMinor_last 1, hurwitzMinor_one]⟩

/-- The three determinants in degree three, without monic normalization. -/
theorem hurwitzMinor_deg3 (p : ℝ[X]) :
    hurwitzMinor 3 p 1 = p.coeff 2 ∧
    hurwitzMinor 3 p 2 = p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0 ∧
    hurwitzMinor 3 p 3 = p.coeff 0 * (p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0) := by
  have h₂ : hurwitzMinor 3 p 2 = p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0 := by
    rw [hurwitzMinor, dite_eq_left (by decide), det_fin_two]
    norm_num [hurwitzMatrix, down, mul_comm]
  exact ⟨hurwitzMinor_one 2 p, h₂, by rw [hurwitzMinor_last 2, h₂]⟩

/-- The four determinants in degree four, without monic normalization. -/
theorem hurwitzMinor_deg4 (p : ℝ[X]) :
    hurwitzMinor 4 p 1 = p.coeff 3 ∧
    hurwitzMinor 4 p 2 = p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1 ∧
    hurwitzMinor 4 p 3 = p.coeff 3 * p.coeff 2 * p.coeff 1 -
      (p.coeff 4 * p.coeff 1 ^ 2 + p.coeff 3 ^ 2 * p.coeff 0) ∧
    hurwitzMinor 4 p 4 = p.coeff 0 * (p.coeff 3 * p.coeff 2 * p.coeff 1 -
      (p.coeff 4 * p.coeff 1 ^ 2 + p.coeff 3 ^ 2 * p.coeff 0)) := by
  have h₂ : hurwitzMinor 4 p 2 = p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1 := by
    rw [hurwitzMinor, dite_eq_left (by decide), det_fin_two]
    norm_num [hurwitzMatrix, down, mul_comm]
  have h₃ : hurwitzMinor 4 p 3 = p.coeff 3 * p.coeff 2 * p.coeff 1 -
      (p.coeff 4 * p.coeff 1 ^ 2 + p.coeff 3 ^ 2 * p.coeff 0) := by
    rw [hurwitzMinor, dite_eq_left (by decide), det_fin_three]
    norm_num [hurwitzMatrix, down]
    ring
  exact ⟨hurwitzMinor_one 3 p, h₂, h₃, by rw [hurwitzMinor_last 3, h₃]⟩

/-- Degree-one specialization of the general determinant criterion. -/
theorem routhHurwitz_deg1_of_minors (a₀ : ℝ) : IsHurwitzPoly (X + C a₀) ↔ 0 < a₀ := by
  have hm := isMonicOfDegree_X_add_one a₀
  rw [routhHurwitz_iff_of_monic hm.natDegree_eq hm.monic]
  simp [hurwitzMinor_deg1]

/-- Degree-two specialization of the general determinant criterion. -/
theorem routhHurwitz_deg2_of_minors (a₁ a₀ : ℝ) :
    IsHurwitzPoly (X ^ 2 + C a₁ * X + C a₀) ↔ 0 < a₁ ∧ 0 < a₀ := by
  have hm := isMonicOfDegree_add_add_two a₁ a₀
  rw [routhHurwitz_iff_of_monic hm.natDegree_eq hm.monic, Fin.forall_fin_two]
  have he := hurwitzMinor_deg2 (X ^ 2 + C a₁ * X + C a₀)
  norm_num [he.1, he.2, coeff_X_pow, coeff_C]
  intro h
  exact mul_pos_iff_of_pos_right h

/-- Degree three follows by retaining only the second determinant. -/
theorem routhHurwitz_deg3_of_minors (a₂ a₁ a₀ : ℝ) :
    IsHurwitzPoly (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔
      0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ := by
  let p := X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have hm : IsMonicOfDegree p 3 := by
    apply IsMonicOfDegree.add_right
    · apply IsMonicOfDegree.add_right
      · apply (isMonicOfDegree_X_pow ℝ 3).add_right
        exact (natDegree_C_mul_le ..).trans_lt (by simp)
      · exact (natDegree_C_mul_le ..).trans_lt (by simp)
    · simp
  have hd : (∀ k : Fin 3, Even (k.val + 1) → 0 < hurwitzMinor 3 p (k.val + 1)) ↔
      0 < hurwitzMinor 3 p 2 := by
    refine ⟨fun h => h 1 (by decide), fun h k hk => ?_⟩
    rw [Nat.even_iff] at hk
    rwa [show k.val + 1 = 2 by omega]
  have hc : (∀ i ≤ 3, 0 < p.coeff i) ↔ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ := by
    constructor
    · intro h
      simpa [p, coeff_X_pow, coeff_C] using
        And.intro (h 2 (by decide)) (And.intro (h 1 (by decide)) (h 0 (by decide)))
    · rintro ⟨h₂, h₁, h₀⟩ i hi
      interval_cases i <;> simp [p, coeff_X_pow, coeff_C, h₂, h₁, h₀]
  rw [lienardChipart_even hm.natDegree_eq (by simp [hm.monic.leadingCoeff]), hd, hc,
    (hurwitzMinor_deg3 p).2.1, sub_pos]
  norm_num [p, coeff_X_pow, coeff_C, and_assoc]

/-- Degree four follows from the odd-order Liénard–Chipart criterion. -/
theorem routhHurwitz_deg4_of_minors (a₃ a₂ a₁ a₀ : ℝ) :
    IsHurwitzPoly (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  let p := X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have hm : IsMonicOfDegree p 4 := by
    apply IsMonicOfDegree.add_right
    · apply IsMonicOfDegree.add_right
      · apply IsMonicOfDegree.add_right
        · apply (isMonicOfDegree_X_pow ℝ 4).add_right
          exact (natDegree_C_mul_le ..).trans_lt (by simp)
        · exact (natDegree_C_mul_le ..).trans_lt (by simp)
      · exact (natDegree_C_mul_le ..).trans_lt (by simp)
    · simp
  have hd : (∀ k : Fin 4, Odd (k.val + 1) → 0 < hurwitzMinor 4 p (k.val + 1)) ↔
      0 < hurwitzMinor 4 p 1 ∧ 0 < hurwitzMinor 4 p 3 := by
    refine ⟨fun h => ⟨h 0 (by decide), h 2 (by decide)⟩, fun h k hk => ?_⟩
    rw [Nat.odd_iff] at hk
    rcases show k.val + 1 = 1 ∨ k.val + 1 = 3 by omega with he | he
    · rw [he]; exact h.1
    · rw [he]; exact h.2
  have hc : (∀ i ≤ 4, 0 < p.coeff i) ↔ 0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ := by
    constructor
    · intro h
      simpa [p, coeff_X_pow, coeff_C] using
        And.intro (h 3 (by decide)) (And.intro (h 2 (by decide))
          (And.intro (h 1 (by decide)) (h 0 (by decide))))
    · rintro ⟨h₃, h₂, h₁, h₀⟩ i hi
      interval_cases i <;> simp [p, coeff_X_pow, coeff_C, h₃, h₂, h₁, h₀]
  rw [lienardChipart_odd hm.natDegree_eq (by simp [hm.monic.leadingCoeff]), hd, hc,
    (hurwitzMinor_deg4 p).1, (hurwitzMinor_deg4 p).2.2.1, sub_pos]
  norm_num [p, coeff_X_pow, coeff_C, and_assoc]
  exact fun h _ _ _ _ => h

end

end ControlPaperLib.Foundations
