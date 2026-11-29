module

public import Mathlib.Algebra.Order.Field.Rat

/-! # A scan bound from its first three periodic rows

The terminal need not be assumed to lie in the periodic window.  The
right-neighbour bound and the first low threshold force it into that window.
The statement is independent of the nesting parameter and the rank objects.
-/

@[expose] public section

namespace BurnsideX.Proof

/-- With a high first threshold, a low second or third threshold, and three
homogeneous local rows, a successful scan has at most two rows.  Only the
terminal test at row three is needed; no assumption about later tables or
the location of the eventual terminal is made. -/
theorem initial_periodic_scan_length_le_two
    (cost : Bool → Bool → Bool → ℚ) (low gap : ℚ)
    (t : ℕ) (g : ℕ → Bool) (threshold : ℕ → ℚ)
    (hGap : 0 ≤ gap)
    (hUnique : ∀ l o q l' o' q', low < cost l o q →
      low < cost l' o' q' → o = o')
    (hRight : ∀ l o q, cost l o (!q) ≤ cost l o q + gap)
    (hBounds : ∀ q, 1 ≤ q → q ≤ 3 → q ≤ t →
      low ≤ threshold q ∧ threshold q ≤ low + gap)
    (hFirst : threshold 1 = low + gap)
    (hDrop : threshold 2 = low ∨ threshold 3 = low)
    (hInitial : ∀ q, cost (g 0) (g 1) q ≤ cost (g 1) (g 1) q)
    (hRows : ∀ q, 1 ≤ q → q ≤ 3 → q < t →
      cost (g (q - 1)) (g q) (g (q + 1)) ≤ threshold q ∧
        threshold q < cost (g (q - 1)) (g q) (!(g (q + 1))))
    (hTerminalThree : t = 3 → ∀ q, cost (g 2) (g 3) q ≤ threshold 3) :
    t ≤ 2 := by
  apply Nat.le_of_not_gt
  intro ht
  have h12 : 1 ≤ 2 := Nat.le_succ 1
  have h13 : 1 ≤ 3 := h12.trans (Nat.le_succ 2)
  have h23 : 2 ≤ 3 := Nat.le_succ 2
  have h1t : 1 < t := Nat.lt_of_le_of_lt h12 ht
  have h3t : 3 ≤ t := ht
  have hRowOne := hRows 1 (Nat.le_refl 1) h13 h1t
  have hRowTwo := hRows 2 h12 h23 ht
  have hFirstHigh : low < cost (g 0) (g 1) (!(g 2)) :=
    lt_of_le_of_lt (hBounds 1 (Nat.le_refl 1) h13 h1t.le).1 hRowOne.2
  have hSecondHigh : low < cost (g 1) (g 2) (!(g 3)) :=
    lt_of_le_of_lt (hBounds 2 h12 h23 ht.le).1 hRowTwo.2
  have hSecond : g 2 = g 1 := hUnique (g 1) (g 2) (!(g 3))
    (g 0) (g 1) (!(g 2)) hSecondHigh hFirstHigh
  have hOpposite : low + gap < cost (g 1) (g 1) (!(g 1)) := by
    have h := hRowOne.2
    rw [hFirst, hSecond] at h
    exact lt_of_lt_of_le h (hInitial (!(g 1)))
  have hSame : low < cost (g 1) (g 1) (g 1) := by
    have h := hRowOne.2
    rw [hFirst, hSecond] at h
    have hSpread := hRight (g 0) (g 1) (g 1)
    exact lt_of_lt_of_le (lt_of_add_lt_add_right (h.trans_le hSpread))
      (hInitial (g 1))
  have hAll (q : Bool) : low < cost (g 1) (g 1) q := by
    by_cases hq : q = g 1
    · rw [hq]
      exact hSame
    · rw [Bool.eq_not_of_ne hq]
      exact lt_of_le_of_lt (le_add_of_nonneg_right hGap) hOpposite
  have hCurrentTwo := hRowTwo.1
  rw [hSecond] at hCurrentTwo
  have hThird : g 3 = g 1 := by
    by_cases h : g 3 = g 1
    · exact h
    · rw [Bool.eq_not_of_ne h] at hCurrentTwo
      exact False.elim ((not_lt_of_ge
        (hCurrentTwo.trans (hBounds 2 h12 h23 ht.le).2)) hOpposite)
  have hTwoAbove : low < threshold 2 := (hAll (g 3)).trans_le hCurrentTwo
  have hThirdLow : threshold 3 = low := by
    cases hDrop with
    | inl h => exact False.elim ((ne_of_lt hTwoAbove) h.symm)
    | inr h => exact h
  by_cases hLong : 3 < t
  · have h := (hRows 3 h13 (Nat.le_refl 3) hLong).1
    rw [hSecond, hThird, hThirdLow] at h
    exact (not_lt_of_ge h) (hAll (g 4))
  · have hEq : t = 3 := Nat.le_antisymm (Nat.le_of_not_gt hLong) h3t
    have h := hTerminalThree hEq (g 1)
    rw [hSecond, hThird, hThirdLow] at h
    exact (not_lt_of_ge h) hSame

/-- An overlap-free binary sequence whose first bit is high has a low bit
at its second or third position. -/
theorem initial_low_of_overlap_free
    (sequence : ℕ → Bool) (hFirst : sequence 1 = true)
    (hOverlap : ∀ start period, 0 < period → ∃ j, j ≤ period ∧
      sequence (start + j) ≠ sequence (start + period + j)) :
    sequence 2 = false ∨ sequence 3 = false := by
  by_cases hTwo : sequence 2 = false
  · exact Or.inl hTwo
  have hTwoTrue : sequence 2 = true := Bool.eq_true_of_not_eq_false hTwo
  obtain ⟨j, hj, hne⟩ := hOverlap 1 1 (Nat.succ_pos 0)
  have hCases : j = 0 ∨ j = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hj
  cases hCases with
  | inl h =>
    subst j
    exact False.elim (hne (hFirst.trans hTwoTrue.symm))
  | inr h =>
    subst j
    apply Or.inr
    apply Bool.eq_false_of_not_eq_true
    intro hThree
    exact hne (hTwoTrue.trans hThree.symm)

end BurnsideX.Proof
