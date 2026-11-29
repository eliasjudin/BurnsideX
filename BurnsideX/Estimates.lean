module

public import BurnsideX.Certification
public import BurnsideX.NeighborAllowance

/-! # Integer bounds for the right-column certification thresholds -/

public section

namespace BurnsideX.Estimates

/-- The largest natural nesting length allowed by the right-column
certification thresholds is `(n - 15) / 34`, provided `15 ≤ n`. -/
theorem right_column_thresholds_iff_nat_optimizer (n tau : ℕ) (hn : 15 ≤ n) :
    (∃ lo hi : ℚ, (n : ℚ) / 2 + (tau : ℚ) + 3 * (2 * (tau : ℚ) + 1) / 2 ≤ lo ∧
      lo < hi ∧ 2 * (tau : ℚ) + 1 ≤ hi - lo ∧ hi ≤ (n : ℚ) - (11 * (tau : ℚ) + 5)) ↔
      tau ≤ (n - 15) / 34 := by
  rw [Certification.right_column_thresholds_iff _ _ (Nat.cast_nonneg tau)]
  calc
    34 * (tau : ℚ) + 15 ≤ (n : ℚ) ↔ 34 * tau + 15 ≤ n := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℚ) (m := 34 * tau + 15) (n := n))
    _ ↔ 34 * tau ≤ n - 15 := (Nat.le_sub_iff_add_le hn).symm
    _ ↔ tau ≤ (n - 15) / 34 := by
      rw [Nat.le_div_iff_mul_le (Nat.zero_lt_succ 33), Nat.mul_comm tau 34]

/-- At exponent 101 the right-column thresholds admit exactly the natural
nesting lengths at most two. -/
theorem right_column_thresholds_101_iff (tau : ℕ) :
    (∃ lo hi : ℚ, (101 : ℚ) / 2 + (tau : ℚ) + 3 * (2 * (tau : ℚ) + 1) / 2 ≤ lo ∧
      lo < hi ∧ 2 * (tau : ℚ) + 1 ≤ hi - lo ∧ hi ≤ (101 : ℚ) - (11 * (tau : ℚ) + 5)) ↔
      tau ≤ 2 := by
  simpa only [Nat.cast_ofNat] using
    (right_column_thresholds_iff_nat_optimizer 101 tau (Nat.le_add_right 15 86))

/-- At exponent 301 the right-column thresholds admit exactly the natural
nesting lengths at most eight. -/
theorem right_column_thresholds_301_iff (tau : ℕ) :
    (∃ lo hi : ℚ, (301 : ℚ) / 2 + (tau : ℚ) + 3 * (2 * (tau : ℚ) + 1) / 2 ≤ lo ∧
      lo < hi ∧ 2 * (tau : ℚ) + 1 ≤ hi - lo ∧ hi ≤ (301 : ℚ) - (11 * (tau : ℚ) + 5)) ↔
      tau ≤ 8 := by
  simpa only [Nat.cast_ofNat] using
    (right_column_thresholds_iff_nat_optimizer 301 tau (Nat.le_add_right 15 286))

end BurnsideX.Estimates
