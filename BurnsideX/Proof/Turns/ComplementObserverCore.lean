module

public import BurnsideX.Proof.Turns.FamilySideBounds
public import BurnsideX.Proof.Turns.MarkedCore

/-! # A fixed central mark in an initially processed complementary side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The original μ=n−123 upper bound leaves strictly more than 93 periods
in its actual complement, after the full thirty-period correction allowance. -/
theorem initial_complement_length_gt_ninetythree (n d u v : ℕ) (hn : 123 ≤ n)
    (hu : u ≤ (n - 123) * d) (hbudget : (n - 30) * d < u + v) : 93 * d < v := by
  have hsplit : (n - 30) * d = (n - 123) * d + 93 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hsplit] at hbudget
  omega

end BurnsideX.Proof
