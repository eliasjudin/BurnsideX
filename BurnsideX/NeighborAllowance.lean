module

public import Mathlib.Algebra.Order.Field.Rat

/-! # Right-column certification bounds with an independent gap and reserve -/

public section

namespace BurnsideX.Estimates

/-- With a positive gap `epsilon` and independent marginal reserve `eta`,
the right-column floor and the marginal ceiling are compatible exactly when
the three contributions fit in the exponent budget. -/
theorem right_column_thresholds_iff_of_gap (n tau epsilon eta : ℚ) (hgap : 0 < epsilon) :
    (∃ lo hi : ℚ, n / 2 + tau + 3 * epsilon / 2 ≤ lo ∧ lo < hi ∧
      epsilon ≤ hi - lo ∧ hi ≤ n - eta) ↔ 2 * tau + 5 * epsilon + 2 * eta ≤ n := by
  let floor := n / 2 + tau + 3 * epsilon / 2
  have htwo : (0 : ℚ) < 2 := zero_lt_two
  have hthree_add_two : (3 : ℚ) + 2 = 5 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (3 : ℕ) + 2 = 5 from rfl))
  have htwice : (floor + epsilon + eta) * 2 = n + (2 * tau + 5 * epsilon + 2 * eta) := by
    simp only [floor, add_mul, div_mul_cancel₀ _ htwo.ne']
    rw [mul_comm tau 2, mul_comm epsilon 2, mul_comm eta 2,
      add_assoc (n + 2 * tau) (3 * epsilon) (2 * epsilon), ← add_mul,
      hthree_add_two,
      ← add_assoc n (2 * tau + 5 * epsilon) (2 * eta), ← add_assoc n (2 * tau) (5 * epsilon)]
  have hroom : floor + epsilon ≤ n - eta ↔ 2 * tau + 5 * epsilon + 2 * eta ≤ n := by
    rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right htwo, htwice,
      mul_two, add_le_add_iff_left]
  constructor
  · intro h
    obtain ⟨lo, hi, hlo, _, hgap', hhi⟩ := h
    have hsum : lo + epsilon ≤ hi := le_sub_iff_add_le'.mp hgap'
    have hlo' : floor + epsilon ≤ lo + epsilon := add_le_add hlo le_rfl
    exact hroom.mp ((hlo'.trans hsum).trans hhi)
  · intro hn
    refine ⟨floor, floor + epsilon, le_rfl, lt_add_of_pos_right floor hgap, ?_, hroom.mpr hn⟩
    rw [add_sub_cancel_left]

/-- Subtracting `delta` from the original gap saves `5 * delta` in the
numerical right-column bound, provided the resulting gap stays positive. -/
theorem right_column_thresholds_iff_of_gap_reduction (n tau eta delta : ℚ)
    (hgap : 0 < 2 * tau + 1 - delta) :
    (∃ lo hi : ℚ, n / 2 + tau + 3 * (2 * tau + 1 - delta) / 2 ≤ lo ∧ lo < hi ∧
      2 * tau + 1 - delta ≤ hi - lo ∧ hi ≤ n - eta) ↔
      2 * tau + 5 * (2 * tau + 1) + 2 * eta - 5 * delta ≤ n := by
  rw [right_column_thresholds_iff_of_gap n tau (2 * tau + 1 - delta) eta hgap,
    mul_sub, ← add_sub_assoc, sub_add_eq_add_sub]

/-- With marginal reserve `3 * tau + 1 + 4 * epsilon`, the exponent
budget is `8 * tau + 13 * epsilon + 2`. Its use in a certification run
requires the geometric estimates at the chosen gap. -/
theorem right_column_thresholds_iff_of_eligibility_reserve (n tau epsilon : ℚ)
    (hgap : 0 < epsilon) :
    (∃ lo hi : ℚ, n / 2 + tau + 3 * epsilon / 2 ≤ lo ∧ lo < hi ∧
      epsilon ≤ hi - lo ∧ hi ≤ n - (3 * tau + 1 + 4 * epsilon)) ↔
      8 * tau + 13 * epsilon + 2 ≤ n := by
  have htwo_mul_three : (2 : ℚ) * 3 = 6 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (2 : ℕ) * 3 = 6 from rfl))
  have htwo_mul_four : (2 : ℚ) * 4 = 8 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (2 : ℕ) * 4 = 8 from rfl))
  have htwo_add_six : (2 : ℚ) + 6 = 8 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (2 : ℕ) + 6 = 8 from rfl))
  have hfive_add_eight : (5 : ℚ) + 8 = 13 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (5 : ℕ) + 8 = 13 from rfl))
  have hcost : 2 * tau + 5 * epsilon + 2 * (3 * tau + 1 + 4 * epsilon) =
      8 * tau + 13 * epsilon + 2 := by
    calc
      _ = (2 * tau + 5 * epsilon) + ((6 * tau + 2) + 8 * epsilon) := by
        rw [mul_add, mul_add, mul_one, ← mul_assoc (2 : ℚ) 3, ← mul_assoc (2 : ℚ) 4,
          htwo_mul_three, htwo_mul_four]
      _ = ((2 * tau + 6 * tau) + (5 * epsilon + 8 * epsilon)) + 2 := by
        rw [add_right_comm (6 * tau) (2 : ℚ) (8 * epsilon), ← add_assoc, add_add_add_comm]
      _ = _ := by rw [← add_mul, ← add_mul, htwo_add_six, hfive_add_eight]
  rw [right_column_thresholds_iff_of_gap n tau epsilon (3 * tau + 1 + 4 * epsilon) hgap, hcost]

end BurnsideX.Estimates
