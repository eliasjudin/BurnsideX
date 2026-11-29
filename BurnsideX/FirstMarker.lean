module

public import Mathlib.Order.Interval.Finset.Nat

/-! # Seven-period cut room from the placement of the first marker -/

public section

namespace BurnsideX

/-- A cut with three or four completed marks leaves two periods on each
side, provided the first mark starts at or after the lower endpoint and
finishes within the first original period. -/
theorem periodic_marker_cut_has_room_of_seven
    (N M originalStart phaseStart period marker low cut : ℕ)
    (hN : 7 ≤ N) (hM : 5 ≤ M)
    (hStart : originalStart ≤ phaseStart) (hLow : low ≤ phaseStart)
    (hFirst : phaseStart + marker ≤ originalStart + period) (hMarker : 0 < marker)
    (hFew : ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)).card ≤ 4)
    (hMany : 3 ≤ ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)).card) :
    originalStart + 2 * period < cut ∧ cut < originalStart + (N - 2) * period := by
  let marks := (Finset.range M).filter (fun k =>
    low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)
  constructor
  · apply Nat.lt_of_not_ge
    intro hCut
    have hSubset : marks ⊆ Finset.range 2 := by
      intro k hk
      apply Finset.mem_range.mpr
      apply Nat.lt_of_not_ge
      intro hkLarge
      have hStartBound : originalStart + 2 * period ≤ phaseStart + k * period :=
        Nat.add_le_add hStart (Nat.mul_le_mul_right period hkLarge)
      have hEnd : originalStart + 2 * period < phaseStart + k * period + marker :=
        hStartBound.trans_lt (Nat.lt_add_of_pos_right hMarker)
      have hEndBound := (Finset.mem_filter.mp hk).2.2
      exact (not_lt_of_ge (hEndBound.trans hCut)) hEnd
    have hCard : marks.card ≤ 2 := by
      simpa only [Finset.card_range] using Finset.card_le_card hSubset
    exact Nat.not_succ_le_self 2 (hMany.trans hCard)
  · apply Nat.lt_of_not_ge
    intro hCut
    have hPeriods : 5 ≤ N - 2 := Nat.le_sub_of_add_le hN
    have hBoundary : originalStart + 5 * period ≤ cut :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right period hPeriods) originalStart).trans hCut
    have hSubset : Finset.range 5 ⊆ marks := by
      intro k hk
      have hkFive : k < 5 := Finset.mem_range.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkFive.trans_le hM), ?_, ?_⟩
      · exact hLow.trans (Nat.le_add_right phaseStart (k * period))
      · calc
          phaseStart + k * period + marker = (phaseStart + marker) + k * period :=
            add_right_comm _ _ _
          _ ≤ (originalStart + period) + 4 * period :=
            Nat.add_le_add hFirst (Nat.mul_le_mul_right period (Nat.le_of_lt_succ hkFive))
          _ = originalStart + (1 * period + 4 * period) := by rw [Nat.one_mul, Nat.add_assoc]
          _ = originalStart + 5 * period := by rw [← Nat.add_mul]
          _ ≤ cut := hBoundary
    have hCard : 5 ≤ marks.card := by
      simpa only [Finset.card_range] using Finset.card_le_card hSubset
    exact Nat.not_succ_le_self 4 (hCard.trans hFew)

/-- At seven periods the right boundary cut can already occur with four
marks. The origin is zero, the period and marker lengths are one, and both
the phase start and lower endpoint are one. The first mark ends in the
second original period. -/
theorem seven_period_marker_cut_at_boundary :
    ((Finset.range (7 - 2)).filter (fun k =>
      1 ≤ 1 + k * 1 ∧ 1 + k * 1 + 1 ≤ (7 - 2) * 1)).card = 4 := by
  have hMarks : (Finset.range (7 - 2)).filter (fun k =>
      1 ≤ 1 + k * 1 ∧ 1 + k * 1 + 1 ≤ (7 - 2) * 1) = Finset.range 4 := by
    apply Finset.ext
    intro k
    have hEnd : 1 + k + 1 ≤ 5 ↔ k < 4 := by
      rw [Nat.add_comm 1 k, Nat.add_assoc k 1 1]
      change k + 2 ≤ 3 + 2 ↔ k < 4
      rw [Nat.add_le_add_iff_right, Nat.lt_succ_iff]
    simp only [show (7 : ℕ) - 2 = 5 from rfl, Finset.mem_filter, Finset.mem_range,
      Nat.mul_one, hEnd]
    exact ⟨fun h => h.2.2, fun hk =>
      ⟨hk.trans (Nat.lt_succ_self 4), Nat.le_add_right 1 k, hk⟩⟩
  rw [hMarks, Finset.card_range]

end BurnsideX
