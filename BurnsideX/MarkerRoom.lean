module

public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace BurnsideX

/-- Reflection may remove two copies of the original power and place the
selected phase up to two periods after its origin. The same small marker
count still leaves two full original periods on each side of the cut. -/
theorem periodic_marker_cut_has_room_of_ten
    (N M originalStart phaseStart period marker low cut : ℕ)
    (hN : 10 ≤ N) (hM : N - 2 ≤ M)
    (hStart : originalStart ≤ phaseStart) (hPhase : phaseStart ≤ originalStart + 2 * period)
    (hMarker : 0 < marker) (hMarkerLength : marker ≤ period)
    (hLow : low < originalStart + 2 * period)
    (hFew : ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)).card ≤ 4)
    (hMany : 3 ≤ ((Finset.range M).filter (fun k =>
      low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)).card) :
    originalStart + 2 * period < cut ∧ cut < originalStart + (N - 2) * period := by
  classical
  constructor
  · by_contra hNot
    have hSubset : ((Finset.range M).filter (fun k =>
        low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)) ⊆
        Finset.range 2 := by
      intro k hk
      have hEnd := (Finset.mem_filter.mp hk).2.2
      apply Finset.mem_range.mpr
      by_contra hLarge
      have hMul := Nat.mul_le_mul_right period (show 2 ≤ k by omega)
      omega
    have hCard := Finset.card_le_card hSubset
    rw [Finset.card_range] at hCard
    omega
  · by_contra hNot
    have hpos : 0 < period := by omega
    have subset_window (b : ℕ) (hb : b ≤ 2)
        (hBegin : low ≤ phaseStart + b * period)
        (hEnd : phaseStart + b * period < originalStart + 3 * period) :
        Finset.Ico b (b + 5) ⊆ ((Finset.range M).filter (fun k =>
          low ≤ phaseStart + k * period ∧ phaseStart + k * period + marker ≤ cut)) := by
      intro k hk
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · exact hBegin.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
      · have hk' := Nat.mul_le_mul_right period (show k ≤ b + 4 by omega)
        have hfloor := Nat.mul_le_mul_right period (show 8 ≤ N - 2 by omega)
        rw [Nat.add_mul] at hk'
        omega
    obtain ⟨b, hb, hfirst, hlast⟩ : ∃ b ≤ 2, low ≤ phaseStart + b * period ∧
        phaseStart + b * period < originalStart + 3 * period := by
      by_cases hz : low ≤ phaseStart
      · exact ⟨0, by omega, by omega, by omega⟩
      by_cases ho : low ≤ phaseStart + period
      · exact ⟨1, by omega, by omega, by omega⟩
      exact ⟨2, by omega, by omega, by omega⟩
    have hCard := Finset.card_le_card (subset_window b hb hfirst hlast)
    rw [Nat.card_Ico] at hCard
    omega

/-- Nine ambient periods admit exactly four qualifying marks at the forbidden
right boundary, even with a nonempty marker spanning one whole period. -/
theorem nine_period_marker_cut_at_boundary :
    let N := 9
    let M := N - 2
    let period := 4
    let phaseStart := 1
    let low := 7
    let cut := (N - 2) * period
    low < 2 * period ∧ phaseStart ≤ 2 * period ∧
      ((Finset.range M).filter (fun k => low ≤ phaseStart + k * period ∧
        phaseStart + k * period + period ≤ cut)).card = 4 := by
  refine ⟨by omega, by omega, ?_⟩
  have hEq : (Finset.range (9 - 2)).filter
      (fun k => 7 ≤ 1 + k * 4 ∧ 1 + k * 4 + 4 ≤ (9 - 2) * 4) = {2, 3, 4, 5} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hEq]
  simp

/-- At eight periods there is a boundary cut with four qualifying marks
even when the selected phase starts exactly two periods after the origin. -/
theorem eight_period_marker_cut_at_boundary :
    let N := 8
    let M := N - 2
    let period := 1
    let phaseStart := 2
    let low := 1
    let cut := (N - 2) * period
    low < 2 * period ∧ phaseStart ≤ 2 * period ∧
      ((Finset.range M).filter (fun k => low ≤ phaseStart + k * period ∧
        phaseStart + k * period + period ≤ cut)).card = 4 := by
  refine ⟨by omega, by omega, ?_⟩
  have hEq : (Finset.range (8 - 2)).filter
      (fun k => 1 ≤ 2 + k * 1 ∧ 2 + k * 1 + 1 ≤ (8 - 2) * 1) = {0, 1, 2, 3} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hEq]
  simp

end BurnsideX
