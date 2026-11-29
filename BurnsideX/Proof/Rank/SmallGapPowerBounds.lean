module

public import ART.Word.PeriodicShiftCount
public import BurnsideX.Proof.Rank.PeriodicMarkerMiddleBudget
public import BurnsideX.Proof.Rank.DoublePeriodicMarkerBudget
public import ART.Word.EndpointLossCount
public import BurnsideX.Proof.Rank.GoodPeriodicMarkerEndpointLosses
public import BurnsideX.Proof.Rank.PeriodicMarkerSpan
public import ART.Word.SuffixRemainder
public import Mathlib.Data.Nat.ModEq
public import ART.Word.PeriodSymmetry

/-! # Corrected current-marker small-gap bound and its direct middle case -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A power lying in the actual two free caps and fractional middle has
exponent below six. No endpoint maximal occurrences are required here. -/
theorem RankFreePeriodicMiddleHypotheses.power_exponent_lt_six
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {F D z E : List (Fin m × Bool)}
    (h : RankFreePeriodicMiddleHypotheses m n s F D z E)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hrel : c ^ n ∈ relators n s) (hmarker : IsCyclicPowerSubword c a) (N : ℕ)
    (hpower : (List.replicate N a.toWord).flatten <:+: F) : N < 6 := by
  have hblocks : ∀ B ∈ [D, z, E],
      (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
        B <:+: (List.replicate K b.toWord).flatten) ∨
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: B) := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with hB | hB | hB
    · exact Or.inr (by rw [hB]; exact h.left)
    · rcases h.periodic with hz | ⟨b, K, hb, hz⟩
      · exact Or.inl ⟨c, 0, hrel, by rw [hB, hz]; exact List.infix_refl _⟩
      · exact Or.inl ⟨b, K, hb, by rw [hB]; exact hz⟩
    · exact Or.inr (by rw [hB]; exact h.right)
  have hwindow : (List.replicate N a.toWord).flatten <:+: [D, z, E].flatten := by
    simpa only [h.word, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc] using hpower
  exact power_exponent_lt_twice_marker_free_block_count m n hm hn hbound s hs hprev
    a c ha hcan hnot hrel hmarker N [D, z, E] (List.cons_ne_nil _ _) hblocks hwindow

end BurnsideX.Proof
