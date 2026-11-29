module

public import ART.Relators.Basic

/-! # Common prefixes at a variable nesting length -/

public section

namespace BurnsideX

open ART

/-- ART's non-nesting estimate with an arbitrary number of copies. The second bound
retains the gcd from Fine–Wilf. The proof also works when the exponent is smaller
than the chosen nesting length, since the entire first relator is then short. -/
theorem commonPrefix_lt_of_no_power_infix {m : ℕ} (t n : ℕ) (hn : 0 < n)
    (x y : FreeGroup (Fin m)) (hx : IsPrimitive x) (hy : IsPrimitive y)
    (hxcyc : FreeGroup.IsCyclicallyReduced x.toWord)
    (hycyc : FreeGroup.IsCyclicallyReduced y.toWord) (hxy : x ≠ y)
    (hno : ¬(List.replicate t x.toWord).flatten <:+: y.toWord)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < min ((t + 1) * x.toWord.length)
      (x.toWord.length + y.toWord.length - Nat.gcd x.toWord.length y.toWord.length) := by
  have hfw := common_prefix_length_lt_of_distinct_primitives x y hx hy hxcyc hycyc
    hxy n hn c hcx hcy
  refine lt_min ?_ hfw
  rw [Nat.add_mul, Nat.one_mul]
  have hxpos : 0 < x.toWord.length := List.length_pos_iff.mpr
    (fun h => hx.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  by_cases htn : t ≤ n
  · by_contra! hlong
    have hxpre := flatten_replicate_prefix x.toWord htn
    rw [← word_pow_of_cyclicallyReduced x hxcyc n] at hxpre
    have hlen : (List.replicate t x.toWord).flatten.length = t * x.toWord.length := by simp
    have hcx' := List.prefix_of_prefix_length_le hxpre hcx (by omega)
    have hypre := flatten_replicate_prefix y.toWord (show 1 ≤ n by omega)
    rw [← word_pow_of_cyclicallyReduced y hycyc n] at hypre
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hypre
    exact hno (List.prefix_of_prefix_length_le (hcx'.trans hcy) hypre (by omega)).isInfix
  · have hlen := hcx.length_le
    rw [word_pow_of_cyclicallyReduced x hxcyc n] at hlen
    have hbound := Nat.mul_le_mul_right x.toWord.length (Nat.le_of_lt (Nat.lt_of_not_ge htn))
    simp at hlen
    omega

/-- Every common prefix of powers of two distinct roots from the first two ART ranks
is shorter than a sixth of the first relator when the exponent is at least 96.
Only these first two ranks occur in this statement. -/
theorem initialRelators_six_mul_commonPrefix_lt {m n i j : ℕ}
    (hn : 96 ≤ n) (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2)
    (x y : FreeGroup (Fin m)) (hx : x ^ n ∈ relators n i) (hy : y ^ n ∈ relators n j)
    (hxy : x ≠ y)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    6 * c.length < (x ^ n).toWord.length := by
  obtain ⟨hxprim, hxcyc⟩ := root_properties_of_pow_mem_relators n i (by omega) (by omega) x hx
  obtain ⟨hyprim, hycyc⟩ := root_properties_of_pow_mem_relators n j (by omega) (by omega) y hy
  have hno : ¬(List.replicate 15 x.toWord).flatten <:+: y.toWord := by
    rcases hj with rfl | rfl
    · obtain ⟨a, ha, heq⟩ := (mem_relators_one_iff n _).mp hy
      have hya : y = a := pow_left_injective (by omega : n ≠ 0) heq
      have hxpos := List.length_pos_iff.mpr (fun h => hxprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
      intro h
      have hlen := h.length_le
      simp [hya, ha] at hlen
      omega
    · obtain ⟨a, _, _, heq, _, hfree⟩ := (mem_relators_two_iff n _).mp hy
      have hya : y = a := pow_left_injective (by omega : n ≠ 0) heq
      intro h
      exact hfree x hxcyc hxprim.ne_one ((isCyclicPowerSubword_iff x a).mpr
        ⟨0, by simpa only [List.rotate_zero, ← hya] using h⟩)
  have hsmall := (lt_min_iff.mp (commonPrefix_lt_of_no_power_infix 15 n (by omega)
    x y hxprim hyprim hxcyc hycyc hxy hno c hcx hcy)).1
  rw [word_pow_of_cyclicallyReduced x hxcyc n]
  have hlen : (List.replicate n x.toWord).flatten.length = n * x.toWord.length := by simp
  rw [hlen]
  have hlower := Nat.mul_le_mul_right x.toWord.length hn
  omega

end BurnsideX
