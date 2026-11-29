module

public import BurnsideX.Proof.Rank.NestingSuccessorGluing
public import ART.Word.TallFractionLiteralMarker

/-! # Literal markers from actual native periodic fractions

These statements keep the given current relator root and its literal phase.
The marker occurs in the fixed word `a.toWord`, rather than in an unspecified
cyclic conjugate. For nesting fourteen, a fractional occurrence longer than
eighty-seven copies of its root supplies the literal twenty-eight-copy
marker needed for two adjacent fourteen-copy guards.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

/-- The actual rank-two construction supplies a literal marker of any
requested length once the given fractional occurrence exceeds the
three-window capacity. The rank-one-or-rank-two nesting alternative is
already discharged in `second_relator_overlap_lt_two_periods`. -/
theorem actual_rankTwo_literal_marker_of_tall_fraction {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n (canonical 1) (history τ n canonical 1) a)
    (hnot : a ^ n ∉ history τ n canonical 2)
    (hb : b ^ n ∈ relators τ n canonical 2)
    (N K count : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten)
    (hlong : 3 * ((count + 1) * b.toWord.length) < u.length) :
    (List.replicate count b.toWord).flatten <:+: a.toWord := by
  change CyclicCanonical τ n (canonical 1) (OneHistory n) a at hcan
  change a ^ n ∉ OneHistory n ∪ SecondRelators τ n (canonical 1) at hnot
  change b ^ n ∈ SecondRelators τ n (canonical 1) at hb
  rw [hone] at hcan hnot hb
  have hnotTwo : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n) := by
    intro hmem
    exact hnot (hmem.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  have hshort := second_relator_overlap_lt_two_periods hτ hn a b ha hcan hnotTwo hb
    N K u hua hub
  exact replicate_infix_period_of_long_short_fraction a.toWord b.toWord u
    N K count hua hub hshort.le hlong

/-- Every higher actual native stage supplies the same literal marker.
History rotation is derived from earlier extension laws; no independent
current-rank symmetry, extension, triangle, or canonical fixed-point law
is supplied. -/
theorem actual_successor_literal_marker_of_tall_fraction {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) (r : ℕ)
    (hext : ∀ i, i ≤ r + 2 →
      PeriodicExtension τ n (canonical i) (history τ n canonical i))
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n (canonical (r + 2))
      (history τ n canonical (r + 2)) a)
    (hnot : a ^ n ∉ history τ n canonical (r + 3))
    (hb : b ^ n ∈ relators τ n canonical (r + 3))
    (N K count : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten)
    (hlong : 3 * ((count + 1) * b.toWord.length) < u.length) :
    (List.replicate count b.toWord).flatten <:+: a.toWord := by
  have hrotate := rotated_primitive_pow_not_mem_actual_history hτ hn
    canonical hone (r + 2) (fun i hi => hext i (Nat.le_of_lt hi))
  have hshort := next_relator_overlap_lt_two_periods hτ hn
    (hext (r + 2) le_rfl) hrotate a b ha hcan hnot hb N K u hua hub
  exact replicate_infix_period_of_long_short_fraction a.toWord b.toWord u
    N K count hua hub hshort.le hlong

/-- Native fourteen, actual rank two, the original given current root,
and a literal marker in the original ambient period. -/
theorem actual_rankTwo_double_marker_fourteen {m n : ℕ} (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n)
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical 14 n (canonical 1) (history 14 n canonical 1) a)
    (hnot : a ^ n ∉ history 14 n canonical 2)
    (hb : b ^ n ∈ relators 14 n canonical 2)
    (N K : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten)
    (hlong : 87 * b.toWord.length < u.length) :
    (List.replicate 28 b.toWord).flatten <:+: a.toWord := by
  apply actual_rankTwo_literal_marker_of_tall_fraction (Nat.le_add_right 2 12)
    hn canonical hone a b ha hcan hnot hb N K 28 u hua hub
  simpa only [← Nat.mul_assoc] using hlong

/-- Native fourteen at every higher actual stage. This supplies the
phase-preserving twenty-eight-copy witness from preceding gluing laws. -/
theorem actual_successor_double_marker_fourteen {m n : ℕ} (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) (r : ℕ)
    (hext : ∀ i, i ≤ r + 2 →
      PeriodicExtension 14 n (canonical i) (history 14 n canonical i))
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical 14 n (canonical (r + 2))
      (history 14 n canonical (r + 2)) a)
    (hnot : a ^ n ∉ history 14 n canonical (r + 3))
    (hb : b ^ n ∈ relators 14 n canonical (r + 3))
    (N K : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten)
    (hlong : 87 * b.toWord.length < u.length) :
    (List.replicate 28 b.toWord).flatten <:+: a.toWord := by
  apply actual_successor_literal_marker_of_tall_fraction (Nat.le_add_right 2 12)
    hn canonical hone r hext a b ha hcan hnot hb N K 28 u hua hub
  simpa only [← Nat.mul_assoc] using hlong

end BurnsideX.Proof.Nesting
