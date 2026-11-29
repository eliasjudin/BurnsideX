module

public import ART.Word.OccurrenceContainment
public import ART.Word.PowerRemainder
public import Mathlib.Data.List.Chain
public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Seven-copy markers at an original period boundary

Rotating the literal period `(xy)^8 yx` to `(xy)^4 yx (xy)^4` places
a seven-copy `xy` marker across a period boundary. The same obstruction
occurs in the inverse orientation. The obstruction concerns literal words
and applies in particular to markers rooted in rank-two relators, whose
roots have length at least two. The owner and cut selection in ART use
additional hypotheses beyond these literal occurrences.
-/

@[expose] public section

namespace BurnsideX.MarkerSelection

/-- The displayed period with its original origin in the alternating run. -/
def period {α : Type} (x y : α) : List α :=
  (List.replicate 4 [x, y]).flatten ++ [y, x] ++ (List.replicate 4 [x, y]).flatten

private theorem alternatingSeven {α : Type} {x y : α} (hxy : x ≠ y) :
    ((List.replicate 7 [x, y]).flatten).IsChain (· ≠ ·) := by
  change [x, y, x, y, x, y, x, y, x, y, x, y, x, y].IsChain (· ≠ ·)
  simp only [List.isChain_cons_cons, List.IsChain.singleton]
  exact ⟨hxy, hxy.symm, hxy, hxy.symm, hxy, hxy.symm,
    hxy, hxy.symm, hxy, hxy.symm, hxy, hxy.symm, hxy, True.intro⟩

private theorem repeatedLettersInfix {α : Type} {x y : α} {u : List α}
    (hu : u.length = 14) (hinfix : u <:+: period x y) : [y, y, x, x] <:+: u := by
  obtain ⟨pre, post, hword⟩ := hinfix
  have hlen := congrArg List.length hword
  simp only [List.length_append, hu] at hlen
  change pre.length + 14 + post.length = 18 at hlen
  have hbefore : pre.length + 14 ≤ 18 :=
    (Nat.le_add_right (pre.length + 14) post.length).trans_eq hlen
  have hstart : pre.length ≤ 7 :=
    (Nat.le_of_add_le_add_right (show pre.length + 14 ≤ 4 + 14 from hbefore)).trans
      (show 4 ≤ 7 from Nat.le_add_right 4 3)
  have hend : 7 + 4 ≤ pre.length + u.length := by
    rw [hu]
    exact (show 11 ≤ 14 from Nat.le_add_right 11 3).trans (Nat.le_add_left 14 pre.length)
  exact ART.isInfix_of_literal_interval_containment (period x y)
    [x, y, x, y, x, y, x] [y, y, x, x] [y, x, y, x, y, x, y]
    pre u post rfl hword.symm hstart hend

/-- No seventh power of a root of length at least two fits inside one displayed period. -/
theorem no_marker_in_period {α : Type} {x y : α} (hxy : x ≠ y)
    {root : List α} (hroot : 2 ≤ root.length) :
    ¬ (List.replicate 7 root).flatten <:+: period x y := by
  intro hinfix
  have hlen := hinfix.length_le
  rw [ART.PowerRemainder.length_flatten_replicate] at hlen
  change 7 * root.length ≤ 18 at hlen
  have hle : root.length ≤ 2 := le_of_not_gt fun h => by
    have h21 : 21 ≤ 18 := (Nat.mul_le_mul_left 7 (Nat.succ_le_of_lt h)).trans hlen
    have h19 : 19 ≤ 21 := Nat.le_add_right 19 2
    exact Nat.not_succ_le_self 18 (h19.trans h21)
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (le_antisymm hle hroot)
  have hletters : [y, y, x, x] <:+: (List.replicate 7 [a, b]).flatten :=
    repeatedLettersInfix rfl hinfix
  by_cases hab : a = b
  · subst b
    have hall (z : α) (hz : z ∈ (List.replicate 7 [a, a]).flatten) : z = a := by
      obtain ⟨w, hw, hz⟩ := List.mem_flatten.mp hz
      rw [List.eq_of_mem_replicate hw] at hz
      simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hz
    have hx : x ∈ [y, y, x, x] :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact hxy ((hall x (hletters.subset hx)).trans
      (hall y (hletters.subset List.mem_cons_self)).symm)
  · exact (List.isChain_cons_cons.mp ((alternatingSeven hab).infix hletters)).1 rfl

/-- Both primitive two-letter roots give crossing markers, and neither gives
a marker contained in the first displayed period. -/
theorem crossing_markers {α : Type} {x y : α} (hxy : x ≠ y) :
    ((List.replicate 7 [x, y]).flatten <:+: period x y ++ period x y) ∧
    ((List.replicate 7 [y, x]).flatten <:+: period x y ++ period x y) ∧
    ¬ (List.replicate 7 [x, y]).flatten <:+: period x y ∧
    ¬ (List.replicate 7 [y, x]).flatten <:+: period x y := by
  refine ⟨?_, ?_, no_marker_in_period hxy le_rfl, no_marker_in_period hxy le_rfl⟩
  · exact ⟨[x, y, x, y, x, y, x, y, y, x],
      [x, y, y, x, x, y, x, y, x, y, x, y], rfl⟩
  · exact ⟨[x, y, x, y, x, y, x, y, y, x, x],
      [y, y, x, x, y, x, y, x, y, x, y], rfl⟩

/-- Inverting a displayed period exchanges the roles of the inverse letters. -/
theorem invRev_period {α : Type} (x y : α × Bool) :
    FreeGroup.invRev (period x y) =
      period (y.1, !y.2) (x.1, !x.2) := by
  rcases x with ⟨x, bx⟩
  rcases y with ⟨y, by'⟩
  rfl

/-- Reversing an oriented span also leaves its first displayed period without a marker. -/
theorem no_marker_in_inverse_period {α : Type} {x y : α × Bool} (hxy : x.1 ≠ y.1)
    {root : List (α × Bool)} (hroot : 2 ≤ root.length) :
    ¬ (List.replicate 7 root).flatten <:+: FreeGroup.invRev (period x y) := by
  rw [invRev_period]
  exact no_marker_in_period (x := (y.1, !y.2)) (y := (x.1, !x.2))
    (fun h => hxy (congrArg Prod.fst h).symm) hroot

end BurnsideX.MarkerSelection
