module

public import Std

/-!
# An eight-period word in the second case of ART Lemma 7.18

The alphabet consists of two positive letters. Rank-two roots have length at
least two, so their eighth powers occupy at least sixteen positions. This file
checks the actual factorization, primitivity of the long period, and absence of
one or three such disjoint powers in the indicated intervals.
-/

@[expose] public section

namespace BurnsideX.PeriodicContext

/-- Literal concatenation of copies, with no boundary reduction. -/
def copies {α : Type} (w : List α) (k : Nat) : List α :=
  (List.replicate k w).flatten

private theorem length_copies {α : Type} (w : List α) (k : Nat) :
    (copies w k).length = k * w.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    change (w ++ copies w k).length = (k + 1) * w.length
    rw [List.length_append, ih, Nat.succ_mul, Nat.add_comm]

def alternating : List Bool := [false, true]
def block : List Bool := copies alternating 9
def junction : List Bool := [true, false]
def period : List Bool := block ++ junction

def leftSide : List Bool :=
  junction ++ block ++ junction ++ block ++ junction ++ block.take 5

def leftCap : List Bool := block.drop 5 ++ junction
def rightCap : List Bool := junction ++ block.take 13

def rightSide : List Bool :=
  block.drop 13 ++ junction ++ block ++ junction ++ block ++ junction

/-- The first, central, and last occurrences are all the same nine-period word. -/
theorem factorization :
    copies period 8 ++ block =
      block ++ leftSide ++ leftCap ++ block ++ rightCap ++ rightSide ++ block := by
  simp only [copies, period, leftSide, leftCap, rightCap, rightSide,
    List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rw [← List.append_assoc (block.take 5) (block.drop 5), List.take_append_drop,
    ← List.append_assoc (block.take 13) (block.drop 13), List.take_append_drop]

/-- The same flanks survive after extending the two outer occurrences to the
section's certification threshold, while keeping the eight periods in place. -/
theorem long_endpoint_factorization :
    copies alternating 34 ++ copies period 8 ++ block ++ copies alternating 34 =
      copies alternating 43 ++ leftSide ++ leftCap ++ block ++ rightCap ++
        rightSide ++ copies alternating 43 := by
  have hL : copies alternating 34 ++ block = copies alternating 43 := by
    simp only [copies, block, ← List.flatten_append, List.replicate_append_replicate]
  have hR : block ++ copies alternating 34 = copies alternating 43 := by
    simp only [copies, block, ← List.flatten_append, List.replicate_append_replicate]
  calc
    copies alternating 34 ++ copies period 8 ++ block ++ copies alternating 34 =
        copies alternating 34 ++ (copies period 8 ++ block) ++ copies alternating 34 := by
      simp only [List.append_assoc]
    _ = copies alternating 34 ++
          (block ++ leftSide ++ leftCap ++ block ++ rightCap ++ rightSide ++ block) ++
          copies alternating 34 := by rw [factorization]
    _ = (copies alternating 34 ++ block) ++ leftSide ++ leftCap ++ block ++ rightCap ++
          rightSide ++ (block ++ copies alternating 34) := by
      simp only [List.append_assoc]
    _ = _ := by rw [hL, hR]

theorem side_and_cap_lengths :
    leftSide.length = 47 ∧ rightSide.length = 47 ∧
    leftCap.length = 15 ∧ rightCap.length = 15 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A literal eighth power with a root of length at least two. -/
def HasMarker {α : Type} (w : List α) : Prop :=
  ∃ root : List α, 2 ≤ root.length ∧ copies root 8 <:+: w

/-- Three ordered, disjoint eighth powers, allowing arbitrary intervening words. -/
def HasGap {α : Type} (w : List α) : Prop :=
  ∃ a b c mid₁ mid₂ : List α, 2 ≤ a.length ∧ 2 ≤ b.length ∧ 2 ≤ c.length ∧
    (copies a 8 ++ mid₁ ++ copies b 8 ++ mid₂ ++ copies c 8) <:+: w

theorem noMarker_of_length_lt {α : Type} {w : List α} (hw : w.length < 16) :
    ¬ HasMarker w := by
  rintro ⟨a, ha, hin⟩
  have h := hin.length_le
  rw [length_copies] at h
  omega

theorem noGap_of_length_lt {α : Type} {w : List α} (hw : w.length < 48) :
    ¬ HasGap w := by
  rintro ⟨a, b, c, m₁, m₂, ha, hb, hc, hin⟩
  have h := hin.length_le
  simp only [List.length_append, length_copies] at h
  omega

/-- A cut between the two sides of a word cannot split both of two ordered
disjoint factors. This applies to composite factors as well as single markers. -/
theorem infix_left_or_infix_right {α : Type} {p gap q w d : List α}
    (h : (p ++ gap ++ q) <:+: w ++ d) : p <:+: w ∨ q <:+: d := by
  obtain ⟨l, r, heq⟩ := h
  let before := l ++ p
  let after := gap ++ q ++ r
  have hsplit : before ++ after = w ++ d := by
    simpa only [before, after, List.append_assoc] using heq
  by_cases hc : before.length ≤ w.length
  · have hb : before <+: w ++ d := ⟨after, hsplit⟩
    have hw : w <+: w ++ d := ⟨d, rfl⟩
    exact Or.inl (List.infix_append_right.trans
      (List.prefix_of_prefix_length_le hb hw hc).isInfix)
  · have ha : after <:+ w ++ d := ⟨before, hsplit⟩
    have hd : d <:+ w ++ d := ⟨w, rfl⟩
    have lengths := congrArg List.length hsplit
    simp only [List.length_append] at lengths
    exact Or.inr ((List.infix_append gap q r).trans
      (List.suffix_of_suffix_length_le ha hd (by omega)).isInfix)

/-- The two-run shape of an actual rank-one correction output forbids a
return to the initial letter across two equal letters of the other kind. -/
theorem no_return_in_two_runs {α : Type} {x y : α} (hne : x ≠ y)
    (a b : α) (k l : Nat) :
    ¬ [x, y, y, x] <:+: List.replicate k a ++ List.replicate l b := by
  have noPair {z w : α} (hzw : z ≠ w) (c : α) (n : Nat) :
      ¬ [z, w] <:+: List.replicate n c := by
    intro h
    have hz := List.mem_replicate.mp (h.subset (by simp : z ∈ [z, w]))
    have hw := List.mem_replicate.mp (h.subset (by simp : w ∈ [z, w]))
    exact hzw (hz.2.trans hw.2.symm)
  intro h
  rcases infix_left_or_infix_right (p := [x, y]) (gap := []) (q := [y, x]) h with h | h
  · exact noPair hne a k h
  · exact noPair hne.symm b l h

/-- Neither displayed cap can be an outgoing side of a selected rank-one
correction, since each contains a four-letter return. -/
theorem displayed_caps_not_two_runs (a b : Bool) (k l : Nat) :
    leftCap ≠ List.replicate k a ++ List.replicate l b ∧
      rightCap ≠ List.replicate k a ++ List.replicate l b := by
  constructor
  · intro h
    apply no_return_in_two_runs (x := false) (y := true) Bool.noConfusion a b k l
    rw [← h]
    exact ⟨leftCap.take 11, [], rfl⟩
  · intro h
    apply no_return_in_two_runs (x := true) (y := false) Bool.noConfusion a b k l
    rw [← h]
    exact ⟨[], rightCap.drop 4, rfl⟩

/-- Each wing begins at a separator and contains the next complete marked
blocks and their separators, up to the distinguished central block. -/
def wing (k : Nat) : List Bool := junction ++ copies period k

private theorem short_wing_infix {k : Nat} (hk : 3 ≤ k) : wing 3 <:+: wing k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (show wing 3 <+: wing (3 + j) from ⟨copies period j, by
    simp only [wing, copies, ← List.flatten_append, List.replicate_append_replicate, List.append_assoc]⟩).isInfix

/-- A gap whose three disjoint marked words all use the displayed rank-two
period. The filler words can have any lengths. -/
def HasAlternatingGap (w : List Bool) : Prop :=
  ∃ g₁ g₂ : List Bool,
    (copies alternating 8 ++ g₁ ++ copies alternating 8 ++ g₂ ++ copies alternating 8) <:+: w

/-- Three alternating blocks on either wing force a gap in the outer
flank or a four-letter return in the cap. -/
theorem wing_counts_of_two_run_caps {l r : Nat} (w v : List Bool)
    (a b c d : Bool) (i j k t : Nat)
    (hl : wing l = w ++ (List.replicate i a ++ List.replicate j b))
    (hr : wing r = (List.replicate k c ++ List.replicate t d) ++ v)
    (hw : ¬ HasAlternatingGap w) (hv : ¬ HasAlternatingGap v) : l ≤ 2 ∧ r ≤ 2 := by
  let m := copies alternating 8
  constructor
  · apply Nat.le_of_not_gt
    intro h
    have hs := short_wing_infix (k := l) (by omega)
    rw [hl] at hs
    let gap := m ++ (alternating ++ junction) ++ m ++ (alternating ++ junction) ++ m
    have hpiece : gap ++ [] ++ [false, true, true, false] <:+: wing 3 :=
      ⟨junction, [], rfl⟩
    rcases infix_left_or_infix_right (hpiece.trans hs) with hg | hc
    · exact hw ⟨alternating ++ junction, alternating ++ junction, hg⟩
    · exact no_return_in_two_runs Bool.noConfusion a b i j hc
  · apply Nat.le_of_not_gt
    intro h
    have hs := short_wing_infix (k := r) (by omega)
    rw [hr] at hs
    let gap := m ++ (junction ++ alternating) ++ m ++ (junction ++ alternating) ++ m
    have hpiece : [true, false, false, true] ++ [] ++ gap <:+: wing 3 :=
      ⟨[], junction, rfl⟩
    rcases infix_left_or_infix_right (hpiece.trans hs) with hc | hg
    · exact no_return_in_two_runs Bool.noConfusion c d k t hc
    · exact hv ⟨junction ++ alternating, junction ++ alternating, hg⟩

private def lastLetter (prev : Bool) : List Bool → Bool
  | [] => prev
  | x :: xs => lastLetter x xs

/-- Count adjacent pairs of the second letter, retaining the preceding
letter at a concatenation cut. -/
private def doubleLetterCount (prev : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => (if prev && x then 1 else 0) + doubleLetterCount x xs

private theorem doubleLetterCount_append (p : Bool) (u v : List Bool) :
    doubleLetterCount p (u ++ v) =
      doubleLetterCount p u + doubleLetterCount (lastLetter p u) v := by
  induction u generalizing p with
  | nil => simp [lastLetter, doubleLetterCount]
  | cons x xs ih => simp only [List.cons_append, doubleLetterCount, lastLetter, ih, Nat.add_assoc]

private theorem doubleLetterCount_mono {w v : List Bool} (h : w <:+: v) :
    doubleLetterCount false w ≤ doubleLetterCount false v := by
  have first (p : Bool) : doubleLetterCount false w ≤ doubleLetterCount p w := by
    cases w with
    | nil => exact Nat.le_refl _
    | cons c cs => cases p <;> cases c <;> simp [doubleLetterCount]
  obtain ⟨l, r, rfl⟩ := h
  rw [List.append_assoc, doubleLetterCount_append, doubleLetterCount_append]
  have := first (lastLetter false l)
  omega

private theorem count_period (p : Bool) (n : Nat) :
    doubleLetterCount p (copies period n) = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change doubleLetterCount p (period ++ copies period n) = n + 1
    rw [doubleLetterCount_append, ih]
    have h : doubleLetterCount p period = 1 := by cases p <;> rfl
    omega

private theorem count_alternating (p : Bool) (n : Nat) :
    doubleLetterCount p (copies alternating n) = 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change doubleLetterCount p (alternating ++ copies alternating n) = 0
    rw [doubleLetterCount_append, ih]
    cases p <;> rfl

private theorem count_wing (p : Bool) (k : Nat) :
    doubleLetterCount p (wing k) ≤ k + 1 := by
  rw [wing, doubleLetterCount_append, count_period]
  have h : doubleLetterCount p junction ≤ 1 := by cases p <;> simp [doubleLetterCount, junction]
  omega

/-- With alternating exterior and central blocks, two-run caps, and
gap-free outer flanks, the observed power has at most six copies. -/
theorem period_exponent_le_six_of_two_run_caps
    (outerL outerR l r n : Nat) (w v : List Bool)
    (a b c d : Bool) (i j k t : Nat)
    (hl : wing l = w ++ (List.replicate i a ++ List.replicate j b))
    (hr : wing r = (List.replicate k c ++ List.replicate t d) ++ v)
    (hw : ¬ HasAlternatingGap w) (hv : ¬ HasAlternatingGap v)
    (hpower : copies period n <:+: copies alternating outerL ++ (wing l ++
      (block ++ (wing r ++ copies alternating outerR)))) : n ≤ 6 := by
  have hcount := doubleLetterCount_mono hpower
  simp only [doubleLetterCount_append, count_period, count_alternating, block,
    Nat.zero_add, Nat.add_zero] at hcount
  obtain ⟨hl', hr'⟩ := wing_counts_of_two_run_caps w v a b c d i j k t hl hr hw hv
  exact Nat.le_trans hcount (Nat.le_trans (Nat.add_le_add (count_wing _ l) (count_wing _ r)) (by omega))

set_option maxRecDepth 2048 in
/-- Two whole blocks on either wing attain the bound with empty side
caps. The exterior occurrences here have measure forty-three. -/
theorem six_copies_with_empty_caps :
    ¬ HasAlternatingGap (wing 2) ∧
      copies period 6 <:+: copies alternating 43 ++ wing 2 ++ block ++ wing 2 ++ copies alternating 43 := by
  constructor
  · rintro ⟨g₁, g₂, hg⟩
    apply noGap_of_length_lt (w := wing 2) (by change 42 < 48; omega)
    exact ⟨alternating, alternating, alternating, g₁, g₂,
      Nat.le_refl 2, Nat.le_refl 2, Nat.le_refl 2, hg⟩
  · exact ⟨copies alternating 34, copies alternating 43, rfl⟩

/-- Four ordered markers in a flank force either a gap in its outer part or a
whole marker in its cap. This bounds each wing of a case-(2) corridor by three. -/
theorem gap_or_marker_of_four {α : Type} {w d a b c e m₁ m₂ m₃ : List α}
    (ha : 2 ≤ a.length) (hb : 2 ≤ b.length)
    (hc : 2 ≤ c.length) (he : 2 ≤ e.length)
    (h : (copies a 8 ++ m₁ ++ copies b 8 ++ m₂ ++ copies c 8 ++ m₃ ++ copies e 8)
      <:+: w ++ d) : HasGap w ∨ HasMarker d := by
  rcases infix_left_or_infix_right h with hl | hr
  · exact Or.inl ⟨a, b, c, m₁, m₂, ha, hb, hc, hl⟩
  · exact Or.inr ⟨e, he, hr⟩

/-- Covers every subword on which directional strong separation might be tested. -/
theorem shape :
    (∀ t : List Bool, t <:+: leftSide ∨ t <:+: rightSide → ¬ HasGap t) ∧
    ¬ HasMarker leftCap ∧ ¬ HasMarker rightCap := by
  obtain ⟨hl, hr, hd, he⟩ := side_and_cap_lengths
  refine ⟨?_, noMarker_of_length_lt (by omega), noMarker_of_length_lt (by omega)⟩
  intro t ht
  apply noGap_of_length_lt
  rcases ht with ht | ht <;> have h := ht.length_le <;> omega

theorem marker_in_period : copies alternating 8 <+: period :=
  ⟨alternating ++ junction, rfl⟩

/-- Every candidate for a proper root of this twenty-letter word is the prefix
of the corresponding length. Checking the five proper divisors of 20 suffices. -/
theorem period_not_proper_power (w : List Bool) (k : Nat) (hk : 2 ≤ k) :
    period ≠ copies w k := by
  intro h
  have lengths := congrArg List.length h
  rw [length_copies, show period.length = 20 from rfl] at lengths
  have hpos : 0 < w.length := by
    apply Nat.pos_of_ne_zero
    intro hzero
    simp only [hzero, Nat.mul_zero] at lengths
    contradiction
  have hwle : w.length ≤ 10 := by
    have hmul := Nat.mul_le_mul_right w.length hk
    omega
  have hpre : w <+: period := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨copies w j, by simp only [h, hj, copies, List.replicate_succ,
      List.flatten_cons]⟩
  obtain ⟨tail, htail⟩ := hpre
  have prefix_eq : period.take w.length = w := by
    rw [← htail, List.take_append_length]
  have hcheck : ∀ L K : Nat, w.length = L → k = K →
      period = copies (period.take L) K := by
    rintro L K rfl rfl
    simpa only [prefix_eq] using h
  have hcases : (w.length = 1 ∧ k = 20) ∨ (w.length = 2 ∧ k = 10) ∨
      (w.length = 4 ∧ k = 5) ∨ (w.length = 5 ∧ k = 4) ∨ (w.length = 10 ∧ k = 2) := by
    match hw : w.length with
    | 0 => omega
    | 1 => rw [hw] at lengths; left; exact ⟨rfl, by omega⟩
    | 2 => rw [hw] at lengths; right; left; exact ⟨rfl, by omega⟩
    | 3 => rw [hw] at lengths; omega
    | 4 => rw [hw] at lengths; right; right; left; exact ⟨rfl, by omega⟩
    | 5 => rw [hw] at lengths; right; right; right; left; exact ⟨rfl, by omega⟩
    | 6 => rw [hw] at lengths; omega
    | 7 => rw [hw] at lengths; omega
    | 8 => rw [hw] at lengths; omega
    | 9 => rw [hw] at lengths; omega
    | 10 => rw [hw] at lengths; right; right; right; right; exact ⟨rfl, by omega⟩
    | _ + 11 => omega
  rcases hcases with ⟨hL, hK⟩ | ⟨hL, hK⟩ | ⟨hL, hK⟩ | ⟨hL, hK⟩ | ⟨hL, hK⟩
  · have hEq : some true = some false := congrArg (fun l => l[18]?) (hcheck 1 20 hL hK)
    exact Bool.noConfusion (Option.some.inj hEq)
  · have hEq : some true = some false := congrArg (fun l => l[18]?) (hcheck 2 10 hL hK)
    exact Bool.noConfusion (Option.some.inj hEq)
  · have hEq : some true = some false := congrArg (fun l => l[18]?) (hcheck 4 5 hL hK)
    exact Bool.noConfusion (Option.some.inj hEq)
  · have hEq : some true = some false := congrArg (fun l => l[5]?) (hcheck 5 4 hL hK)
    exact Bool.noConfusion (Option.some.inj hEq)
  · have hEq : some true = some false := congrArg (fun l => l[18]?) (hcheck 10 2 hL hK)
    exact Bool.noConfusion (Option.some.inj hEq)

end BurnsideX.PeriodicContext
