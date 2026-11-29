module

public import BurnsideX.Proof.Rank.NestingSuccessorGluing
public import BurnsideX.Proof.Rank.StageConstruction
public import Mathlib.Algebra.Order.Field.Rat

/-! # Exact rational semicanonical gluing for the native recursion

The winner-image domain uses the rational threshold `n / 2 + 46`. The
same literal-window proof preserves that bound without rounding it to an
integer or assuming a new canonical fixed-point theorem.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

/-- Every fractional occurrence of the specified relators satisfies the
given rational bound, with both lengths explicitly cast. -/
def RationalFractionalBound {m : ℕ} (n : ℕ) (R : Set (FreeGroup (Fin m)))
    (q : ℚ) (W : List (Fin m × Bool)) : Prop :=
  ∀ b : FreeGroup (Fin m), IsPrimitive b →
    FreeGroup.IsCyclicallyReduced b.toWord → b ^ n ∈ R →
    ∀ K : ℕ, ∀ u : List (Fin m × Bool),
      u <:+: (List.replicate K b.toWord).flatten → u <:+: W →
      (u.length : ℚ) ≤ q * (b.toWord.length : ℚ)

/-- Exact agreement with the elementary large-power predicate used by the
actual winner-image constructor. The relator set is an explicit parameter;
there is no fixed15 relator alias or stage-input instance in this bridge. -/
theorem rationalFractionalBound_iff_not_large {m : ℕ} (n : ℕ)
    (R : Set (FreeGroup (Fin m))) (q : ℚ) (W : FreeGroup (Fin m)) :
    RationalFractionalBound n R q W.toWord ↔ ¬StageRaw.large n R q W := by
  constructor
  · intro hbound hlarge
    obtain ⟨b, hbprim, hbcyc, hb, K, u, hperiod, hword, hlong⟩ := hlarge
    exact (not_lt_of_ge (hbound b hbprim hbcyc hb K u hperiod hword)) hlong
  · intro hsmall b hbprim hbcyc hb K u hperiod hword
    apply le_of_not_gt
    intro hlong
    exact hsmall ⟨b, hbprim, hbcyc, hb, K, u, hperiod, hword, hlong⟩

/-- The actual previous canonical language with the rational bound for
the next actual relator set. This is a domain, not a new canonical set. -/
def rationalSuccessorSemicanonicalWords {m : ℕ} (τ n : ℕ) (q : ℚ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) : Set (FreeGroup (Fin m)) :=
  {W | W ∈ canonical r ∧
    RationalFractionalBound n (relators τ n canonical (r + 1)) q W.toWord}

/-- Exact rational gluing at actual native rank two. Rank-one gluing and
the rank-two exceptional nesting argument are already proved. -/
theorem periodicExtension_actual_rankTwo_rational_semicanonical {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℚ)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) :
    PeriodicExtension τ n (rationalSuccessorSemicanonicalWords τ n q canonical 1)
      (history τ n canonical 2) := by
  change PeriodicExtension τ n
    {W | W ∈ canonical 1 ∧
      RationalFractionalBound n (SecondRelators τ n (canonical 1)) q W.toWord}
    (OneHistory n ∪ SecondRelators τ n (canonical 1))
  rw [hone]
  intro a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN
  have hτtwo : 2 ≤ τ := (Nat.le_succ 2).trans hτ
  have hnotOld : a ^ n ∉ OneHistory n := fun h => hnot (Or.inl h)
  have hnotTwo : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n) := by
    intro hmem
    exact hnot (hmem.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  have hbase := periodicExtension_boundedWords hτtwo n a ha hnotOld
    L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁.1 hcan₂.1 N hN
  have hcanPeriod : CyclicCanonical τ n (boundedWords n) (OneHistory n) a :=
    cyclicCanonical_of_occurrence hτtwo ha hnotOld
      ⟨L₁ * a ^ τ * R₁, hcan₁.1, L₁.toWord, R₁.toWord,
        (toWord_mul_pow_reduced L₁ a R₁ τ hred₁).symm⟩
  refine ⟨⟨hbase.1, ?_⟩, hbase.2⟩
  intro b hbprim hbcyc hb K u hperiod hu
  rw [toWord_mul_pow_reduced L₁ a R₂ N hbase.2] at hu
  have hwhere := second_relator_fraction_in_three_period_windows hτtwo hn a b
    ha hcanPeriod hnotTwo hb L₁.toWord R₂.toWord u N K (hτtwo.trans hN) hperiod hu
  rcases hwhere with hleft | hright | hmiddle
  · apply hcan₁.2 b hbprim hbcyc hb K u hperiod
    rw [toWord_mul_pow_reduced L₁ a R₁ τ hred₁]
    exact hleft.trans (((List.prefix_append_right_inj L₁.toWord).mpr
      (flatten_replicate_prefix a.toWord hτtwo)).isInfix.trans List.infix_append_left)
  · apply hcan₂.2 b hbprim hbcyc hb K u hperiod
    rw [toWord_mul_pow_reduced L₂ a R₂ τ hred₂]
    apply hright.trans
    refine ⟨L₂.toWord ++ (List.replicate (τ - 2) a.toWord).flatten, [], ?_⟩
    conv_rhs => rw [← Nat.sub_add_cancel hτtwo, List.replicate_add, List.flatten_append]
    simp only [List.append_nil, List.append_assoc]
  · apply hcan₁.2 b hbprim hbcyc hb K u hperiod
    rw [toWord_mul_pow_reduced L₁ a R₁ τ hred₁]
    exact (hmiddle.trans (flatten_replicate_prefix a.toWord hτ).isInfix).trans
      ⟨L₁.toWord, R₁.toWord, rfl⟩

/-- Exact rational gluing for every higher actual native stage. History
rotation is derived from the actual recursion and preceding extension laws.
No new-rank canonicality or normalization premise is used. -/
theorem periodicExtension_actual_successor_rational_semicanonical {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℚ)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) (r : ℕ)
    (hext : ∀ i, i ≤ r + 2 →
      PeriodicExtension τ n (canonical i) (history τ n canonical i)) :
    PeriodicExtension τ n
      (rationalSuccessorSemicanonicalWords τ n q canonical (r + 2))
      (history τ n canonical (r + 3)) := by
  change PeriodicExtension τ n
    {W | W ∈ canonical (r + 2) ∧
      RationalFractionalBound n
        (NextRelators τ n (canonical (r + 2)) (history τ n canonical (r + 2))) q W.toWord}
    (history τ n canonical (r + 2) ∪
      NextRelators τ n (canonical (r + 2)) (history τ n canonical (r + 2)))
  intro a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN
  have hτtwo : 2 ≤ τ := (Nat.le_succ 2).trans hτ
  have hrotate := rotated_primitive_pow_not_mem_actual_history hτtwo hn
    canonical hone (r + 2) (fun i hi => hext i (Nat.le_of_lt hi))
  have hnotOld : a ^ n ∉ history τ n canonical (r + 2) := fun h => hnot (Or.inl h)
  have hbase := hext (r + 2) le_rfl a ha hnotOld
    L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁.1 hcan₂.1 N hN
  have hcanPeriod : CyclicCanonical τ n (canonical (r + 2))
      (history τ n canonical (r + 2)) a :=
    cyclicCanonical_of_occurrence hτtwo ha hnotOld
      ⟨L₁ * a ^ τ * R₁, hcan₁.1, L₁.toWord, R₁.toWord,
        (toWord_mul_pow_reduced L₁ a R₁ τ hred₁).symm⟩
  refine ⟨⟨hbase.1, ?_⟩, hbase.2⟩
  intro b hbprim hbcyc hb K u hperiod hu
  rw [toWord_mul_pow_reduced L₁ a R₂ N hbase.2] at hu
  have hwhere := next_relator_fraction_in_three_period_windows hτtwo hn
    (hext (r + 2) le_rfl) hrotate a b ha hcanPeriod hnot hb
    L₁.toWord R₂.toWord u N K (hτtwo.trans hN) hperiod hu
  rcases hwhere with hleft | hright | hmiddle
  · apply hcan₁.2 b hbprim hbcyc hb K u hperiod
    rw [toWord_mul_pow_reduced L₁ a R₁ τ hred₁]
    exact hleft.trans (((List.prefix_append_right_inj L₁.toWord).mpr
      (flatten_replicate_prefix a.toWord hτtwo)).isInfix.trans List.infix_append_left)
  · apply hcan₂.2 b hbprim hbcyc hb K u hperiod
    rw [toWord_mul_pow_reduced L₂ a R₂ τ hred₂]
    apply hright.trans
    refine ⟨L₂.toWord ++ (List.replicate (τ - 2) a.toWord).flatten, [], ?_⟩
    conv_rhs => rw [← Nat.sub_add_cancel hτtwo, List.replicate_add, List.flatten_append]
    simp only [List.append_nil, List.append_assoc]
  · apply hcan₁.2 b hbprim hbcyc hb K u hperiod
    rw [toWord_mul_pow_reduced L₁ a R₁ τ hred₁]
    exact (hmiddle.trans (flatten_replicate_prefix a.toWord hτ).isInfix).trans
      ⟨L₁.toWord, R₁.toWord, rfl⟩

end BurnsideX.Proof.Nesting
