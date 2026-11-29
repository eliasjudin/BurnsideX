module

public import BurnsideX.Proof.Rank.NestingRankTwoGluing

/-! # Semicanonical gluing at every native successor rank

The new relator set is the actual `NextRelators` construction. The only
canonical-language and history laws used are from the preceding rank.
No current-rank extension, triangle, normalization, or winner law is assumed.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

section

variable {m τ n : ℕ} {C history : Set (FreeGroup (Fin m))}
  (hτ : 2 ≤ τ) (hn : 0 < n)
  (hext : PeriodicExtension τ n C history)
  (hrotate : ∀ b : FreeGroup (Fin m), IsPrimitive b →
    FreeGroup.IsCyclicallyReduced b.toWord → b ^ n ∉ history →
    ∀ k, (FreeGroup.mk (b.toWord.rotate k)) ^ n ∉ history)

include hn hext hrotate in
theorem next_relator_root_rotate
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ NextRelators τ n C history) (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∈ NextRelators τ n C history := by
  obtain ⟨haprim, hacan, hno⟩ := (pow_mem_nextRelators_iff hn C history a).mp ha
  have hacyc := cyclicallyReduced_of_pow a n hn hacan.1
  have hcanrot := hacan.rotate hext hrotate k
  have hrotpow := pow_mk_rotate_of_cyclicallyReduced a hacyc n k
  rw [← hrotpow] at hcanrot
  apply (pow_mem_nextRelators_iff hn C history _).mpr
  exact ⟨haprim.rotate k, hcanrot,
    fun b hb hbcyc hsub => hno b hb hbcyc (hsub.of_rotate_ambient hacyc k)⟩

include hτ hn hext hrotate in
/-- A current-root power cannot contain two copies of an unselected old
cyclic-canonical period. The long-root branch uses the proved native nesting
descent for `NextRelators`, then its actual same-rank antichain. -/
theorem not_two_periods_in_next_relator_power
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n C history a)
    (hnot : a ^ n ∉ history ∪ NextRelators τ n C history)
    (hb : b ^ n ∈ NextRelators τ n C history) (K : ℕ) :
    ¬(List.replicate 2 a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten := by
  intro hsub
  obtain ⟨hbprim, hbcan, _⟩ := (pow_mem_nextRelators_iff hn C history b).mp hb
  have hbcyc := cyclicallyReduced_of_pow b n hn hbcan.1
  by_cases hlen : b.toWord.length ≤ a.toWord.length
  · obtain ⟨k, hak⟩ := exists_rotate_eq_of_long_power_infix a b ha hbprim
      hcan.1 hbcyc 2 K (Nat.succ_pos 1)
      (by rw [two_mul]; exact Nat.add_le_add_left hlen a.toWord.length) hsub
    have hrel := next_relator_root_rotate hn hext hrotate b hb k
    rw [← hak] at hrel
    exact hnot (Or.inr hrel)
  · obtain ⟨c, _, _, hc, hca⟩ := exists_next_relator_cyclicPowerSubword
      hτ hn hext a ha hcan hnot
    have hcopies : a.toWord ++ a.toWord <:+:
        (List.replicate K b.toWord).flatten := by
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using hsub
    have hsize : (List.replicate τ c.toWord).flatten.length ≤ a.toWord.length := by
      obtain ⟨j, hj⟩ := hca
      simpa only [List.length_rotate] using hj.length_le
    have hnest := cyclicPowerSubword_of_infix_repetitions c b K
      (hca.power_in_double.trans hcopies)
      (hsize.trans (Nat.le_of_lt (Nat.lt_of_not_ge hlen)))
    exact next_relator_roots_do_not_nest hn hc hb hnest

include hn hext hrotate in
theorem rotated_primitive_pow_not_mem_nextHistory
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ history ∪ NextRelators τ n C history) (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉
      history ∪ NextRelators τ n C history := by
  let d := FreeGroup.mk (a.toWord.rotate k)
  have hdword : d.toWord = a.toWord.rotate k := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hcyc k).isReduced.reduce_eq]
  intro hmem
  rcases hmem with hold | hnext
  · exact hrotate a ha hcyc (fun h => hnot (Or.inl h)) k hold
  · have hback : (a.toWord.rotate k).rotate
        (a.toWord.length - k % a.toWord.length) = a.toWord := by
      have h := (List.rotate_eq_iff (l := a.toWord)
        (l' := a.toWord.rotate k) (n := k)).mp rfl
      simpa only [List.length_rotate] using h.symm
    have hdback : FreeGroup.mk (d.toWord.rotate
        (a.toWord.length - k % a.toWord.length)) = a := by
      rw [hdword, hback, FreeGroup.mk_toWord]
    have hreturn := next_relator_root_rotate hn hext hrotate d hnext
      (a.toWord.length - k % a.toWord.length)
    rw [hdback] at hreturn
    exact hnot (Or.inr hreturn)

include hτ hn hext hrotate in
theorem next_relator_overlap_lt_two_periods
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n C history a)
    (hnot : a ^ n ∉ history ∪ NextRelators τ n C history)
    (hb : b ^ n ∈ NextRelators τ n C history)
    (N K : ℕ) (u : List (Fin m × Bool))
    (hua : u <:+: (List.replicate N a.toWord).flatten)
    (hub : u <:+: (List.replicate K b.toWord).flatten) :
    u.length < 2 * a.toWord.length := by
  apply Nat.lt_of_not_ge
  intro hlong
  obtain ⟨P, Q, hcut, hpre⟩ :=
    exists_cyclic_cut_of_replicate_infix a.toWord u N hua
  let d := FreeGroup.mk (a.toWord.rotate P.length)
  have hdword : d.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hcan.1 P.length).isReduced.reduce_eq,
      hcut, List.rotate_append_length_eq]
  have hdlen : d.toWord.length = a.toWord.length := by
    rw [hdword, hcut, List.length_append, List.length_append, Nat.add_comm]
  have hdcan := hcan.rotate hext hrotate P.length
  have hdnot := rotated_primitive_pow_not_mem_nextHistory hn hext hrotate
    a ha hcan.1 hnot P.length
  have hdpre : u <+: (List.replicate (N + 1) d.toWord).flatten := by
    rw [hdword]
    exact hpre
  have hcopies : (List.replicate 2 d.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix d.toWord (Nat.le_add_left 2 (N + 1)))
      (hdpre.trans (flatten_replicate_prefix d.toWord (Nat.le_add_right (N + 1) 2)))
    simpa only [length_repetition, hdlen] using hlong
  exact not_two_periods_in_next_relator_power hτ hn hext hrotate d b
    (ha.rotate P.length) hdcan hdnot hb K (hcopies.isInfix.trans hub)

include hτ hn hext hrotate in
theorem next_relator_fraction_in_three_period_windows
    (a b : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n C history a)
    (hnot : a ^ n ∉ history ∪ NextRelators τ n C history)
    (hb : b ^ n ∈ NextRelators τ n C history)
    (L R u : List (Fin m × Bool)) (N K : ℕ) (hN : 2 ≤ N)
    (hperiod : u <:+: (List.replicate K b.toWord).flatten)
    (hu : u <:+: L ++ (List.replicate N a.toWord).flatten ++ R) :
    u <:+: L ++ (List.replicate 2 a.toWord).flatten ∨
      u <:+: (List.replicate 2 a.toWord).flatten ++ R ∨
      u <:+: (List.replicate 3 a.toWord).flatten := by
  apply infix_two_end_windows_or_three_copies L a.toWord R u N hN hu
  · intro hcopies
    exact not_two_periods_in_next_relator_power hτ hn hext hrotate a b ha hcan hnot hb K
      (hcopies.trans hperiod)
  · intro hinside
    exact next_relator_overlap_lt_two_periods hτ hn hext hrotate a b ha hcan hnot hb
      N K u hinside hperiod

end

/-- The actual previous canonical language with the next native relator
fractional bound. No current canonical set is defined by this abbreviation. -/
def nextSemicanonicalWords {m : ℕ} (τ n q : ℕ)
    (C history : Set (FreeGroup (Fin m))) : Set (FreeGroup (Fin m)) :=
  {W | W ∈ C ∧ RankStabilization.FractionalBound n (NextRelators τ n C history) q W.toWord}

/-- The complete semicanonical part of successor gluing, for the actual
parameterized next relators. All extension and history-symmetry premises
refer to the previous rank; no current-rank gluing or triangle is used. -/
theorem periodicExtension_nextSemicanonicalWords {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℕ)
    (C history : Set (FreeGroup (Fin m)))
    (hext : PeriodicExtension τ n C history)
    (hrotate : ∀ b : FreeGroup (Fin m), IsPrimitive b →
      FreeGroup.IsCyclicallyReduced b.toWord → b ^ n ∉ history →
      ∀ k, (FreeGroup.mk (b.toWord.rotate k)) ^ n ∉ history) :
    PeriodicExtension τ n (nextSemicanonicalWords τ n q C history)
      (history ∪ NextRelators τ n C history) := by
  intro a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN
  have hτtwo : 2 ≤ τ := (Nat.le_succ 2).trans hτ
  have hnotOld : a ^ n ∉ history := fun h => hnot (Or.inl h)
  have hbase := hext a ha hnotOld L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁.1 hcan₂.1 N hN
  have hcanPeriod : CyclicCanonical τ n C history a :=
    cyclicCanonical_of_occurrence hτtwo ha hnotOld
      ⟨L₁ * a ^ τ * R₁, hcan₁.1, L₁.toWord, R₁.toWord,
        (toWord_mul_pow_reduced L₁ a R₁ τ hred₁).symm⟩
  refine ⟨⟨hbase.1, ?_⟩, hbase.2⟩
  intro b hbprim hbcyc hb K u hperiod hu
  rw [toWord_mul_pow_reduced L₁ a R₂ N hbase.2] at hu
  have hwhere := next_relator_fraction_in_three_period_windows hτtwo hn hext hrotate
    a b ha hcanPeriod hnot hb L₁.toWord R₂.toWord u N K (hτtwo.trans hN) hperiod hu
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

/-- The actual successor semicanonical domain of the native rank recursion. -/
def successorSemicanonicalWords {m : ℕ} (τ n q : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) : Set (FreeGroup (Fin m)) :=
  {W | W ∈ canonical r ∧
    RankStabilization.FractionalBound n (relators τ n canonical (r + 1)) q W.toWord}

/-- The exceptional first transition is fully instantiated by the bounded-run
rank-one language, rather than an assumed rank-one gluing theorem. -/
theorem periodicExtension_actual_rankTwo_semicanonical {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) :
    PeriodicExtension τ n (successorSemicanonicalWords τ n q canonical 1)
      (history τ n canonical 2) := by
  change PeriodicExtension τ n
    {W | W ∈ canonical 1 ∧
      RankStabilization.FractionalBound n (SecondRelators τ n (canonical 1)) q W.toWord}
    (OneHistory n ∪ SecondRelators τ n (canonical 1))
  rw [hone]
  exact periodicExtension_rankTwoSemicanonicalWords hτ hn q

/-- Every subsequent native rank has semicanonical gluing from its actual
preceding extension and history symmetry. There is no conclusion or premise
identifying this semicanonical domain with the new canonical language. -/
theorem periodicExtension_actual_successor_semicanonical {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ)
    (hext : PeriodicExtension τ n (canonical (r + 2)) (history τ n canonical (r + 2)))
    (hrotate : ∀ b : FreeGroup (Fin m), IsPrimitive b →
      FreeGroup.IsCyclicallyReduced b.toWord → b ^ n ∉ history τ n canonical (r + 2) →
      ∀ k, (FreeGroup.mk (b.toWord.rotate k)) ^ n ∉ history τ n canonical (r + 2)) :
    PeriodicExtension τ n (successorSemicanonicalWords τ n q canonical (r + 2))
      (history τ n canonical (r + 3)) := by
  change PeriodicExtension τ n
    {W | W ∈ canonical (r + 2) ∧
      RankStabilization.FractionalBound n
        (NextRelators τ n (canonical (r + 2)) (history τ n canonical (r + 2))) q W.toWord}
    (history τ n canonical (r + 2) ∪
      NextRelators τ n (canonical (r + 2)) (history τ n canonical (r + 2)))
  exact periodicExtension_nextSemicanonicalWords hτ hn q _ _ hext hrotate

/-- Rotation stability of primitive-power absence is derived for the actual
native history. Its only canonical-language premises are the rank-one
definition and extension at strictly preceding ranks. -/
theorem rotated_primitive_pow_not_mem_actual_history {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) (r : ℕ) :
    (∀ i, i < r →
      PeriodicExtension τ n (canonical i) (history τ n canonical i)) →
    ∀ a : FreeGroup (Fin m), IsPrimitive a →
      FreeGroup.IsCyclicallyReduced a.toWord → a ^ n ∉ history τ n canonical r →
      ∀ k, (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉ history τ n canonical r := by
  induction r with
  | zero =>
    intro _ a ha _ _ k hmem
    exact primitive_power_ne_one hn (ha.rotate k) (Set.mem_singleton_iff.mp hmem)
  | succ r ih =>
    intro hext a ha hcyc hnot k
    cases r with
    | zero =>
      exact rotated_primitive_pow_not_mem_oneHistory hn a ha hcyc hnot k
    | succ r =>
      cases r with
      | zero =>
        change a ^ n ∉ OneHistory n ∪ SecondRelators τ n (canonical 1) at hnot
        change (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉
          OneHistory n ∪ SecondRelators τ n (canonical 1)
        rw [hone] at hnot ⊢
        have hnotTwo : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n) := by
          intro hmem
          exact hnot (hmem.elim (fun h => Or.inl (Or.inr h)) Or.inr)
        intro hmem
        rcases hmem with hold | htwo
        · exact rotated_primitive_pow_not_mem_oneHistory hn a ha hcyc
            (fun h => hnot (Or.inl h)) k hold
        · exact rotated_primitive_pow_not_mem_rankTwo hτ hn a ha hcyc hnotTwo k
            (Or.inr htwo)
      | succ r =>
        have hprevious : ∀ i, i < r + 2 →
            PeriodicExtension τ n (canonical i) (history τ n canonical i) := by
          intro i hi
          exact hext i (hi.trans (Nat.lt_succ_self (r + 2)))
        exact rotated_primitive_pow_not_mem_nextHistory hn
          (hext (r + 2) (Nat.lt_succ_self (r + 2)))
          (ih hprevious) a ha hcyc hnot k

/-- Semicanonical gluing for every higher actual native stage, with history
symmetry discharged by the recursion. All supplied extension laws have
rank at most the immediately preceding stage. -/
theorem periodicExtension_actual_successor_semicanonical_of_previous {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hone : canonical 1 = boundedWords n) (r : ℕ)
    (hext : ∀ i, i ≤ r + 2 →
      PeriodicExtension τ n (canonical i) (history τ n canonical i)) :
    PeriodicExtension τ n (successorSemicanonicalWords τ n q canonical (r + 2))
      (history τ n canonical (r + 3)) := by
  exact periodicExtension_actual_successor_semicanonical hτ hn q canonical r
    (hext (r + 2) le_rfl)
    (rotated_primitive_pow_not_mem_actual_history ((Nat.le_succ 2).trans hτ) hn
      canonical hone (r + 2) (fun i hi => hext i (Nat.le_of_lt hi)))

end BurnsideX.Proof.Nesting
