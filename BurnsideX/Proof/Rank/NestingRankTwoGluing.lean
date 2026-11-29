module

public import BurnsideX.Proof.Rank.NestingRankOne
public import BurnsideX.Proof.Rank.StabilizationWithoutCoherence
public import ART.Word.PrimitiveOverlap
public import ART.Word.PeriodicWindows

/-! # Genuine rank-two semicanonical gluing with an explicit nesting parameter

The current roots are `SecondRelators τ n (boundedWords n)`, not the fixed
fifteen-copy relators. All canonical input used below is the already proved
rank-one bounded-run language. The rank-two nesting argument explicitly
allows its witness to have rank one or rank two.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

theorem CyclicPowerSubword.of_rotate_ambient {m τ : ℕ}
    {a b : FreeGroup (Fin m)}
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord) (k : ℕ)
    (h : CyclicPowerSubword τ b (FreeGroup.mk (a.toWord.rotate k))) :
    CyclicPowerSubword τ b a := by
  obtain ⟨j, hj⟩ := h
  rw [FreeGroup.toWord_mk,
    (cyclicallyReduced_rotate a.toWord hcyc k).isReduced.reduce_eq,
    List.rotate_rotate] at hj
  exact ⟨k + j, hj⟩

theorem cyclicPowerSubword_of_infix_repetitions {m τ : ℕ}
    (a b : FreeGroup (Fin m)) (K : ℕ)
    (h : (List.replicate τ a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten)
    (hlen : (List.replicate τ a.toWord).flatten.length ≤ b.toWord.length) :
    CyclicPowerSubword τ a b := by
  obtain ⟨P, Q, hcut, hpre⟩ :=
    exists_cyclic_cut_of_replicate_infix b.toWord
      (List.replicate τ a.toWord).flatten K h
  have hfirst : Q ++ P <+: (List.replicate (K + 1) (Q ++ P)).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
    exact List.prefix_append _ _
  have hshort : (List.replicate τ a.toWord).flatten <+: Q ++ P :=
    List.prefix_of_prefix_length_le hpre hfirst (by
      simpa only [hcut, List.length_append, Nat.add_comm] using hlen)
  refine ⟨P.length, ?_⟩
  rw [hcut, List.rotate_append_length_eq]
  exact hshort.isInfix

/-- Rotate the primitive root and its canonical occurrence together. Only
the previous language's extension law and its old-history symmetry are used. -/
theorem CyclicCanonical.rotate {m τ n : ℕ}
    {C history : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension τ n C history)
    (hrotate : ∀ b : FreeGroup (Fin m), IsPrimitive b →
      FreeGroup.IsCyclicallyReduced b.toWord → b ^ n ∉ history →
      ∀ k, (FreeGroup.mk (b.toWord.rotate k)) ^ n ∉ history)
    {a : FreeGroup (Fin m)} (ha : CyclicCanonical τ n C history a) (k : ℕ) :
    CyclicCanonical τ n C history (FreeGroup.mk (a.toWord.rotate k)) := by
  have hacyc := ha.1
  have hrotcyc := cyclicallyReduced_rotate a.toWord hacyc k
  have hrotword : (FreeGroup.mk (a.toWord.rotate k)).toWord = a.toWord.rotate k := by
    rw [FreeGroup.toWord_mk, hrotcyc.isReduced.reduce_eq]
  have hdouble := ha.pow hext 2 (Nat.succ_pos 1)
  obtain ⟨_, _, b, l, hb, hl, hroot, hnot⟩ := ha
  have hbcyc := cyclicallyReduced_of_pow b l hl (hroot ▸ hacyc)
  have hrotroot : FreeGroup.mk (a.toWord.rotate k) =
      (FreeGroup.mk (b.toWord.rotate k)) ^ l := by
    have h := pow_mk_rotate_of_cyclicallyReduced b hbcyc l k
    rw [← hroot] at h
    exact h.symm
  obtain ⟨A, hA, hocc⟩ := hdouble.2.1
  rw [flatten_replicate_word_pow a hacyc 2 τ] at hocc
  have hrotpower : (List.replicate τ (a.toWord.rotate k)).flatten <:+:
      (List.replicate (2 * τ) a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate τ a.toWord).flatten k
    rw [rotate_flatten_replicate] at h
    have htwo : (List.replicate τ a.toWord).flatten ++
        (List.replicate τ a.toWord).flatten =
        (List.replicate (2 * τ) a.toWord).flatten := by
      rw [two_mul, List.replicate_add, List.flatten_append]
    rw [htwo] at h
    exact h
  refine ⟨by rw [hrotword]; exact hrotcyc,
    ⟨A, hA, ?_⟩, FreeGroup.mk (b.toWord.rotate k), l,
      hb.rotate k, hl, hrotroot, hrotate b hb hbcyc hnot k⟩
  rw [hrotword]
  exact hrotpower.trans hocc

theorem rotated_primitive_pow_not_mem_oneHistory {m n : ℕ} (hn : 0 < n)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ OneHistory n) (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉ OneHistory n := by
  intro hmem
  rcases hmem with hone | ⟨b, hblen, hpow⟩
  · exact primitive_power_ne_one hn (ha.rotate k) hone
  · have hrotEq : FreeGroup.mk (a.toWord.rotate k) = b :=
      pow_left_injective (Nat.ne_of_gt hn) hpow
    have halen : a.toWord.length = 1 := by
      have hlength := congrArg (fun x : FreeGroup (Fin m) => x.toWord.length) hrotEq
      rw [FreeGroup.toWord_mk,
        (cyclicallyReduced_rotate a.toWord hcyc k).isReduced.reduce_eq,
        List.length_rotate] at hlength
      exact hlength.trans hblen
    exact hnot (Or.inr ⟨a, halen, rfl⟩)

/-- Rotation stability of the actual parameterized rank-two roots. -/
theorem second_relator_root_rotate {m τ n : ℕ} (hτ : 2 ≤ τ) (hn : 0 < n)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ SecondRelators τ n (boundedWords n))
    (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∈ SecondRelators τ n (boundedWords n) := by
  obtain ⟨haprim, halen, hacan, hno⟩ :=
    (pow_mem_secondRelators_iff hn (boundedWords n) a).mp ha
  have hacyc := cyclicallyReduced_of_pow a n hn hacan.1
  have hcanrot := hacan.rotate (periodicExtension_boundedWords hτ n)
    (fun b hb hcyc hnot i => rotated_primitive_pow_not_mem_oneHistory hn b hb hcyc hnot i) k
  have hrotpow := pow_mk_rotate_of_cyclicallyReduced a hacyc n k
  rw [← hrotpow] at hcanrot
  apply (pow_mem_secondRelators_iff hn (boundedWords n) _).mpr
  refine ⟨haprim.rotate k, ?_, hcanrot, ?_⟩
  · rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hacyc k).isReduced.reduce_eq,
      List.length_rotate]
    exact halen
  · intro b hbcyc hbnon hsub
    exact hno b hbcyc hbnon (hsub.of_rotate_ambient hacyc k)

/-- The rank-one-or-rank-two nesting alternative is sufficient here: the
rank-two definition forbids every nonempty cyclic `τ`-power in its root. -/
theorem not_two_periods_in_second_relator_power {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n) (a b : FreeGroup (Fin m))
    (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n (boundedWords n) (OneHistory n) a)
    (hnot : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n))
    (hb : b ^ n ∈ SecondRelators τ n (boundedWords n)) (K : ℕ) :
    ¬(List.replicate 2 a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten := by
  intro hsub
  obtain ⟨hbprim, _, hbcan, hbnest⟩ :=
    (pow_mem_secondRelators_iff hn (boundedWords n) b).mp hb
  have hbcyc := cyclicallyReduced_of_pow b n hn hbcan.1
  by_cases hlen : b.toWord.length ≤ a.toWord.length
  · obtain ⟨k, hak⟩ := exists_rotate_eq_of_long_power_infix a b ha hbprim
      hcan.1 hbcyc 2 K (Nat.succ_pos 1)
      (by rw [two_mul]; exact Nat.add_le_add_left hlen a.toWord.length) hsub
    have hrel := second_relator_root_rotate hτ hn b hb k
    rw [← hak] at hrel
    exact hnot (Or.inr hrel)
  · obtain ⟨c, hc, hccyc, _, hca⟩ := exists_second_relator_cyclicPowerSubword
      hτ hn (periodicExtension_boundedWords hτ n) a ha hcan hnot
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
    exact hbnest c hccyc hc.ne_one hnest

theorem rotated_primitive_pow_not_mem_rankTwo {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n))
    (k : ℕ) :
    (FreeGroup.mk (a.toWord.rotate k)) ^ n ∉
      OneRelators n ∪ SecondRelators τ n (boundedWords n) := by
  let d := FreeGroup.mk (a.toWord.rotate k)
  have hdword : d.toWord = a.toWord.rotate k := by
    rw [FreeGroup.toWord_mk,
      (cyclicallyReduced_rotate a.toWord hcyc k).isReduced.reduce_eq]
  have hnotOld : a ^ n ∉ OneHistory n := by
    intro hmem
    rcases hmem with hone | hone
    · exact primitive_power_ne_one hn ha hone
    · exact hnot (Or.inl hone)
  intro hmem
  rcases hmem with hone | htwo
  · exact rotated_primitive_pow_not_mem_oneHistory hn a ha hcyc hnotOld k (Or.inr hone)
  · have hback : (a.toWord.rotate k).rotate
        (a.toWord.length - k % a.toWord.length) = a.toWord := by
      have h := (List.rotate_eq_iff (l := a.toWord)
        (l' := a.toWord.rotate k) (n := k)).mp rfl
      simpa only [List.length_rotate] using h.symm
    have hdback : FreeGroup.mk (d.toWord.rotate
        (a.toWord.length - k % a.toWord.length)) = a := by
      rw [hdword, hback, FreeGroup.mk_toWord]
    have hreturn := second_relator_root_rotate hτ hn d htwo
      (a.toWord.length - k % a.toWord.length)
    rw [hdback] at hreturn
    exact hnot (Or.inr hreturn)

/-- The preceding two-copy exclusion holds at every actual starting phase.
No exact-rank nesting witness or new canonical-stage law is assumed. -/
theorem second_relator_overlap_lt_two_periods {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n) (a b : FreeGroup (Fin m))
    (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n (boundedWords n) (OneHistory n) a)
    (hnot : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n))
    (hb : b ^ n ∈ SecondRelators τ n (boundedWords n))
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
  have hdcan := hcan.rotate (periodicExtension_boundedWords hτ n)
    (fun b hb hcyc hnot k => rotated_primitive_pow_not_mem_oneHistory hn b hb hcyc hnot k)
      P.length
  have hdnot := rotated_primitive_pow_not_mem_rankTwo hτ hn a ha hcan.1 hnot P.length
  have hdpre : u <+: (List.replicate (N + 1) d.toWord).flatten := by
    rw [hdword]
    exact hpre
  have hcopies : (List.replicate 2 d.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix d.toWord (Nat.le_add_left 2 (N + 1)))
      (hdpre.trans (flatten_replicate_prefix d.toWord (Nat.le_add_right (N + 1) 2)))
    simpa only [length_repetition, hdlen] using hlong
  exact not_two_periods_in_second_relator_power hτ hn d b (ha.rotate P.length)
    hdcan hdnot hb K (hcopies.isInfix.trans hub)

/-- Literal periodic-window localization for the actual native rank-two
relators. It preserves the complete fractional word, its root, and its phase. -/
theorem second_relator_fraction_in_three_period_windows {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n) (a b : FreeGroup (Fin m))
    (ha : IsPrimitive a)
    (hcan : CyclicCanonical τ n (boundedWords n) (OneHistory n) a)
    (hnot : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n))
    (hb : b ^ n ∈ SecondRelators τ n (boundedWords n))
    (L R u : List (Fin m × Bool)) (N K : ℕ) (hN : 2 ≤ N)
    (hperiod : u <:+: (List.replicate K b.toWord).flatten)
    (hu : u <:+: L ++ (List.replicate N a.toWord).flatten ++ R) :
    u <:+: L ++ (List.replicate 2 a.toWord).flatten ∨
      u <:+: (List.replicate 2 a.toWord).flatten ++ R ∨
      u <:+: (List.replicate 3 a.toWord).flatten := by
  apply infix_two_end_windows_or_three_copies L a.toWord R u N hN hu
  · intro hcopies
    exact not_two_periods_in_second_relator_power hτ hn a b ha hcan hnot hb K
      (hcopies.trans hperiod)
  · intro hinside
    exact second_relator_overlap_lt_two_periods hτ hn a b ha hcan hnot hb N K u
      hinside hperiod

/-- The actual rank-one canonical language with a rank-two fractional-power
bound. This is a semicanonical domain, not a substitute canonical language. -/
def rankTwoSemicanonicalWords {m : ℕ} (τ n q : ℕ) : Set (FreeGroup (Fin m)) :=
  {W | W ∈ boundedWords n ∧
    RankStabilization.FractionalBound n (SecondRelators τ n (boundedWords n)) q W.toWord}

/-- Native rank-two semicanonical gluing. The bound is inherited exactly
from the two endpoint words, without any loss or current triangle theorem. -/
theorem periodicExtension_rankTwoSemicanonicalWords {m τ n : ℕ}
    (hτ : 3 ≤ τ) (hn : 0 < n) (q : ℕ) :
    PeriodicExtension (m := m) τ n (rankTwoSemicanonicalWords τ n q)
      (OneHistory n ∪ SecondRelators τ n (boundedWords n)) := by
  intro a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN
  have hτtwo : 2 ≤ τ := (Nat.le_succ 2).trans hτ
  have hnotOld : a ^ n ∉ OneHistory n := fun h => hnot (Or.inl h)
  have hnotTwo : a ^ n ∉ OneRelators n ∪ SecondRelators τ n (boundedWords n) := by
    intro hmem
    rcases hmem with hone | htwo
    · exact hnot (Or.inl (Or.inr hone))
    · exact hnot (Or.inr htwo)
  have hbase := periodicExtension_boundedWords hτtwo n a ha hnotOld
    L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁.1 hcan₂.1 N hN
  have hcanPeriod : CyclicCanonical τ n (boundedWords n) (OneHistory n) a :=
    cyclicCanonical_of_occurrence hτtwo ha hnotOld
      ⟨L₁ * a ^ τ * R₁, hcan₁.1, L₁.toWord, R₁.toWord,
        (toWord_mul_pow_reduced L₁ a R₁ τ hred₁).symm⟩
  refine ⟨⟨hbase.1, ?_⟩, hbase.2⟩
  intro b hbprim hbcyc hb K u hperiod hu
  rw [toWord_mul_pow_reduced L₁ a R₂ N hbase.2] at hu
  have hwhere := second_relator_fraction_in_three_period_windows hτtwo hn
    a b ha hcanPeriod hnotTwo hb L₁.toWord R₂.toWord u N K (hτtwo.trans hN) hperiod hu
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

theorem periodicExtension_rankTwoSemicanonicalWords_fourteen {m n : ℕ}
    (hn : 0 < n) (q : ℕ) :
    PeriodicExtension (m := m) 14 n (rankTwoSemicanonicalWords 14 n q)
      (OneHistory n ∪ SecondRelators 14 n (boundedWords n)) :=
  periodicExtension_rankTwoSemicanonicalWords (Nat.le_add_right 3 11) hn q

end BurnsideX.Proof.Nesting
