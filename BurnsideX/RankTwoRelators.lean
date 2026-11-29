/-
Portions adapted from BurnsideART by Elias Judin and Stefano Rocca,
licensed under the Apache License, Version 2.0. This adaptation specializes
the relator and cyclic-power arguments to their low-rank hypotheses.
-/
module

public import ART.Semicanonical.WinnerOutputInterface
import BurnsideX.RankOne
import ART.CyclicWords
import ART.Powers.CyclicCanonical
import ART.Relators.Stability
import ART.Rank.PeriodicRunWindows
import ART.Rank.RankOneGluing
import ART.Rank.RankOneClosure
import ART.Semicanonical.WinnerRun
import ART.Turns.ComplementLength

/-!
# Low-rank relators and canonical words

Rank-one signed-run normal forms give cyclic closure and the rank-two relator
laws. A shortest-word argument prepares representatives for the rank-two
winner run. The winner rule also applies directly when there are no marks.
-/

public section

namespace BurnsideX

open ART

private theorem primitive_pow_mem_canonical_words_one {m n : ℕ} (hn : Odd n)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hnot : b ^ n ∉ (⋃ j ≤ 1, relators n j))
    (hocc : ∃ A ∈ canonicalWords n 1,
      (List.replicate 15 b.toWord).flatten <:+: A.toWord) (N : ℕ) :
    b ^ N ∈ canonicalWords n 1 := by
  obtain ⟨A, hA, hocc⟩ := hocc
  by_cases hN : N ≤ 15
  · apply canonicalWords_one_subword n hn A (b ^ N) hA
    rw [word_pow_of_cyclicallyReduced b hbcyc]
    exact (flatten_replicate_prefix b.toWord hN).isInfix.trans hocc
  · have hbase : b ^ 15 ∈ canonicalWords n 1 := by
      apply canonicalWords_one_subword n hn A (b ^ 15) hA
      rwa [word_pow_of_cyclicallyReduced b hbcyc]
    have hcan : 1 * b ^ 15 * 1 ∈ canonicalWords n 1 := by
      simpa only [one_mul, mul_one] using hbase
    have hred : FreeGroup.IsReduced ((1 : FreeGroup (Fin m)).toWord ++
        (List.replicate 15 b.toWord).flatten ++ (1 : FreeGroup (Fin m)).toWord) := by
      simp only [FreeGroup.toWord_one, List.nil_append, List.append_nil,
        ← word_pow_of_cyclicallyReduced b hbcyc]
      exact FreeGroup.isReduced_toWord
    have hnew := rankOne_extend n hn b hb hnot 1 1 1 1 hred hred hcan hcan N (by omega)
    simpa only [one_mul, mul_one] using hnew.1

/-- Every power of a rank-one cyclically canonical word is a rank-one
canonical word. The signed-run gluing argument works for every odd exponent. -/
theorem pow_mem_canonical_words_one_of_cyclically_canonical {m n : ℕ} (hn : Odd n)
    (a : FreeGroup (Fin m)) (ha : IsCyclicallyCanonical n 1 a) (N : ℕ) :
    a ^ N ∈ canonicalWords n 1 := by
  obtain ⟨hacyc, ⟨A, hA, hocc⟩, b, k, hb, hk, hroot, hnot⟩ :=
    (isCyclicallyCanonical_pos_iff n 1 (Nat.succ_pos 0) a).mp ha
  have hbcyc := cyclicallyReduced_of_pow b k hk (hroot ▸ hacyc)
  have hpower : (List.replicate 15 a.toWord).flatten =
      (List.replicate (k * 15) b.toWord).flatten := by
    rw [hroot, flatten_replicate_word_pow b hbcyc]
  have hprefix := flatten_replicate_prefix b.toWord (show 15 ≤ k * 15 by omega)
  rw [← hpower] at hprefix
  rw [hroot, ← pow_mul]
  exact primitive_pow_mem_canonical_words_one hn b hb hbcyc hnot
    ⟨A, hA, hprefix.isInfix.trans hocc⟩ (k * N)

/-- Rank-one cyclically canonical words are closed under positive powers for
every odd modulus. -/
theorem pow_is_cyclically_canonical_one {m n : ℕ} (hn : Odd n)
    (a : FreeGroup (Fin m)) (ha : IsCyclicallyCanonical n 1 a) (N : ℕ) (hN : 0 < N) :
    IsCyclicallyCanonical n 1 (a ^ N) := by
  obtain ⟨hacyc, _, b, k, hb, hk, hroot, hnot⟩ :=
    (isCyclicallyCanonical_pos_iff n 1 (Nat.succ_pos 0) a).mp ha
  have hcyc : FreeGroup.IsCyclicallyReduced (a ^ N).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc]
    exact hacyc.flatten_replicate N
  apply (isCyclicallyCanonical_pos_iff n 1 (Nat.succ_pos 0) _).mpr
  refine ⟨hcyc, ⟨(a ^ N) ^ 15, ?_, ?_⟩, b, k * N, hb, Nat.mul_pos hk hN, ?_, hnot⟩
  · rw [← pow_mul]
    exact pow_mem_canonical_words_one_of_cyclically_canonical hn a ha (N * 15)
  · rw [word_pow_of_cyclicallyReduced _ hcyc]
  · rw [hroot, pow_mul]

/-- Rotation preserves rank-one cyclic canonicality for every odd modulus. -/
theorem is_cyclically_canonical_one_rotate {m n : ℕ} (hn : Odd n)
    (a : FreeGroup (Fin m)) (ha : IsCyclicallyCanonical n 1 a) (j : ℕ) :
    IsCyclicallyCanonical n 1 (FreeGroup.mk (a.toWord.rotate j)) := by
  obtain ⟨hacyc, _, b, k, hb, hk, hroot, hnot⟩ :=
    (isCyclicallyCanonical_pos_iff n 1 (Nat.succ_pos 0) a).mp ha
  have hrotcyc := cyclicallyReduced_rotate a.toWord hacyc j
  have hrotword : (FreeGroup.mk (a.toWord.rotate j)).toWord = a.toWord.rotate j := by
    rw [FreeGroup.toWord_mk, hrotcyc.isReduced.reduce_eq]
  have hbcyc := cyclicallyReduced_of_pow b k hk (hroot ▸ hacyc)
  have hrotroot : FreeGroup.mk (a.toWord.rotate j) =
      (FreeGroup.mk (b.toWord.rotate j)) ^ k := by
    rw [pow_mk_rotate_of_cyclicallyReduced b hbcyc k j, ← hroot]
  have hrotpower := rotate_isInfix_double (List.replicate 15 a.toWord).flatten j
  rw [rotate_flatten_replicate, ← List.flatten_append, ← List.replicate_add] at hrotpower
  obtain ⟨f, hf⟩ := exists_rank_construction_hypotheses_through_one m n hn
  have hcore : ∀ i, i ≤ 1 → RankCoreHypotheses m n i f :=
    fun i hi => (hf i hi).toRankCoreHypotheses
  apply (isCyclicallyCanonical_pos_iff n 1 (Nat.succ_pos 0) _).mpr
  refine ⟨by rwa [hrotword], ⟨a ^ 30, ?_, ?_⟩, FreeGroup.mk (b.toWord.rotate j), k,
    hb.rotate j, hk, hrotroot, rotated_pow_not_mem_relators_upto hcore b hbcyc hnot j⟩
  · exact pow_mem_canonical_words_one_of_cyclically_canonical hn a ha 30
  · rw [hrotword, word_pow_of_cyclicallyReduced a hacyc]
    exact hrotpower

/-- Rank-two relators are closed under inversion for every odd exponent. -/
theorem relators_two_inv {m n : ℕ} (hn : Odd n) (x : FreeGroup (Fin m))
    (hx : x ∈ relators n 2) : x⁻¹ ∈ relators n 2 := by
  have hnpos : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨f, hf⟩ := exists_rank_construction_hypotheses_through_one m n hn
  have hcore : ∀ i, i ≤ 2 - 1 → RankCoreHypotheses m n i f :=
    fun i hi => (hf i hi).toRankCoreHypotheses
  exact relators_inv_of_core n 2 hnpos (Nat.succ_pos 1) hcore x hx

/-- Rank-two relators are closed under cyclic rotation for every odd exponent. -/
theorem relators_two_rotate {m n : ℕ} (hn : Odd n) (x : FreeGroup (Fin m))
    (hx : x ∈ relators n 2) (j : ℕ) : FreeGroup.mk (x.toWord.rotate j) ∈ relators n 2 := by
  have hnpos : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨a, ha, hlen, hpow, hcan, hperiods⟩ := (mem_relators_two_iff n x).mp hx
  have hacyc := cyclicallyReduced_of_pow a n hnpos (hpow ▸ hcan.cyclicallyReduced)
  have hrotpow := pow_mk_rotate_of_cyclicallyReduced a hacyc n j
  rw [← hpow] at hrotpow
  apply (mem_relators_two_iff n _).mpr
  refine ⟨FreeGroup.mk (a.toWord.rotate j), ha.rotate j, ?_, hrotpow.symm,
    is_cyclically_canonical_one_rotate hn x hcan j, ?_⟩
  · rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hacyc j).isReduced.reduce_eq,
      List.length_rotate]
    exact hlen
  · intro b hbcyc hb hsub
    exact hperiods b hbcyc hb (hsub.of_rotate_ambient hacyc j)

/-- All the nonvacuous rank-two relator fields of IH 3 hold for every odd exponent. -/
theorem relators_two_invariants (m n : ℕ) (hn : Odd n) :
    (∀ x ∈ relators (m := m) n 2, x⁻¹ ∈ relators n 2) ∧
    (∀ x ∈ relators (m := m) n 2, ∀ j, FreeGroup.mk (x.toWord.rotate j) ∈ relators n 2) ∧
    (∀ i < 2, Disjoint (relators (m := m) n i) (relators n 2)) ∧
    (∀ x ∈ relators (m := m) n 2,
      ∃ a, IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧ x = a ^ n) := by
  have hnpos : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  exact ⟨relators_two_inv hn, relators_two_rotate hn,
    fun i hi => relators_disjoint_of_lt n hnpos i 2 hi,
    relator_exists_primitive_root n 2 hnpos (Nat.succ_pos 1)⟩

/-- A rank-one cyclically canonical primitive whose n-th power has not
appeared through rank two cyclically contains a period from rank one or two. -/
theorem exists_low_rank_relator_cyclic_power_subword {m n : ℕ} (hn : Odd n)
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : IsCyclicallyCanonical n 1 x)
    (hnot : x ^ n ∉ (⋃ j ≤ 2, relators n j)) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ relators n 1 ∨ a ^ n ∈ relators n 2) ∧ IsCyclicPowerSubword a x := by
  have hnpos : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  suffices h : ∀ L : ℕ, ∀ x : FreeGroup (Fin m), x.toWord.length = L →
      IsPrimitive x → IsCyclicallyCanonical n 1 x →
      x ^ n ∉ (⋃ j ≤ 2, relators n j) →
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧
        (a ^ n ∈ relators n 1 ∨ a ^ n ∈ relators n 2) ∧ IsCyclicPowerSubword a x by
    exact h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hlen hx hcan hnot
    have hxpos : 0 < x.toWord.length := List.length_pos_iff.mpr
      (fun h => hx.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have hxlong : 1 < x.toWord.length := by
      by_contra hshort
      have hxone : x.toWord.length = 1 := by omega
      exact hnot (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨by omega,
        (mem_relators_one_iff n (x ^ n)).mpr ⟨x, hxone, rfl⟩⟩⟩)
    by_contra hno
    apply hnot
    refine Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
    apply (mem_relators_two_iff n (x ^ n)).mpr
    refine ⟨x, hx, hxlong, rfl,
      pow_is_cyclically_canonical_one hn x hcan n hnpos, ?_⟩
    intro d hdcyc hd hdx
    obtain ⟨b, hb, hbcyc, hbx⟩ := exists_primitive_cyclicPowerSubword hd hdcyc hdx
    have hbnot : b ^ n ∉ (⋃ j ≤ 2, relators n j) := by
      intro hfull
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hfull
      obtain ⟨hjbound, hbj⟩ := Set.mem_iUnion.mp hj
      have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjcases with hj0 | hj1 | hj2
      · subst j
        rw [relators_zero, Set.mem_singleton_iff] at hbj
        rcases pow_eq_one_iff.mp hbj with hb1 | hn0
        · exact hb.ne_one hb1
        · omega
      · exact hno ⟨b, hb, hbcyc, Or.inl (by simpa only [hj1] using hbj), hbx⟩
      · exact hno ⟨b, hb, hbcyc, Or.inr (by simpa only [hj2] using hbj), hbx⟩
    have hbnot₁ : b ^ n ∉ (⋃ j ≤ 1, relators n j) := by
      intro hearly
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
      obtain ⟨hjbound, hbj⟩ := Set.mem_iUnion.mp hj
      exact hbnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by omega, hbj⟩⟩)
    have hbcan := hcan.subperiod hb hbx hbnot₁
    have hshort : b.toWord.length < L := by
      rw [← hlen]
      exact length_lt_of_isCyclicPowerSubword hb hbx
    obtain ⟨a, ha, hacyc, harel, hab⟩ :=
      ih b.toWord.length hshort b rfl hb hbcan hbnot
    exact hno ⟨a, ha, hacyc, harel, hab.trans hbx⟩

/-- The two rank-two clauses of IH 5 hold for every positive exponent. -/
theorem relators_two_small_cancellation {m n : ℕ} (hn : 0 < n)
    (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ 2) (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ relators n i) (hy : y ^ n ∈ relators n 2)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    (i < 2 → c.length < 2 * y.toWord.length) ∧
      (i = 2 → x ≠ y → x.toWord.length ≤ y.toWord.length →
        c.length < min (16 * x.toWord.length) (2 * y.toWord.length)) := by
  obtain ⟨hxprim, hxcyc⟩ := root_properties_of_pow_mem_relators n i hn (by omega) x hx
  obtain ⟨hyprim, hycyc⟩ := root_properties_of_pow_mem_relators n 2 hn (Nat.succ_pos 1) y hy
  have hcommon (hxy : x ≠ y) := common_prefix_length_lt_of_distinct_primitives
    x y hxprim hyprim hxcyc hycyc hxy n hn c hcx hcy
  constructor
  · intro hlt
    have hi₁ : i = 1 := by omega
    subst i
    have hxy : x ≠ y := by
      intro hEq
      apply Set.disjoint_left.mp (relators_disjoint_of_lt n hn 1 2 (Nat.lt_succ_self 1)) hx
      rwa [hEq]
    obtain ⟨a, halen, hpow⟩ := (mem_relators_one_iff n _).mp hx
    have hxlen : x.toWord.length = 1 := by
      rw [pow_left_injective (Nat.ne_of_gt hn) hpow]
      exact halen
    have h := hcommon hxy
    simp only [hxlen, Nat.gcd_one_left] at h
    omega
  · intro hEq hxy hlen
    subst i
    by_cases h15 : 15 ≤ n
    · exact relators_same_rank_smallCancellation n 2 h15 (Nat.succ_pos 1) x y hx hy hxy hlen
        c hcx hcy
    · have hsum : c.length < x.toWord.length + y.toWord.length :=
        (hcommon hxy).trans_le (Nat.sub_le _ _)
      have hxpos : 0 < x.toWord.length := List.length_pos_iff.mpr
        (fun hw => hxprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp hw))
      have hcle := hcx.length_le
      rw [word_pow_of_cyclicallyReduced x hxcyc, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul] at hcle
      have hmul := Nat.mul_lt_mul_of_pos_right (show n < 16 by omega) hxpos
      exact lt_min (hcle.trans_lt hmul) (by omega)

/-- A literal repetition of a rank-two root contains no run of fifteen copies
of a single signed letter. -/
theorem rank_two_repeated_root_run_lt_fifteen {m n : ℕ} (hn : 0 < n)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n 2)
    (K k : ℕ) (c : Fin m × Bool)
    (hrun : List.replicate k c <:+: (List.replicate K a.toWord).flatten) :
    k < 15 := by
  by_contra hlarge
  have hpre : List.replicate 15 c <+: List.replicate k c := by
    refine ⟨List.replicate (k - 15) c, ?_⟩
    rw [← List.replicate_add, show 15 + (k - 15) = k by omega]
  have h15 := hpre.isInfix.trans hrun
  by_cases hlen : 15 ≤ a.toWord.length
  · obtain ⟨b, _, _, hpow, _, hperiods⟩ := (mem_relators_two_iff n _).mp ha
    rw [← pow_left_injective (Nat.ne_of_gt hn) hpow] at hperiods
    let d : FreeGroup (Fin m) := FreeGroup.mk [c]
    have hdword : d.toWord = [c] := by
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
    have hdcyc : FreeGroup.IsCyclicallyReduced d.toWord := by
      rw [hdword]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have hdne : d ≠ 1 := by
      intro heq
      have hw := congrArg FreeGroup.toWord heq
      simp only [hdword, FreeGroup.toWord_one, List.cons_ne_nil] at hw
    have hpower : (List.replicate 15 d.toWord).flatten <:+:
        (List.replicate K a.toWord).flatten := by
      simpa only [hdword, List.flatten_replicate_singleton] using h15
    have hcyclic := isCyclicPowerSubword_of_infix_repetitions K hpower
      (by simpa only [hdword, List.flatten_replicate_singleton, List.length_replicate] using hlen)
    exact hperiods d hdcyc hdne hcyclic
  · have haprim := (root_properties_of_pow_mem_relators n 2 hn (Nat.succ_pos 1) a ha).1
    have hnot : a ^ n ∉ (⋃ j ≤ 1, relators n j) :=
      relator_not_mem_earlier_of_definition n 2 hn (Nat.succ_pos 1) _ ha
    have hnonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a haprim hnot
    have hshort := constant_run_overlap_lt_period a.toWord
      (List.replicate 15 c) K 15 c hnonconstant h15 (List.infix_refl _)
    simp only [List.length_replicate] at hshort
    omega

/-- Rank-two relator fractions satisfy the rank-one balance bound once
the permitted run length is at least fourteen. -/
theorem rank_two_fraction_mem_canonical_words_one {m n : ℕ} (hn : Odd n)
    (hbound : 14 ≤ n / 2) (a U : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n 2) (K : ℕ)
    (hu : U.toWord <:+: (List.replicate K a.toWord).flatten) :
    U ∈ canonicalWords n 1 := by
  apply (canonicalWords_one_iff n hn U).mpr
  intro i bit k hrun
  have hnpos : 0 < n := by omega
  have hshort := rank_two_repeated_root_run_lt_fifteen hnpos a ha K k (i, bit) (hrun.trans hu)
  omega

/-! ## Immediate canonicality from the empty winner run -/

/-- Below the first mark threshold, the actual winner run has no marked
occurrence and returns its input unchanged. -/
theorem is_rank_winner_output_self_of_short_fractions {m n s : ℕ} (hn : 0 < n)
    (hs : 0 < s) (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (t : ℚ) (ht : t < 78) (htmu : t ≤ (n : ℚ) - 123)
    (hshort : ¬HasLargeRankPower n s t A) : IsRankWinnerOutput n s A A := by
  classical
  have hmu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A :=
    fun h => hshort (h.mono_threshold htmu)
  apply (isRankWinnerOutput_iff n s A A).mpr
  refine ⟨hA, hmu, 0, Fin.elim0, Fin.elim0, Fin.elim0, (fun _ => A),
    (fun _ => Fin.elim0), (fun _ => Fin.elim0), (fun _ => Fin.elim0), (fun _ => Fin.elim0),
    (fun _ => Fin.elim0), (fun _ => Fin.elim0), (fun _ => Fin.elim0), (fun _ => Fin.elim0),
    (fun _ => Fin.elim0), (fun _ => Fin.elim0),
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, (fun _ => false), ?_, rfl⟩
  constructor
  · constructor
    · constructor
      case source => rfl
      case complete =>
        ext occ
        constructor
        · rintro ⟨j, _⟩
          exact j.elim0
        · rintro ⟨hmax, a, ha, K, hK, h78⟩
          have hroot := root_properties_of_pow_mem_relators n s hn hs a ha
          have hapos : (0 : ℚ) < a.toWord.length := by
            apply Nat.cast_pos.mpr
            exact List.length_pos_iff.mpr
              (fun heq => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp heq))
          have hbound : (78 : ℚ) * a.toWord.length ≤ occ.2.1.length := by
            exact_mod_cast h78
          have hword := ((isMaximalRankOccurrence_iff n s A occ.1 occ.2.1 occ.2.2).mp
            hmax).2.1
          apply (hshort ?_).elim
          exact (hasLargeRankPower_iff n s t A).mpr
            ⟨a, hroot.1, hroot.2, ha, K, occ.2.1, hK.isInfix, ⟨occ.1, occ.2.2, hword.symm⟩,
              (mul_lt_mul_of_pos_right ht hapos).trans_le hbound⟩
      case stage =>
        intro T
        constructor <;> first | exact hA | (intro j; exact j.elim0)
      all_goals first | (intro j; exact j.elim0) | (intro _ j; exact j.elim0)
    · constructor <;> first | (intro j; exact j.elim0) | (intro _ j; exact j.elim0)
    · constructor <;> (intro j; exact j.elim0)
    · constructor <;> (intro j; exact j.elim0)
    all_goals intro j; exact j.elim0
  · constructor <;> (intro j; exact j.elim0)

/-- The exact immediate-canonicality clause IH 4 holds at every successor rank
when the exponent is at least 92 and below 310, including 301. -/
theorem mem_canonical_words_of_immediate_of_lt_310 {m n s : ℕ}
    (hlo : 92 ≤ n) (hhi : n < 310) (hs : 2 ≤ s) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1))
    (hshort : ¬HasLargeRankPower n s ((n : ℚ) / 2 - 5 * 15 - 2) A) :
    A ∈ canonicalWords n s := by
  have hloQ : (92 : ℚ) ≤ n := Nat.cast_le.mpr hlo
  have hhiQ : (n : ℚ) < 310 := Nat.cast_lt.mpr hhi
  apply (canonicalWords_succ_iff_winner_output n s hs A).mpr
  refine ⟨A, hA, ?_, is_rank_winner_output_self_of_short_fractions (by omega) (by omega)
    A hA ((n : ℚ) / 2 - 5 * 15 - 2) (by linarith) (by linarith) hshort⟩
  intro h
  exact hshort (h.mono_threshold (by linarith))

/-! ## Rank-two quotient representatives before the winner run -/

private theorem exists_shorter_representative_of_large_fraction {m n : ℕ} (hn : 0 < n)
    (N : Subgroup (FreeGroup (Fin m))) [N.Normal] (x a : FreeGroup (Fin m))
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord) (hapos : 0 < a.toWord.length)
    (haN : a ^ n ∈ N) (K : ℕ) (u : List (Fin m × Bool))
    (hperiod : u <:+: (List.replicate K a.toWord).flatten) (hsub : u <:+: x.toWord)
    (hlarge : (n : ℚ) / 2 * a.toWord.length < u.length) :
    ∃ y : FreeGroup (Fin m), QuotientGroup.mk' N y = QuotientGroup.mk' N x ∧
      y.toWord.length < x.toWord.length := by
  let q := QuotientGroup.mk' N
  obtain ⟨P, Q, hcut, hprefix⟩ := exists_cyclic_cut_of_replicate_infix a.toWord u K hperiod
  let b := FreeGroup.mk (Q ++ P)
  have hrot : a.toWord.rotate P.length = Q ++ P := by
    rw [hcut, List.rotate_append_length_eq]
  have hbcyc : FreeGroup.IsCyclicallyReduced (Q ++ P) := by
    rw [← hrot]
    exact cyclicallyReduced_rotate a.toWord hacyc P.length
  have hbword : b.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk, hbcyc.isReduced.reduce_eq]
  rw [← hbword] at hbcyc hprefix
  have hblen : b.toWord.length = a.toWord.length := by
    rw [hbword, ← hrot, List.length_rotate]
  have hav : a = FreeGroup.mk P * FreeGroup.mk Q := by
    rw [FreeGroup.mul_mk, ← hcut, FreeGroup.mk_toWord]
  have hbv : b = FreeGroup.mk Q * FreeGroup.mk P := by
    rw [FreeGroup.mul_mk]
  have hbconj : b = (FreeGroup.mk P)⁻¹ * a * FreeGroup.mk P := by
    rw [hav, hbv, inv_mul_cancel_left]
  have hqa : q (a ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr haN
  have hbconjpow : b ^ n = (FreeGroup.mk P)⁻¹ * a ^ n * FreeGroup.mk P := by
    calc
      _ = ((FreeGroup.mk P)⁻¹ * a * ((FreeGroup.mk P)⁻¹)⁻¹) ^ n := by
        rw [inv_inv, ← hbconj]
      _ = _ := by rw [conj_pow, inv_inv]
  have hqb : q (b ^ n) = 1 := by
    rw [hbconjpow, map_mul, map_mul, hqa, mul_one, map_inv, inv_mul_cancel]
  let v := (b ^ n)⁻¹ * FreeGroup.mk u
  have hvshort : v.toWord.length < u.length := by
    by_cases hu : u.length ≤ n * b.toWord.length
    · have hsum := (complement_prefix_and_length b hbcyc n u (K + 1) hprefix hu v rfl).2
      have htwoQ : (n : ℚ) * a.toWord.length < 2 * (u.length : ℚ) := by
        have htwice := mul_lt_mul_of_pos_left hlarge (show (0 : ℚ) < 2 by norm_num)
        linarith only [htwice]
      have htwo : n * b.toWord.length < 2 * u.length := by
        rw [hblen]
        exact_mod_cast htwoQ
      omega
    · have hperiodlen : u.length ≤ (K + 1) * b.toWord.length := by
        simpa only [PowerRemainder.length_flatten_replicate] using hprefix.length_le
      have hnK : n ≤ K + 1 := by
        by_contra! h
        exact hu (hperiodlen.trans (Nat.mul_le_mul_right _ h.le))
      have hpre : (List.replicate n b.toWord).flatten <+: u := by
        apply List.prefix_of_prefix_length_le (flatten_replicate_prefix b.toWord hnK) hprefix
        rw [PowerRemainder.length_flatten_replicate]
        omega
      obtain ⟨w, hw⟩ := hpre
      have hv : v = FreeGroup.mk w := by
        dsimp only [v]
        rw [← hw, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord,
          inv_mul_cancel_left]
      have hlen := congrArg List.length hw
      rw [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
      have hpos : 0 < n * b.toWord.length := Nat.mul_pos hn (hblen.symm ▸ hapos)
      rw [hv]
      exact (FreeGroup.norm_mk_le (L₁ := w)).trans_lt (by omega)
  obtain ⟨L, R, hword⟩ := hsub
  let y := FreeGroup.mk (L ++ v.toWord ++ R)
  refine ⟨y, ?_, ?_⟩
  · change q y = q x
    have hxword : x = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
      rw [FreeGroup.mul_mk, FreeGroup.mul_mk, hword, FreeGroup.mk_toWord]
    have hyword : y = FreeGroup.mk L * v * FreeGroup.mk R := by
      calc
        y = FreeGroup.mk L * FreeGroup.mk v.toWord * FreeGroup.mk R := by
          rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
        _ = _ := by rw [FreeGroup.mk_toWord]
    rw [hxword, hyword, map_mul, map_mul, map_mul, map_mul]
    simp only [map_mul, map_inv, hqb, inv_one, one_mul]
  · have hlen := congrArg List.length hword
    simp only [List.length_append] at hlen
    have hleny : y.toWord.length ≤ L.length + v.toWord.length + R.length := by
      change (FreeGroup.mk (L ++ v.toWord ++ R)).norm ≤ _
      simpa only [List.length_append] using FreeGroup.norm_mk_le (L₁ := L ++ v.toWord ++ R)
    omega

/-- A shortest representative of any quotient class through rank two
is a rank-one canonical word and has no rank-two fraction longer than half
a relator. In particular, both winner input bounds hold at 301. -/
theorem exists_rank_two_half_bounded_representative {m n : ℕ} (hn : Odd n)
    (x : FreeGroup (Fin m)) :
    ∃ A ∈ canonicalWords n 1, ¬HasLargeRankPower n 2 ((n : ℚ) / 2) A ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 2, relators n i)) A =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 2, relators n i)) x := by
  classical
  have hnpos : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  let N := Subgroup.normalClosure (⋃ i ≤ 2, relators (m := m) n i)
  let q := QuotientGroup.mk' N
  have hex : ∃ k, ∃ A : FreeGroup (Fin m), A.toWord.length = k ∧ q A = q x :=
    ⟨x.toWord.length, x, rfl, rfl⟩
  obtain ⟨A, hAlen, hqA⟩ := Nat.find_spec hex
  have hminimal (y : FreeGroup (Fin m)) (hy : q y = q A) :
      A.toWord.length ≤ y.toWord.length := by
    rw [hAlen]
    exact Nat.find_min' hex ⟨y, rfl, hy.trans hqA⟩
  have hkill (i : ℕ) (hi : i ≤ 2) (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n i) :
      a ^ n ∈ N :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ha⟩⟩)
  refine ⟨A, ?_, ?_, hqA⟩
  · apply (canonicalWords_one_iff n hn A).mpr
    intro i bit k hrun
    by_contra! hk
    let a : FreeGroup (Fin m) := FreeGroup.mk [(i, bit)]
    have haword : a.toWord = [(i, bit)] := by
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
    have hacyc : FreeGroup.IsCyclicallyReduced a.toWord := by
      rw [haword]
      exact FreeGroup.IsCyclicallyReduced.singleton
    have halen : a.toWord.length = 1 := by rw [haword]; rfl
    have hrel : a ^ n ∈ relators n 1 :=
      (mem_relators_one_iff n _).mpr ⟨a, halen, rfl⟩
    have hperiod : List.replicate k (i, bit) <:+: (List.replicate k a.toWord).flatten := by
      rw [haword, List.flatten_replicate_singleton]
    have hlarge : (n : ℚ) / 2 * a.toWord.length < (List.replicate k (i, bit)).length := by
      rw [halen, Nat.cast_one, mul_one, List.length_replicate]
      apply (div_lt_iff₀ (show (0 : ℚ) < 2 by norm_num)).mpr
      exact_mod_cast (show n < k * 2 by omega)
    obtain ⟨y, hqy, hylt⟩ := exists_shorter_representative_of_large_fraction hnpos N A a hacyc
      (by omega) (hkill 1 (Nat.le_succ 1) a hrel) k _ hperiod hrun hlarge
    exact ((hminimal y hqy).not_gt hylt)
  · intro hlarge
    obtain ⟨a, haprim, hacyc, ha, K, u, hperiod, hsub, hmeasure⟩ :=
      (hasLargeRankPower_iff n 2 _ A).mp hlarge
    have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
      (fun heq => haprim.ne_one (FreeGroup.toWord_eq_nil_iff.mp heq))
    obtain ⟨y, hqy, hylt⟩ := exists_shorter_representative_of_large_fraction hnpos N A a hacyc
      hapos (hkill 2 le_rfl a ha) K u hperiod hsub hmeasure
    exact ((hminimal y hqy).not_gt hylt)

/-- Every rank-two quotient class has a source satisfying both of the
upstream winner input bounds for odd exponents at least 246. -/
theorem exists_rank_two_winner_input {m n : ℕ} (hn : Odd n) (hbound : 246 ≤ n)
    (x : FreeGroup (Fin m)) :
    ∃ A ∈ canonicalWords n 1,
      ¬HasLargeRankPower n 2 ((n : ℚ) / 2 + 46) A ∧
      ¬HasLargeRankPower n 2 ((n : ℚ) - 123) A ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 2, relators n i)) A =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 2, relators n i)) x := by
  obtain ⟨A, hA, hhalf, hquot⟩ := exists_rank_two_half_bounded_representative hn x
  have hnQ : (246 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  refine ⟨A, hA, ?_, ?_, hquot⟩
  · intro h
    exact hhalf (h.mono_threshold (by linarith))
  · intro h
    exact hhalf (h.mono_threshold (by linarith only [hnQ]))

/-! ## The quotient directions of IH 8 -/

/-- Equal quotient classes lead to the same selected rank word. The selection
predicate is identical on the two inputs. -/
theorem rank_canonical_form_eq_of_quotient_eq {m n r : ℕ} (x y : FreeGroup (Fin m))
    (hxy : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) x =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) y) :
    rankCanonicalForm n r x = rankCanonicalForm n r y := by
  cases r with
  | zero =>
    rw [rankCanonicalForm_zero, rankCanonicalForm_zero]
    have hmem := QuotientGroup.eq_iff_div_mem.mp hxy
    rwa [rankZero_normalClosure, Subgroup.mem_bot, div_eq_one] at hmem
  | succ r =>
    let q := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
    have hpred : (fun a : FreeGroup (Fin m) => a ∈ canonicalWords n (r + 1) ∧ q a = q x) =
        (fun a : FreeGroup (Fin m) => a ∈ canonicalWords n (r + 1) ∧ q a = q y) := by
      funext a
      rw [show q x = q y from hxy]
    simpa only [rankCanonicalForm, StageRaw.normal_succ_union, StageRaw.chooseRepresentative,
      ← StageRaw.history_eq] using congrArg Classical.epsilon hpred

/-- The two directions of IH 8 already hold for rank-canonical inputs, whose
membership supplies a witness for the choice predicate. -/
theorem rank_canonical_form_eq_iff_of_mem_canonical_words {m n r : ℕ} (hr : 0 < r)
    (x y : FreeGroup (Fin m)) (hx : x ∈ canonicalWords n r) (hy : y ∈ canonicalWords n r) :
    rankCanonicalForm n r x = rankCanonicalForm n r y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) y := by
  refine ⟨?_, rank_canonical_form_eq_of_quotient_eq x y⟩
  intro hxy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  let q := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ k + 1, relators (m := m) n i))
  have hpres (z : FreeGroup (Fin m)) (hz : z ∈ canonicalWords n (k + 1)) :
      q (rankCanonicalForm n (k + 1) z) = q z := by
    have hex : ∃ a : FreeGroup (Fin m), a ∈ canonicalWords n (k + 1) ∧ q a = q z :=
      ⟨z, hz, rfl⟩
    rw [rankCanonicalForm, StageRaw.normal_succ_union]
    exact (Classical.epsilon_spec hex).2
  exact (hpres _ hx).symm.trans ((congrArg q hxy).trans (hpres _ hy))

end BurnsideX
