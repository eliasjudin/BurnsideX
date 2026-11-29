module

public import BurnsideX.PreparedCorridor
public import BurnsideX.RankTwoRelators
public import BurnsideX.TwoRankSeparation
import all BurnsideX.TwoRankSeparation
import BurnsideX.RankOne
import ART.Semicanonical.WinnerRun
import ART.Semicanonical.BandLaws

/-! # The input floor in the fixed fifteen-period ART construction

A negative threshold counts the empty subword as a large fraction whenever
the current rank has a relator. The rank-two relator supplied by any pair of
distinct positive generators makes this obstruction effective.
-/

public section

namespace BurnsideX

open ART

/-- Two distinct positive letters give a rank-two period at every odd exponent at least three. -/
theorem exists_two_letter_rank_two_root {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hmin : 2 ≤ n) :
    ∃ a : FreeGroup (Fin m), a.toWord.length = 2 ∧ a ^ n ∈ relators n 2 := by
  let i := Fin.castLE hm (0 : Fin 2)
  let j := Fin.castLE hm (1 : Fin 2)
  have hij : i ≠ j := fun e => Nat.noConfusion (congrArg Fin.val e)
  let w := [(i, true), (j, true)]
  let a := FreeGroup.mk w
  have hcyw : FreeGroup.IsCyclicallyReduced w := by
    apply (FreeGroup.isCyclicallyReduced_cons_append_iff (L := [])).mpr
    exact ⟨FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, FreeGroup.IsCyclicallyReduced.singleton.isReduced⟩,
      fun _ => rfl⟩
  have hw : a.toWord = w := FreeGroup.toWord_mk.trans hcyw.isReduced.reduce_eq
  have hcy : FreeGroup.IsCyclicallyReduced a.toWord := hw ▸ hcyw
  have hlen : a.toWord.length = 2 := by rw [hw]; rfl
  have hnd : a.toWord.Nodup := by
    rw [hw]
    apply List.nodup_cons.mpr
    exact ⟨fun e => hij (congrArg Prod.fst (List.mem_singleton.mp e)), List.nodup_singleton _⟩
  have hne : a ≠ 1 := by
    intro h
    rw [h, FreeGroup.toWord_one] at hlen
    exact Nat.noConfusion hlen
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hmin
  have hprim : IsPrimitive a := by
    intro b k hk he
    have hb : b ≠ 1 := fun h => hne (he.symm.trans (by rw [h, one_pow]))
    have hbword : b.toWord ≠ [] := fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h)
    have hbcy := cyclicallyReduced_of_pow b k (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hk) (he ▸ hcy)
    have hshort := length_lt_length_pow b hb k hk
    rw [he] at hshort
    have hdouble := (flatten_replicate_prefix b.toWord hk).isInfix
    rw [← word_pow_of_cyclicallyReduced b hbcy k, he] at hdouble
    apply no_short_square_in_nodup_cycle a.toWord b.toWord hnd hbword hshort 1
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil] using hdouble
  have hcan (k : ℕ) : a ^ k ∈ canonicalWords n 1 := by
    apply (canonicalWords_one_iff n hn _).mpr
    intro g sign t hrun
    by_cases htwo : 2 ≤ t
    · have hpre : List.replicate 2 (g, sign) <+: List.replicate t (g, sign) :=
        ⟨List.replicate (t - 2) (g, sign), by rw [← List.replicate_add, Nat.add_sub_of_le htwo]⟩
      have hocc := hpre.isInfix.trans hrun
      rw [word_pow_of_cyclicallyReduced a hcy] at hocc
      exact False.elim (no_short_square_in_nodup_cycle a.toWord [(g, sign)] hnd
        (List.cons_ne_nil _ _) (by rw [hlen]; exact Nat.lt_succ_self 1) k hocc)
    · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge htwo)).trans
        ((Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr hmin)
  have hearly : a ^ n ∉ (⋃ l ≤ 1, relators n l) := by
    intro h
    obtain ⟨l, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hl, hrel⟩ := Set.mem_iUnion.mp h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · rw [relators_zero, Set.mem_singleton_iff] at hrel
      exact (pow_eq_one_iff.mp hrel).elim hne (Nat.ne_of_gt hnpos)
    · obtain ⟨b, hblen, he⟩ := (mem_relators_one_iff _ _).mp hrel
      have hab := pow_left_injective (Nat.ne_of_gt hnpos) he
      rw [← hab, hlen] at hblen
      exact (Nat.ne_of_gt (Nat.lt_succ_self 1)) hblen
  refine ⟨a, hlen, (mem_relators_two_iff _ _).mpr ⟨a, hprim, hlen ▸ Nat.lt_succ_self 1, rfl, ?_, ?_⟩⟩
  · apply (isCyclicallyCanonical_pos_iff _ _ (Nat.succ_pos 0) _).mpr
    refine ⟨?_, ⟨a ^ (n * 15), hcan _, ?_⟩, a, n, hprim, hnpos, rfl, hearly⟩
    · rw [word_pow_of_cyclicallyReduced a hcy]
      exact hcy.flatten_replicate n
    · rw [flatten_replicate_word_pow a hcy, word_pow_of_cyclicallyReduced a hcy]
  · intro b _ hb hsub
    obtain ⟨k, hk⟩ := (isCyclicPowerSubword_iff b a).mp hsub
    have hsize := hk.length_le
    rw [PowerRemainder.length_flatten_replicate, List.length_rotate, hlen] at hsize
    have hpos := List.length_pos_iff.mpr (fun e => hb (FreeGroup.toWord_eq_nil_iff.mp e))
    have hbig : 15 ≤ 15 * b.toWord.length := (Nat.mul_one 15) ▸ Nat.mul_le_mul_left 15 hpos
    exact (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (n := 2) (Nat.succ_pos 12))) (hbig.trans hsize)

/-- Every input has a large fraction at a negative threshold if a root of that rank exists. -/
theorem hasLargeRankPower_of_neg {m n r : ℕ} (hn : 0 < n) (hr : 0 < r) {q : ℚ} (hq : q < 0)
    {a : FreeGroup (Fin m)} (ha : a ^ n ∈ relators n r) (x : FreeGroup (Fin m)) :
    HasLargeRankPower n r q x := by
  obtain ⟨hp, hc⟩ := root_properties_of_pow_mem_relators n r hn hr a ha
  have hlen := List.length_pos_iff.mpr (fun h => hp.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  exact ⟨a, hp, hc, ha, 0, [], List.nil_infix, List.nil_infix,
    mul_neg_of_neg_of_pos hq (Nat.cast_pos.mpr hlen)⟩

/-- The threshold `n - 123 + δ` admits a rank-two input precisely when it is nonnegative.
The identity witnesses sufficiency for this input test. -/
theorem exists_rank_two_input_iff {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hmin : 2 ≤ n) (δ : ℚ) :
    (∃ x : FreeGroup (Fin m), ¬ HasLargeRankPower n 2 ((n : ℚ) - 123 + δ) x) ↔
      123 ≤ (n : ℚ) + δ := by
  rw [sub_add_eq_add_sub]
  constructor
  · rintro ⟨x, hx⟩
    apply le_of_not_gt
    intro h
    obtain ⟨a, _, ha⟩ := exists_two_letter_rank_two_root hm hn hmin
    exact hx (hasLargeRankPower_of_neg ((Nat.succ_pos 1).trans_le hmin) (Nat.succ_pos 1)
      (sub_neg.mpr h) ha x)
  · intro h
    exact ⟨1, not_hasLargeRankPower_one n 2 _ (sub_nonneg.mpr h)⟩

/-- At 101, an additive correction of 22 is the first to admit any rank-two input. -/
theorem exists_rank_two_input_101_iff {m : ℕ} (hm : 2 ≤ m) (δ : ℚ) :
    (∃ x : FreeGroup (Fin m), ¬ HasLargeRankPower 101 2 ((101 : ℚ) - 123 + δ) x) ↔ 22 ≤ δ := by
  refine (exists_rank_two_input_iff hm (show Odd (101 : ℕ) from ⟨50, rfl⟩)
    (Nat.le_add_right 2 99) δ).trans ?_
  change (123 : ℚ) ≤ 101 + δ ↔ 22 ≤ δ
  have hsum : (123 : ℚ) = 101 + 22 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (123 : ℕ) = 101 + 22 from rfl))
  rw [hsum, add_le_add_iff_left]

/-- In the pinned construction every canonical set from rank two onward is empty
for odd exponents in the interval [3, 123). -/
theorem canonicalWords_eq_empty_of_lt_123 {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hmin : 2 ≤ n) (hmax : n < 123) {r : ℕ} (hr : 2 ≤ r) :
    canonicalWords (m := m) n r = ∅ := by
  obtain ⟨a, _, ha⟩ := exists_two_letter_rank_two_root hm hn hmin
  have hneg : (n : ℚ) - 123 < 0 := sub_neg.mpr (Nat.cast_lt.mpr hmax)
  induction r, hr using Nat.le_induction with
  | base =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨A, _, _, hout⟩ := (canonicalWords_succ_iff_winner_output n 2 le_rfl x).mp hx
    exact ((isRankWinnerOutput_iff n 2 A x).mp hout).2.1
      (hasLargeRankPower_of_neg ((Nat.succ_pos 1).trans_le hmin) (Nat.succ_pos 1) hneg ha A)
  | succ r hr ih =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨A, hA, _, _⟩ := (canonicalWords_succ_iff_winner_output n (r + 1)
      (hr.trans (Nat.le_succ r)) x).mp hx
    rw [Nat.add_sub_cancel, ih] at hA
    exact hA

/-- The same input obstruction prevents any relator from being selected after rank two. -/
theorem relators_eq_empty_of_lt_123 {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hmin : 2 ≤ n) (hmax : n < 123) {r : ℕ} (hr : 3 ≤ r) :
    relators (m := m) n r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a, _, _, hc, _⟩ := (mem_relators_ge_three_iff n r
    ((Nat.succ_pos 1).trans_le hmin) hr x).mp hx
  have hprev : 2 ≤ r - 1 := Nat.sub_le_sub_right hr 1
  obtain ⟨_, ⟨A, hA, _⟩, _⟩ := (isCyclicallyCanonical_pos_iff n (r - 1)
    ((Nat.succ_pos 1).trans_le hprev) x).mp hc
  rw [canonicalWords_eq_empty_of_lt_123 hm hn hmin hmax hprev] at hA
  exact hA

/-- At the collapsed ranks the full family of relations is already its second stage. -/
theorem iUnion_relators_eq_through_two_of_lt_123 {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hmin : 2 ≤ n) (hmax : n < 123) :
    (⋃ r, relators (m := m) n r) = ⋃ r ≤ 2, relators n r := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hw
    by_cases hsmall : r ≤ 2
    · exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hsmall, hr⟩⟩
    · rw [relators_eq_empty_of_lt_123 hm hn hmin hmax (Nat.lt_of_not_ge hsmall)] at hr
      exact False.elim hr
  · intro w hw
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hw
    obtain ⟨_, hrel⟩ := Set.mem_iUnion.mp hr
    exact Set.mem_iUnion.mpr ⟨r, hrel⟩

namespace TwoRankSeparation

private theorem symmetrized_mem_one_or_two {m n : ℕ} (hn : Odd n) {r : FreeGroup (Fin m)}
    (hr : SymmetrizedRelator m n r) : r ∈ relators n 1 ∨ r ∈ relators n 2 := by
  obtain ⟨_, hf⟩ := exists_rank_construction_hypotheses_through_one m n hn
  have core := (hf 1 le_rfl).toRankCoreHypotheses
  induction hr with
  | original hi hrel =>
    rcases hi with rfl | rfl
    · exact Or.inl hrel
    · exact Or.inr hrel
  | rotate _ k ih =>
    exact ih.elim (fun h => Or.inl (core.rel_rotate _ h k))
      (fun h => Or.inr (relators_two_rotate hn _ h k))
  | inv _ ih =>
    exact ih.elim (fun h => Or.inl (core.rel_inv _ h))
      (fun h => Or.inr (relators_two_inv hn _ h))

/-- A single period consisting of fifteen copies of one letter and a different letter
cannot occur in any symmetrized relator from rank one or two. -/
theorem two_run_not_infix_relator {m n : ℕ} (hn : Odd n) (hpos : 0 < n)
    {c d : Fin m × Bool} (hcd : c ≠ d) {r : FreeGroup (Fin m)} (hr : SymmetrizedRelator m n r) :
    ¬ List.replicate 15 c ++ [d] <:+: r.toWord := by
  intro hsub
  rcases symmetrized_mem_one_or_two hn hr with h₁ | h₂
  · obtain ⟨a, hlen, he⟩ := (mem_relators_one_iff n _).mp h₁
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp hlen
    have hc : FreeGroup.IsCyclicallyReduced a.toWord := hg ▸ FreeGroup.IsCyclicallyReduced.singleton
    rw [he, word_pow_of_cyclicallyReduced a hc, hg, List.flatten_replicate_singleton] at hsub
    have hcg : c = g := List.eq_of_mem_replicate (hsub.subset
      (List.mem_append_left _ (List.mem_replicate.mpr ⟨Nat.succ_ne_zero 14, rfl⟩)))
    have hdg : d = g := List.eq_of_mem_replicate (hsub.subset (List.mem_append_right _
      (List.mem_singleton_self d)))
    exact hcd (hcg.trans hdg.symm)
  · obtain ⟨a, _ha, hc, he⟩ := relator_exists_primitive_root n 2 hpos (Nat.succ_pos 1) r h₂
    rw [he] at h₂
    rw [he, word_pow_of_cyclicallyReduced a hc] at hsub
    exact (Nat.lt_irrefl 15) (rank_two_repeated_root_run_lt_fifteen hpos a h₂ n 15 c
      (List.infix_append_left.trans hsub))

private theorem two_run_cyclicallyReduced {m : ℕ} (i j : Fin m) :
    FreeGroup.IsCyclicallyReduced (List.replicate 15 (i, true) ++ [(j, true)]) := by
  have red (k : ℕ) : FreeGroup.IsReduced (List.replicate k (i, true) ++ [(j, true)]) := by
    induction k with
    | zero => exact FreeGroup.IsReduced.singleton
    | succ k ih =>
      cases k with
      | zero => exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, ih⟩
      | succ k => exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, ih⟩
  exact FreeGroup.isCyclicallyReduced_cons_append_iff.mpr ⟨red 15, fun _ => rfl⟩

/-- Greendlinger's conclusion gives an explicit infinite-order word in the two-rank quotient.
The literal word is the positive word x^15 y on distinct generators. -/
theorem positive_power_two_run_ne_one {m n : ℕ} (hn : Odd n) (hmin : 64 ≤ n)
    (hG : HasGreendlingerSubword m n) (i j : Fin m) (hij : i ≠ j) (k : ℕ) (hk : 0 < k) :
    PresentedGroup.mk (⋃ r ≤ 2, relators n r)
      ((FreeGroup.mk (List.replicate 15 (i, true) ++ [(j, true)])) ^ k) ≠ 1 := by
  let w := List.replicate 15 (i, true) ++ [(j, true)]
  let A := FreeGroup.mk w
  have hcy : FreeGroup.IsCyclicallyReduced w := two_run_cyclicallyReduced i j
  have hA : A.toWord = w := FreeGroup.toWord_mk.trans hcy.isReduced.reduce_eq
  have hkword : (A ^ k).toWord = (List.replicate k w).flatten := by
    rw [word_pow_of_cyclicallyReduced A (hA ▸ hcy), hA]
  have hlen : w.length = 16 := by rw [List.length_append, List.length_replicate]; rfl
  have hne : (A ^ k).toWord ≠ [] := by
    intro he
    have hzero := congrArg List.length (hkword.symm.trans he)
    rw [PowerRemainder.length_flatten_replicate, hlen, List.length_nil] at hzero
    exact (Nat.ne_of_gt (Nat.mul_pos hk (Nat.succ_pos 15))) hzero
  intro hkill
  have hmk : PresentedGroup.mk (⋃ r ≤ 2, relators n r) (FreeGroup.mk (A ^ k).toWord) = 1 := by
    rw [FreeGroup.mk_toWord]
    exact hkill
  obtain ⟨r, hr, v, hword, hrel, hlong⟩ := hG _ hne FreeGroup.isReduced_toWord hmk
  have hpos : 0 < n := (Nat.succ_pos 63).trans_le hmin
  obtain ⟨b, hb, he⟩ := hr.exists_admissible hpos
  have hblen : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun e => hb.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp e))
  have hrlen : 64 ≤ r.toWord.length := by
    rw [he, word_pow_of_cyclicallyReduced b hb.2.1, PowerRemainder.length_flatten_replicate]
    exact hmin.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hblen)
  have h32 : 32 ≤ v.length := Nat.le_of_mul_le_mul_left
    (show 2 * 32 ≤ 2 * v.length from hrlen.trans hlong.le) (Nat.succ_pos 1)
  rw [hkword] at hword
  have hcopy := replicate_infix_of_long_factor w 1 k v hword (by rw [hlen]; exact h32)
  have hsub : w <:+: r.toWord := by
    simpa only [List.replicate_one, List.flatten_singleton] using hcopy.trans hrel.isInfix
  exact two_run_not_infix_relator hn hpos (fun h => hij (congrArg Prod.fst h)) hr hsub

end TwoRankSeparation

/-- Whenever the two-rank Greendlinger conclusion holds below 123, the
fixed-nesting construction fails the all-powers coverage premise explicitly. -/
theorem exists_pow_not_mem_rankedClosure_of_lt_123 {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hmin : 64 ≤ n) (hmax : n < 123) (hG : TwoRankSeparation.HasGreendlingerSubword m n) :
    ∃ w : FreeGroup (Fin m), w ^ n ∉ Subgroup.normalClosure (⋃ r, relators n r) := by
  let i := Fin.castLE hm (0 : Fin 2)
  let j := Fin.castLE hm (1 : Fin 2)
  have hij : i ≠ j := fun e => Nat.noConfusion (congrArg Fin.val e)
  refine ⟨FreeGroup.mk (List.replicate 15 (i, true) ++ [(j, true)]), ?_⟩
  rw [iUnion_relators_eq_through_two_of_lt_123 hm hn ((Nat.le_add_right 2 62).trans hmin) hmax]
  intro hmem
  apply TwoRankSeparation.positive_power_two_run_ne_one hn hmin hG i j hij n
    ((Nat.succ_pos 63).trans_le hmin)
  exact (QuotientGroup.eq_one_iff _).mpr hmem

end BurnsideX
