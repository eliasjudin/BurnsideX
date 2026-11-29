module

public import ART.Turns.ComplementLength
public import ART.Rank.RankOneInterface
public import ART.Turns.Interface
import ART.Word.PowerRemainder
import BurnsideX.RankOne
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-! # The two input traces of a prepared turn

A six-letter periodic word tests the stand-alone short-complement estimate at
555. Separate integer bounds describe the stronger actual two-triangle cuts.
-/

@[expose] public section

namespace BurnsideX

open ART

/-- A nonempty square of period shorter than a cycle of distinct letters
cannot lie in any repetition of that cycle. -/
theorem no_short_square_in_nodup_cycle {α : Type*} (w s : List α)
    (hw : w.Nodup) (hs : s ≠ []) (hshort : s.length < w.length) (k : ℕ) :
    ¬ s ++ s <:+: (List.replicate k w).flatten := by
  intro h
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix w (s ++ s) k h
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hs
  have hnd : (Q ++ P).Nodup := by
    rw [hcut] at hw
    exact List.perm_append_comm.nodup_iff.mp hw
  have hdouble : (c :: t) ++ [c] <+: (c :: t) ++ (c :: t) :=
    ⟨t, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  have hperiod : Q ++ P <+: (List.replicate (k + 1) (Q ++ P)).flatten := by
    exact ⟨(List.replicate k (Q ++ P)).flatten, by rw [List.replicate_succ, List.flatten_cons]⟩
  have hlen : ((c :: t) ++ [c]).length ≤ (Q ++ P).length := by
    simp only [hcut, List.length_append, List.length_cons] at hshort
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hbad := hnd.sublist (List.prefix_of_prefix_length_le (hdouble.trans hpre) hperiod hlen).sublist
  simp at hbad

private theorem repeated_factor_period_ge {α : Type*} {w root v : List α} (hw : w.Nodup)
    (hroot : root ≠ []) {j k : ℕ} (hr : v <:+: (List.replicate j root).flatten)
    (hwv : v <:+: (List.replicate k w).flatten) (hlong : 2 * root.length ≤ v.length) :
    w.length ≤ root.length := by
  by_contra! hsmall
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix root v j hr
  have hlen : (Q ++ P).length = root.length := by simp only [hcut, List.length_append, Nat.add_comm]
  have hne : Q ++ P ≠ [] := by
    intro h
    exact hroot (List.length_eq_zero_iff.mp (by rw [← hlen, h]; rfl))
  have htwo := List.prefix_of_prefix_length_le
    (flatten_replicate_prefix (Q ++ P) (show 2 ≤ j + 1 + 2 by omega))
    (hpre.trans (flatten_replicate_prefix (Q ++ P) (by omega : j + 1 ≤ j + 1 + 2)))
    (by simpa only [PowerRemainder.length_flatten_replicate, hlen] using hlong)
  have hsquare : (Q ++ P) ++ (Q ++ P) <:+: (List.replicate k w).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil] using htwo.isInfix.trans hwv
  exact no_short_square_in_nodup_cycle w (Q ++ P) hw hne (hlen ▸ hsmall) k hsquare


private def cycleWord : List (Fin 6 × Bool) :=
  [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true)]

private theorem cycleCyclic : FreeGroup.IsCyclicallyReduced cycleWord := by
  simp [cycleWord, FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced]

private theorem cycleWord_nodup : cycleWord.Nodup := by
  simp [cycleWord, Fin.ext_iff]

private theorem cycleRoot : ∃ a : FreeGroup (Fin 6), a.toWord = cycleWord ∧ a ^ 555 ∈ relators 555 2 := by
  let a := FreeGroup.mk cycleWord
  have hw : a.toWord = cycleWord := FreeGroup.toWord_mk.trans cycleCyclic.isReduced.reduce_eq
  have hc : FreeGroup.IsCyclicallyReduced a.toWord := hw ▸ cycleCyclic
  have hlen : a.toWord.length = 6 := by rw [hw]; rfl
  have hnd : a.toWord.Nodup := hw ▸ cycleWord_nodup
  have hne : a.toWord ≠ [] := fun h => by simp [h] at hlen
  have ha : IsPrimitive a := by
    intro b k hk hpow
    have hb := cyclicallyReduced_of_pow b k (by omega) (hpow ▸ hc)
    have hpowWord := word_pow_of_cyclicallyReduced b hb k
    rw [hpow] at hpowWord
    have hbne : b.toWord ≠ [] := by
      intro h
      simp only [FreeGroup.toWord_eq_nil_iff] at h
      exact hne (FreeGroup.toWord_eq_nil_iff.mpr (by simpa [h] using hpow.symm))
    have hbLen := congrArg List.length hpowWord
    rw [PowerRemainder.length_flatten_replicate] at hbLen
    have hshort : b.toWord.length < a.toWord.length := by
      have hbpos := List.length_pos_iff.mpr hbne
      have hmul := Nat.mul_le_mul_right b.toWord.length hk
      omega
    have hsub := flatten_replicate_prefix b.toWord hk
    rw [← hpowWord] at hsub
    have hsub' : b.toWord ++ b.toWord <:+: (List.replicate 1 a.toWord).flatten := by
      simpa [List.replicate_succ] using hsub.isInfix
    exact no_short_square_in_nodup_cycle a.toWord b.toWord hnd hbne hshort 1 hsub'
  have hcanon (k : ℕ) : a ^ k ∈ canonicalWords 555 1 := by
    apply (canonicalWords_one_iff 555 ⟨277, rfl⟩ _).mpr
    intro i b t hrun
    by_contra! hlarge
    rw [word_pow_of_cyclicallyReduced a hc] at hrun
    have hpre : List.replicate 2 (i,b) <+: List.replicate t (i,b) :=
      ⟨List.replicate (t - 2) (i,b), by rw [← List.replicate_add, show 2 + (t - 2) = t by omega]⟩
    have htwo := hpre.isInfix.trans hrun
    apply no_short_square_in_nodup_cycle a.toWord [(i,b)] hnd (by simp) (by rw [hlen]; change 1 < 6; omega) k
    simpa only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] using htwo
  have hpow : (a ^ 555).toWord = (List.replicate 555 a.toWord).flatten := word_pow_of_cyclicallyReduced a hc 555
  have hpowLen : (a ^ 555).toWord.length = 3330 := by
    rw [hpow, PowerRemainder.length_flatten_replicate, hlen]
  have hearly : a ^ 555 ∉ (⋃ j ≤ 1, relators 555 j) := by
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    obtain ⟨hle, hrel⟩ := Set.mem_iUnion.mp hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [relators_zero] at hrel
      have hz : a ^ 555 = 1 := hrel
      simp [hz] at hpowLen
    · obtain ⟨b, hb, he⟩ := (mem_relators_one_iff _ _).mp hrel
      obtain ⟨c, hcword⟩ := List.length_eq_one_iff.mp hb
      have hbcyc : FreeGroup.IsCyclicallyReduced b.toWord := hcword ▸ FreeGroup.IsCyclicallyReduced.singleton
      rw [he, word_pow_of_cyclicallyReduced b hbcyc, PowerRemainder.length_flatten_replicate, hb] at hpowLen
      omega
  refine ⟨a, hw, (mem_relators_two_iff _ _).mpr ⟨a, ha, by omega, rfl, ?_, ?_⟩⟩
  · apply (isCyclicallyCanonical_pos_iff _ _ (Nat.succ_pos 0) _).mpr
    refine ⟨hpow ▸ hc.flatten_replicate 555, ⟨a ^ (555 * 15), hcanon _, ?_⟩,
      a, 555, ha, Nat.succ_pos 554, rfl, hearly⟩
    rw [flatten_replicate_word_pow a hc, word_pow_of_cyclicallyReduced a hc]
  · intro b _ hb ⟨j, hj⟩
    have h := hj.length_le
    rw [PowerRemainder.length_flatten_replicate, List.length_rotate, hlen] at h
    have hbpos := List.length_pos_iff.mpr (fun hz => hb (FreeGroup.toWord_eq_nil_iff.mp hz))
    omega

/-- At exponent 555 all inputs of the bare near-complement estimate can hold
while the left trace has only 467 letters against a cutoff of 468. -/
theorem exists_short_left_trace_at_555 :
    (∃ triangles, ∀ i, i ≤ 1 → RankCoreHypotheses 6 555 i triangles) ∧
    ∃ A B H a : FreeGroup (Fin 6), ∃ x M y u : List (Fin 6 × Bool),
      A.toWord = x ∧ B.toWord = y ∧ H.toWord = u ∧ u = x ++ M ++ y ∧
      ¬HasLargeRankPower 555 2 ((555 : ℚ) / 2 + 46) A ∧
      ¬HasLargeRankPower 555 2 ((555 : ℚ) / 2 + 46) B ∧
      IsMaximalRankOccurrence 555 2 H [] u [] ∧ a ^ 555 ∈ relators 555 2 ∧
      u <+: (List.replicate 555 a.toWord).flatten ∧
      (∀ b : FreeGroup (Fin 6), b ^ 555 ∈ relators 555 2 →
        ¬(List.replicate 46 b.toWord).flatten <:+: M) ∧
      ((a ^ 555)⁻¹ * FreeGroup.mk u).toWord.length < 108 * a.toWord.length ∧
      x.length < 78 * a.toWord.length := by
  obtain ⟨triangles, hprev⟩ := exists_rank_construction_hypotheses_through_one 6 555 ⟨277, rfl⟩
  refine ⟨⟨triangles, fun i hi => (hprev i hi).toRankCoreHypotheses⟩, ?_⟩
  obtain ⟨a, hw, hrel⟩ := cycleRoot
  have hlen : a.toWord.length = 6 := by rw [hw]; rfl
  have hnd : a.toWord.Nodup := hw ▸ cycleWord_nodup
  let W := (List.replicate 555 a.toWord).flatten
  let u := W.take 2683
  let x := u.take 467
  let rest := u.drop 467
  let M := rest.take 275
  let y := rest.drop 275
  have hWlen : W.length = 3330 := by
    change (List.replicate 555 a.toWord).flatten.length = 3330
    rw [PowerRemainder.length_flatten_replicate, hlen]
  have hu : u <+: W := List.take_prefix _ _
  have husz : u.length = 2683 := by simp [u, hWlen]
  have hxsz : x.length = 467 := by simp [x, husz]
  have hrsz : rest.length = 2216 := by simp [rest, husz]
  have hMsz : M.length = 275 := by simp [M, hrsz]
  have hysz : y.length = 1941 := by simp [y, hrsz]
  have hsplit : x ++ M ++ y = u := by
    rw [List.append_assoc, show M ++ y = rest from List.take_append_drop _ _,
      show x ++ rest = u from List.take_append_drop _ _]
  have hx : x <:+: W := (List.take_prefix 467 u).isInfix.trans hu.isInfix
  have hrest : rest <:+: W := (List.drop_suffix 467 u).isInfix.trans hu.isInfix
  have hM : M <:+: W := (List.take_prefix 275 rest).isInfix.trans hrest
  have hy : y <:+: W := (List.drop_suffix 275 rest).isInfix.trans hrest
  have hcyc : FreeGroup.IsCyclicallyReduced a.toWord := hw ▸ cycleCyclic
  have hWred := (hcyc.flatten_replicate 555).isReduced
  have word (v : List (Fin 6 × Bool)) (hv : v <:+: W) : (FreeGroup.mk v).toWord = v :=
    FreeGroup.toWord_mk.trans (hWred.infix hv).reduce_eq
  have hbound (v : List (Fin 6 × Bool)) (hv : v <:+: W) (hsize : v.length ≤ 1941) :
      ¬HasLargeRankPower 555 2 ((555 : ℚ) / 2 + 46) (FreeGroup.mk v) := by
    rintro ⟨b, hb, _, _, K, z, hfrac, hz, hbig⟩
    rw [word v hv] at hz
    have hbpos : (0 : ℚ) < b.toWord.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr (fun h => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)))
    have htwo : 2 * b.toWord.length ≤ z.length := by
      exact_mod_cast (show (2 : ℚ) * b.toWord.length ≤ z.length by linarith only [hbig, hbpos])
    have hmin := repeated_factor_period_ge hnd (fun h => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
      hfrac (hz.trans hv) htwo
    rw [hlen] at hmin
    have hminQ : (6 : ℚ) ≤ b.toWord.length := by exact_mod_cast hmin
    have hmaxQ : (z.length : ℚ) ≤ 1941 := by exact_mod_cast hz.length_le.trans hsize
    linarith only [hbig, hminQ, hmaxQ]
  refine ⟨_, _, _, a, x, M, y, u, word x hx, word y hy, word u hu.isInfix, hsplit.symm,
    hbound x hx (by omega), hbound y hy hysz.le, ?_, hrel, hu, ?_, ?_, ?_⟩
  · apply (isMaximalRankOccurrence_iff _ _ _ _ _ _).mpr
    refine ⟨by omega, by simpa only [List.nil_append, List.append_nil] using word u hu.isInfix,
      ⟨a, 555, hrel, hu⟩, ?_⟩
    intro L' z R' hz _ _ _
    rw [word u hu.isInfix] at hz
    have h := congrArg List.length hz
    simp only [List.length_append] at h
    omega
  · intro b hb hsub
    have hbne : b.toWord ≠ [] := fun h =>
      (root_properties_of_pow_mem_relators 555 2 (Nat.succ_pos 554) (Nat.succ_pos 1) b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h)
    have hmin := repeated_factor_period_ge hnd hbne (List.infix_refl ((List.replicate 46 b.toWord).flatten))
      (hsub.trans hM) (by rw [PowerRemainder.length_flatten_replicate]; omega)
    have hl := hsub.length_le
    rw [PowerRemainder.length_flatten_replicate, hMsz] at hl
    omega
  · have hraw := (complement_prefix_and_length a hcyc 555 u 555 hu (by omega) _ rfl).2
    omega
  · omega

/-- Integer lengths of the actual two incoming caps give an extra four letters
in the retained center if either input trace misses the threshold of 78. -/
theorem short_input_forces_center_at_555 {d x oldMiddle y capLeft center capRight : ℕ}
    (hword : x + oldMiddle + y + capLeft + center + capRight = 555 * d)
    (hx : 2 * x ≤ 647 * d) (hy : 2 * y ≤ 647 * d)
    (hmid : oldMiddle < 46 * d) (hl : capLeft < 15 * d) (hr : capRight < 15 * d)
    (hshort : x < 78 * d ∨ y < 78 * d) : 155 * d + 8 ≤ 2 * center := by
  omega

/-- For root lengths through nine, the input traces or the actual retained
center is eligible at the original cutoff. -/
theorem input_or_center_eligible_at_555_of_length_le_nine {d x oldMiddle y capLeft center capRight : ℕ}
    (hd : d ≤ 9) (hword : x + oldMiddle + y + capLeft + center + capRight = 555 * d)
    (hx : 2 * x ≤ 647 * d) (hy : 2 * y ≤ 647 * d)
    (hmid : oldMiddle < 46 * d) (hl : capLeft < 15 * d) (hr : capRight < 15 * d) :
    (78 * d ≤ x ∧ 78 * d ≤ y) ∨ 78 * d ≤ center := by
  by_cases hsmall : x < 78 * d ∨ y < 78 * d
  · have h := short_input_forces_center_at_555 hword hx hy hmid hl hr hsmall
    right
    omega
  · left
    omega

end BurnsideX
