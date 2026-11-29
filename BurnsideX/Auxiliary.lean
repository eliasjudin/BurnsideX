module

public import ART.Turns.AppendLetterPrefix
public import ART.Semicanonical.AuxiliaryRefinement
import Mathlib.Tactic.Linarith

/-!
# Period losses at seams

The correction before an appended letter is 15-power-free, and free
cancellation with the new letter accounts for at most one letter. An
aligned block therefore survives when the reserve exceeds 15 periods,
even if the reserve does not contain 16 whole periods.

The phase loss in a fractional periodic factor across several pieces
can also be charged once, after combining the whole-copy bounds.
-/

public section

namespace BurnsideX

private theorem not_infix_of_long_prefix_and_short_suffix {α : Type*}
    (a d x v : List α) (p : ℕ)
    (hp : (List.replicate p a).flatten <+: v)
    (hlen : p * a.length + x.length ≤ v.length)
    (hd : ¬(List.replicate p a).flatten <:+: d) :
    ¬v <:+: d ++ x := by
  intro hv
  obtain ⟨l, r, hw⟩ := hv
  have hlv : l ++ v <+: d ++ x := ⟨r, by simpa only [List.append_assoc] using hw⟩
  have hd' : d <+: d ++ x := List.prefix_append _ _
  obtain ⟨w, hwv⟩ := hp
  have hprefix : l ++ (List.replicate p a).flatten <+: d ++ x :=
    (show l ++ (List.replicate p a).flatten <+: l ++ v from
      ⟨w, by rw [List.append_assoc, hwv]⟩).trans hlv
  have hbound : (l ++ (List.replicate p a).flatten).length ≤ d.length := by
    have htotal := congrArg List.length hw
    simp only [List.length_append, ART.PowerRemainder.length_flatten_replicate] at htotal ⊢
    omega
  obtain ⟨z, hz⟩ := List.prefix_of_prefix_length_le hprefix hd' hbound
  exact hd ⟨l, z, by simpa only [List.append_assoc] using hz⟩

/-- The retained prefix needs a reserve of strictly more than 15 periods
before old-rank normalization of the product with one letter. -/
theorem rank_occurrence_prefix_after_letter_of_reserve {m n s : ℕ}
    (hn : 0 < n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ART.RankCoreHypotheses m n (s - 1) triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ ART.canonicalWords n (s - 1))
    (L u R : List (Fin m × Bool)) (hwordA : A.toWord = L ++ u ++ R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ ART.relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (t : ℕ) (hlong : (t + 15) * a.toWord.length < u.length)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ ART.canonicalWords n (s - 1)) :
    L ++ (List.replicate t a.toWord).flatten <+:
      (ART.rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x])).toWord := by
  have hroot := ART.root_properties_of_pow_mem_relators n s hn hs a ha
  have hpreLong : (List.replicate (t + 15) a.toWord).flatten <+: u :=
    List.prefix_of_prefix_length_le
      (ART.flatten_replicate_prefix a.toWord (le_max_right K (t + 15)))
      (hu.trans (ART.flatten_replicate_prefix a.toWord (le_max_left K (t + 15))))
      (by simpa only [ART.PowerRemainder.length_flatten_replicate] using hlong.le)
  obtain ⟨tail, htail⟩ := hpreLong
  let target := L ++ (List.replicate t a.toWord).flatten
  let reserve := (List.replicate 15 a.toWord).flatten ++ tail ++ R
  have hsplit : (List.replicate (t + 15) a.toWord).flatten =
      (List.replicate t a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten := by
    rw [List.replicate_add, List.flatten_append]
  have htailpos : 0 < tail.length := by
    rw [← htail, List.length_append, ART.PowerRemainder.length_flatten_replicate] at hlong
    omega
  rcases hselected : triangles (s - 1) A (FreeGroup.mk [x]) with ⟨p, q, X, d₁, d₂, d₃⟩
  have hreal : ART.TriangleRealizes n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃ := by
    simpa only [hselected] using (hcore.triangle A hA _ hx).1
  obtain ⟨htri, hin, hletter, _, hout⟩ :=
    (ART.triangleRealizes_iff n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃).mp hreal
  have hxword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
  have hXlen : X.toWord.length ≤ 1 := by
    have hlen := congrArg List.length hletter
    simp only [hxword, List.length_append, FreeGroup.toWord_inv, FreeGroup.invRev_length,
      List.length_singleton] at hlen
    omega
  have hnot := ART.relator_not_mem_earlier_of_definition n s hn hs (a ^ n) ha
  have hfree : ¬(List.replicate 15 a.toWord).flatten <:+: d₁.toWord :=
    (ART.isPowerFreeModulo_iff n (s - 1) 15 d₁).mp htri.free.1 a hroot.1 hnot
  have havoid : ¬reserve <:+: d₁.toWord ++ X.toWord := by
    apply not_infix_of_long_prefix_and_short_suffix a.toWord _ _ _ 15
    · exact ⟨tail ++ R, by simp only [reserve, List.append_assoc]⟩
    · simp only [reserve, List.length_append, ART.PowerRemainder.length_flatten_replicate]
      omega
    · exact hfree
  have hboundary : target ++ reserve = p.toWord ++ (d₁.toWord ++ X.toWord) := by
    calc
      _ = L ++ u ++ R := by rw [← htail, hsplit]; simp only [target, reserve, List.append_assoc]
      _ = A.toWord := hwordA.symm
      _ = _ := by simpa only [List.append_assoc] using hin
  have hprefix := ART.isPrefix_of_suffix_avoids _ _ _ _ hboundary havoid
  exact hprefix.trans ⟨d₃.toWord ++ q.toWord, by simpa only [List.append_assoc] using hout.symm⟩

/-- With the original auxiliary-band constants, the strict paired-side
budget at exponent 555 gives both sides the reserve for 140 retained
periods. All values are measured in units of the common period length. -/
theorem auxiliary_side_reserve {n : ℕ} (hn : 555 ≤ n) {u v : ℚ}
    (hu : u ≤ (n : ℚ) / 2 + 92) (hv : v ≤ (n : ℚ) / 2 + 92)
    (hpair : (n : ℚ) - 30 < u + v) :
    155 < u ∧ 155 < v := by
  have hnQ : (555 : ℚ) ≤ n := Nat.cast_le.mpr hn
  constructor
  · linarith only [hnQ, hv, hpair]
  · linarith only [hnQ, hu, hpair]

/-- Whole-copy exclusion adds across seams. Aligning the resulting factor
requires only one extra period across all three pieces. For the two
correction ends and periodic middle, taking `p = s = 15` and `q = 166`
gives 197 as the fractional bound. -/
theorem periodic_factor_length_lt_three_parts_one_reserve {α : Type*}
    (a X Y Z : List α) (p q s k : ℕ)
    (hX : ¬(List.replicate p a).flatten <:+: X)
    (hY : ¬(List.replicate q a).flatten <:+: Y)
    (hZ : ¬(List.replicate s a).flatten <:+: Z)
    (u : List α) (hword : u <:+: X ++ Y ++ Z)
    (hu : u <:+: (List.replicate k a).flatten) :
    u.length < (p + q + s + 1) * a.length := by
  have hXY := ART.not_replicate_infix_append a X Y p q hX hY
  have hXYZ := ART.not_replicate_infix_append a (X ++ Y) Z (p + q) s hXY hZ
  by_contra hlarge
  exact hXYZ ((ART.replicate_infix_of_long_factor a (p + q + s) k u hu
    (le_of_not_gt hlarge)).trans hword)

/-- The chosen auxiliary representative comes with its directed refinement
history. Retaining that history supplies the letter-associativity argument
with high turns directly. -/
theorem exists_lambda_representative_with_refinement {m n s : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → ART.RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ ART.canonicalWords n (s - 1))
    (hsmallA : ¬ART.HasLargeRankPower n s ((n : ℚ) / 2 + 61) A) :
    ∃ B : FreeGroup (Fin m), B ∈ ART.canonicalWords n (s - 1) ∧
      ¬ART.HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      ART.IsSemicanonicalTurnEquivalent n s A B ∧
      Relation.ReflTransGen (ART.IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) A B := by
  have hnQ : (557 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨B, hB, hsmallB, hpath⟩ := ART.exists_semicanonical_refinement_chain m n hm hn hbound
    s hs hprev ((n : ℚ) / 2 + 15) ((n : ℚ) / 2 + 61) le_rfl
    (by linarith) (by linarith only [hnQ]) A hA hsmallA
  have hsmallB' : ¬ART.HasLargeRankPower n s ((n : ℚ) / 2 + 46) B := by
    simpa only [show (n : ℚ) / 2 + 15 + 31 = (n : ℚ) / 2 + 46 by ring] using hsmallB
  refine ⟨B, hB, hsmallB', ?_, Relation.ReflTransGen.mono (fun _ _ hstep => hstep.2.2) _ _ hpath⟩
  refine (ART.isSemicanonicalTurnEquivalent_iff n s A B).mpr ⟨
    ⟨hA, fun h => hsmallA (h.mono_threshold (by linarith))⟩,
    ⟨hB, fun h => hsmallB' (h.mono_threshold (by linarith))⟩, ?_⟩
  refine Relation.ReflTransGen.mono ?_ A B hpath
  intro X Y hstep
  have hturn := hstep.2.2.mono_threshold (by linarith only [hnQ] :
    (15 : ℚ) ≤ (n : ℚ) / 2 + 15)
  refine ⟨⟨((ART.isRankTurnAtLeast_iff n s 15 X Y).mp hturn).1, ?_⟩,
    ⟨hturn.isRankTurn.mem_canonicalWords (hprev (s - 1) le_rfl), ?_⟩, hturn⟩
  · simpa only [show (n : ℚ) / 2 + 61 + 31 = (n : ℚ) / 2 + 6 * 15 + 2 by ring] using hstep.1
  · simpa only [show (n : ℚ) / 2 + 61 + 31 = (n : ℚ) / 2 + 6 * 15 + 2 by ring] using hstep.2.1

end BurnsideX
