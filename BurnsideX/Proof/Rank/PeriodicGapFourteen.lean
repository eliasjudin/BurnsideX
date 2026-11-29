module

public import BurnsideX.Proof.Rank.GeometryNoInteriorPeriodicCanonicalEndMarkedRows

/-! # Fourteen ambient periods suffice for the actual three-guard gap

This improves the ambient-period count in the realized fifteen-nesting
stage. It does not identify that stage with the native fourteen-nesting
construction. The key endpoint is twelve ambient periods, not thirteen.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

private theorem reverse_left_end {P Q left right L u R : ℕ}
    (hTotal : P + (left + right) + Q = L + u + R)
    (hStart : P + left < L) : R + u < Q + right := by
  apply (show (P + left) + (R + u) < (P + left) + (Q + right) ↔
    R + u < Q + right from Nat.add_lt_add_iff_left).mp
  calc
    (P + left) + (R + u) < L + (R + u) := Nat.add_lt_add_right hStart _
    _ = L + u + R := by ac_rfl
    _ = P + (left + right) + Q := hTotal.symm
    _ = (P + left) + (Q + right) := by ac_rfl

private theorem reverse_right_start {P Q left right L u R : ℕ}
    (hTotal : P + (left + right) + Q = L + u + R)
    (hEnd : L + u < P + right) : Q + left < R := by
  apply (show (L + u) + (Q + left) < (L + u) + R ↔
    Q + left < R from Nat.add_lt_add_iff_left).mp
  calc
    (L + u) + (Q + left) < (P + right) + (Q + left) := Nat.add_lt_add_right hEnd _
    _ = P + (left + right) + Q := by ac_rfl
    _ = L + u + R := hTotal

section

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hFamily hSigned in
theorem rank_left_faces_isolated_across_fourteen_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 14 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    IsRankIsolatedToRight n s (words ∅) (signedOcc ∅ i) (familyOcc ∅ j) ∧
      IsRankIsolatedToRight n s (words {i}) (signedOcc {i} i) (familyOcc {i} j) := by
  classical
  let block := a.toWord ++ a.toWord
  let marker := (List.replicate 15 c.toWord).flatten
  obtain ⟨p, q, hSplit'⟩ := hMarker.power_isInfix_double
  have hSplit : block = p ++ marker ++ q := hSplit'.symm
  have hBlockLength : block.length = 2 * a.toWord.length := by
    simp only [block, List.length_append, two_mul]
  let ending := (List.replicate (Npow - 14) a.toWord).flatten ++ Q
  have hBlocks : (List.replicate 7 block).flatten = (List.replicate 14 a.toWord).flatten := by
    simp only [block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have hWhole : A.toWord = P ++ (List.replicate 7 block).flatten ++ ending := by
    rw [hWord, hBlocks]
    dsimp only [ending]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate 14 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
  let initial := P ++ (List.replicate 1 block).flatten ++ p
  let between := q ++ block ++ p
  let basePrefix := P ++ (List.replicate 3 block).flatten ++ p
  let tail := q ++ (List.replicate 3 block).flatten ++ ending
  have hPair := separated_marker_cuts_at_offset block p marker q P ending 1 3 hSplit
  have hPairWord : A.toWord = initial ++ marker ++ between ++ marker ++ tail :=
    hWhole.trans hPair.1
  have hBase : A.toWord = basePrefix ++ marker ++ tail := hWhole.trans hPair.2
  have hInitialLength : initial.length = P.length + 2 * a.toWord.length + p.length := by
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate,
      Nat.one_mul, hBlockLength]
  have hOldI := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.notMem_empty _⟩))).2.1
  rw [hFamily.source] at hOldI
  obtain ⟨before, hBefore⟩ := exists_tail_cut_after_prefix_boundary initial
    (marker ++ between ++ marker ++ tail) (familyOcc ∅ i).1 (familyOcc ∅ i).2.1
    (familyOcc ∅ i).2.2
    (by simpa only [List.append_assoc] using hPairWord.symm.trans hOldI)
    (by rw [hInitialLength]; exact hLeftEnd.le.trans (Nat.le_add_right _ _))
  have hMarkers : (familyOcc ∅ i).2.2 = before ++ marker ++ between ++ marker ++ tail := by
    simpa only [List.append_assoc] using hBefore
  let thirdPrefix := P ++ (List.replicate 5 block).flatten ++ p
  let thirdTail := q ++ (List.replicate 1 block).flatten ++ ending
  have hThird : A.toWord = thirdPrefix ++ marker ++ thirdTail :=
    hWhole.trans (separated_marker_cuts_at_offset block p marker q P ending 3 1 hSplit).2
  have hPieces : p.length + marker.length ≤ block.length := by
    rw [hSplit]
    simp only [List.length_append]
    exact Nat.le_add_right _ _
  have hThirdEnd : (thirdPrefix ++ marker).length ≤ P.length + 12 * a.toWord.length := by
    simp only [thirdPrefix, List.length_append, PowerRemainder.length_flatten_replicate]
    calc
      P.length + 5 * block.length + p.length + marker.length =
          P.length + 5 * block.length + (p.length + marker.length) := Nat.add_assoc _ _ _
      _ ≤ P.length + 5 * block.length + block.length := Nat.add_le_add_left hPieces _
      _ = P.length + 12 * a.toWord.length := by
        rw [Nat.add_assoc, ← Nat.succ_mul, hBlockLength, ← Nat.mul_assoc]
  have hCopies : 12 * a.toWord.length ≤ (Npow - 2) * a.toWord.length :=
    Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le hNpow)
  have hOldJ := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal j (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.notMem_empty _⟩))).2.1
  rw [hFamily.source] at hOldJ
  have hThirdPrefix : thirdPrefix ++ marker <+: A.toWord := ⟨thirdTail, hThird.symm⟩
  have hJPrefix : (familyOcc ∅ j).1 <+: A.toWord :=
    ⟨(familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2,
      by simpa only [List.append_assoc] using hOldJ.symm⟩
  obtain ⟨afterThird, hJCut⟩ := List.prefix_of_prefix_length_le hThirdPrefix hJPrefix
    (hThirdEnd.trans ((Nat.add_le_add_left hCopies _).trans hRightStart.le))
  have hThirdPrefixCut : thirdPrefix = basePrefix ++ marker ++ between := by
    simp only [thirdPrefix, basePrefix, between, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, hSplit, List.append_assoc]
  have hRightCut : (familyOcc ∅ j).1 = basePrefix ++ marker ++ between ++ marker ++ afterThird := by
    simpa only [hThirdPrefixCut, List.append_assoc] using hJCut.symm
  have hTail : tail = between ++ marker ++ afterThird ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := basePrefix ++ marker)
    simpa only [hRightCut, List.append_assoc] using hBase.symm.trans hOldJ
  have hSpan := separated_marker_span_in_three_copies block p marker q hSplit
  have hSpanOriginal : between ++ marker <:+: (List.replicate 6 a.toWord).flatten := by
    simpa only [between, block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using hSpan.1
  have hLong : 2 * a.toWord.length ≤ (between ++ marker).length := by
    rw [hSpan.2, ← hBlockLength, two_mul]
    exact Nat.le_add_right _ _
  exact rank_isolation_after_left_turn_of_separated_original_guards
    hFamily hSigned hm hn hbound ((Nat.succ_pos 1).trans_le hs) hprev hs
    i j hij c c c a hc hc hc ha hcan hnot
    basePrefix before between tail between afterThird hBase hMarkers hTail hRightCut 6 hSpanOriginal hLong

include hFamily hSigned in
theorem rank_right_faces_isolated_across_fourteen_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 14 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    IsRankIsolatedToRight n s (words ∅) (familyOcc ∅ i) (signedOcc ∅ j) ∧
      IsRankIsolatedToRight n s (words {j}) (familyOcc {j} i) (signedOcc {j} j) := by
  classical
  have hspos : 0 < s := (Nat.succ_pos 1).trans_le hs
  have hnpos : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hInvFamily := rank_certification_family_inv hm hn hbound hspos hprev hFamily
  have hInvSigned := rank_certification_signed_family_inv hm hn hbound hspos hprev hFamily hSigned
  dsimp only at hInvFamily hInvSigned
  have hcInv : c⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s hnpos hspos hprev (c ^ n) hc
  have hnotInv : a⁻¹ ^ n ∉ (⋃ q ≤ s, relators n q) := by
    intro hmem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hqs, haq⟩ := Set.mem_iUnion.mp hq
    have hback : (a⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hcurrent : q = s
      · subst q
        exact relators_inv_of_core n s hnpos hspos hprev _ haq
      · exact (hprev q (Nat.le_sub_one_of_lt (lt_of_le_of_ne hqs hcurrent))).rel_inv _ haq
    rw [inv_pow, inv_inv] at hback
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqs, hback⟩⟩)
  have hWordInv : A⁻¹.toWord = FreeGroup.invRev Q ++
      (List.replicate Npow (a⁻¹).toWord).flatten ++ FreeGroup.invRev P := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      List.append_assoc] using congrArg FreeGroup.invRev hWord
  have hOldI := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal i (by simp))).2.1
  have hOldJ := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal j (by simp))).2.1
  rw [hFamily.source] at hOldI hOldJ
  have hILength := congrArg List.length hOldI
  have hJLength := congrArg List.length hOldJ
  have hTotal := congrArg List.length hWord
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hILength hJLength hTotal
  have hCount : Npow * a.toWord.length = (Npow - 2) * a.toWord.length + 2 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ((Nat.le_add_right 2 12).trans hNpow : 2 ≤ Npow)]
  have hInv := rank_left_faces_isolated_across_fourteen_periodic_gap hInvFamily hInvSigned
    hm hn hbound hs hprev a⁻¹ c⁻¹ ha.inv (hcan.inv_of_core hprev) hnotInv hcInv hMarker.inv
    (FreeGroup.invRev Q) (FreeGroup.invRev P) Npow hNpow hWordInv j.rev i.rev
    (Fin.rev_lt_rev.mpr hij)
    (by
      simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length, FreeGroup.toWord_inv]
      apply reverse_left_end (hStart := hRightStart)
      rw [← hCount]
      exact hTotal.symm.trans hJLength)
    (by
      simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length, FreeGroup.toWord_inv]
      apply reverse_right_start (hEnd := hLeftEnd)
      rw [← hCount]
      exact hTotal.symm.trans hILength)
  have hBack₀ := hInv.1.inv m n hm hn hbound s hspos hprev
  have hBack₁ := hInv.2.inv m n hm hn hbound s hspos hprev
  constructor
  · simpa only [Finset.image_empty, Fin.rev_rev, inv_inv, FreeGroup.invRev_invRev] using hBack₀
  · simpa only [Finset.image_singleton, Fin.rev_rev, inv_inv, FreeGroup.invRev_invRev] using hBack₁

include hFamily hSigned in
/-- Check both directed effects on the four actual isolated faces. -/
theorem rank_no_essential_interaction_across_fourteen_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 14 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    ¬interacts i j := by
  classical
  obtain ⟨hLeft₀, hLeft₁⟩ := rank_left_faces_isolated_across_fourteen_periodic_gap
    hFamily hSigned hm hn hbound hs hprev a c ha hcan hnot hc hMarker P Q Npow hNpow hWord
    i j hij hLeftEnd hRightStart
  obtain ⟨hRight₀, hRight₁⟩ := rank_right_faces_isolated_across_fourteen_periodic_gap
    hFamily hSigned hm hn hbound hs hprev a c ha hcan hnot hc hMarker P Q Npow hNpow hWord
    i j hij hLeftEnd hRightStart
  apply rank_no_essential_interaction_of_actual_isolated_faces hFamily hSigned
    hm hn hbound ((Nat.succ_pos 1).trans_le hs) hprev sequence interacts allowedLeft allowedRight hPolicy i j hij
  · intro T hT hj
    have hSingle : T ⊆ {i} := by
      intro k hk
      have hPair := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hPair
      rcases hPair with hki | hkj
      · exact Finset.mem_singleton.mpr hki
      · subst k
        exact False.elim (hj hk)
    rcases Finset.subset_singleton_iff.mp hSingle with rfl | rfl
    · exact hLeft₀
    · exact hLeft₁
  · intro T hT hi
    have hSingle : T ⊆ {j} := by
      intro k hk
      have hPair := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hPair
      rcases hPair with hki | hkj
      · subst k
        exact False.elim (hi hk)
      · exact Finset.mem_singleton.mpr hkj
    rcases Finset.subset_singleton_iff.mp hSingle with rfl | rfl
    · exact hRight₀
    · exact hRight₁

end

end BurnsideX.Proof
