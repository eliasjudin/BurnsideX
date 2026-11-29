module

public import BurnsideX.Proof.Semicanonical.InitialPeriodicScanWords
public import BurnsideX.Proof.Rank.LongPeriodicTables
public import BurnsideX.Proof.Rank.PeriodicCertificationLongScan
public import BurnsideX.Proof.Rank.PeriodicCertificationOriginalLabels

/-!
# A successful scan ends before the fourth periodic translate

The scan origin is itself a strictly interior original mark. Starting the
physical comparison there, rather than at a later six-period cut, saves the
extra successor used by the previous end-window argument.

This geometric adapter uses the existing rank-core and certification-family
theorems. It proves a shorter ambient window for that existing construction;
it does not identify those objects with a native fourteen-nesting family.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

section FiveTranslates

variable {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ j, (familyOcc ∅ j).2.1.length ≤ (n - 123) * lengths j)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)

include hm hn hbound hr hprev hFamily hNarrow hSigned hTables in
/-- Five actual equal-period translates, with the scan beginning at the
first, bound every successful scan strictly before the fifth. All indices
and row equalities are obtained from the complete original family. -/
theorem successful_scan_before_fourth_physical_translate
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own (integralScanThreshold n rankCertificationSequence) g mask W)
    (hSuccess : ((signedOcc mask ⟨start + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨start + t, hScan.end_bound⟩ : ℚ) ≤
        integralScanThreshold n rankCertificationSequence t)
    (a b : FreeGroup (Fin m)) (P Q U : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hPeriod : 0 < a.toWord.length) (labels : Fin 5 → Fin J) (base : ℕ)
    (hOrigin : (labels 0).val = start)
    (hStarts : ∀ k, (familyOcc ∅ (labels k)).1.length = base + k.val * a.toWord.length)
    (hRoots : ∀ k, familyRoots ∅ (labels k) = b)
    (hBodies : ∀ k, (familyOcc ∅ (labels k)).2.1 = U)
    (hLeft : ∀ k, P.length < (familyOcc ∅ (labels k)).1.length)
    (hRight : ∀ k, (familyOcc ∅ (labels k)).1.length + U.length <
      P.length + N * a.toWord.length) :
    start + t < (labels 4).val := by
  have hStep (k : Fin 4) : (familyOcc ∅ (labels k.succ)).1.length =
      (familyOcc ∅ (labels k.castSucc)).1.length + a.toWord.length := by
    rw [hStarts k.succ, hStarts k.castSucc]
    change base + (k.val + 1) * a.toWord.length =
      base + k.val * a.toWord.length + a.toWord.length
    rw [Nat.succ_mul, Nat.add_assoc]
  obtain ⟨d, hd, h1, h2, h3, hMoveLeft⟩ :=
    certification_original_label_period_of_four_positioned_marks hm hn hbound hprev hFamily
      a P Q N hword hPeriod (labels 0) (labels 1) (labels 2) (labels 3)
      (hStep 0) (hStep 1) (hStep 2)
      ((hBodies 1).trans (hBodies 0).symm) ((hBodies 2).trans (hBodies 0).symm)
      ((hBodies 3).trans (hBodies 0).symm) (hLeft 0)
      (by rw [hBodies 3]; exact hRight 3)
  obtain ⟨d', _hd', h2', _h3', h4', hMoveRight⟩ :=
    certification_original_label_period_of_four_positioned_marks hm hn hbound hprev hFamily
      a P Q N hword hPeriod (labels 1) (labels 2) (labels 3) (labels 4)
      (hStep 1) (hStep 2) (hStep 3)
      ((hBodies 2).trans (hBodies 1).symm) ((hBodies 3).trans (hBodies 1).symm)
      ((hBodies 4).trans (hBodies 1).symm) (hLeft 1)
      (by rw [hBodies 4]; exact hRight 4)
  have hD : d' = d := by
    apply Nat.add_left_cancel (n := (labels 1).val)
    rw [← h2', h2, h1, Nat.two_mul, Nat.add_assoc]
  subst d'
  have h4 : (labels 4).val = (labels 0).val + 4 * d := by
    rw [h4', h1, Nat.add_assoc, Nat.add_comm d (3 * d), ← Nat.succ_mul]
  have hValueFour : (labels 4).val = start + 4 * d :=
    h4.trans (congrArg (fun x => x + 4 * d) hOrigin)
  have hValues (k : Fin 5) : (labels k).val = start + k.val * d := by
    have hk : k.val ≤ 4 := Nat.le_of_lt_succ k.isLt
    obtain h4k | hk3 := Nat.eq_or_lt_of_le hk
    · have heq : k = 4 := Fin.ext h4k
      subst k
      exact h4.trans (congrArg (fun x => x + 4 * d) hOrigin)
    have hk2 : k.val ≤ 2 ∨ k.val = 3 := by
      obtain heq | hlt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk3)
      · exact Or.inr heq
      · exact Or.inl (Nat.le_of_lt_succ hlt)
    rcases hk2 with hk2 | heq
    · obtain heq | hlt := Nat.eq_or_lt_of_le hk2
      · have hkEq : k = 2 := Fin.ext heq
        subst k
        exact h2.trans (congrArg (fun x => x + 2 * d) hOrigin)
      have hk1 := Nat.le_of_lt_succ hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with heq | heq
      · have hkEq : k = 0 := Fin.ext heq
        subst k
        simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using hOrigin
      · have hkEq : k = 1 := Fin.ext heq
        subst k
        simpa only [Fin.val_one, Nat.one_mul] using h1.trans
          (congrArg (fun x => x + d) hOrigin)
    · have hkEq : k = 3 := Fin.ext heq
      subst k
      exact h3.trans (congrArg (fun x => x + 3 * d) hOrigin)
  have hMove (i : Fin J) (hlo : labels 0 ≤ i) (hhi : i ≤ labels 3) :
      ∃ j : Fin J, j.val = i.val + d ∧
        (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    by_cases hi : i ≤ labels 2
    · exact hMoveLeft i hlo hi
    · apply hMoveRight i ?_ hhi
      have h12 : labels 1 ≤ labels 2 := by
        change (labels 1).val ≤ (labels 2).val
        rw [h1, h2, Nat.two_mul, ← Nat.add_assoc]
        exact Nat.le_add_right _ d
      exact h12.trans (Nat.le_of_lt (Nat.lt_of_not_ge hi))
  have hActive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hMax (i : Fin J) : IsMaximalRankOccurrence n r A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hActive i)
  have hInside (i : Fin J) (hlo : labels 0 ≤ i) (hhi : i ≤ labels 4) :
      P.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
        P.length + N * a.toWord.length := by
    refine ⟨(hLeft 0).trans_le (hFamily.ordered.monotone hlo), ?_⟩
    by_cases hi : i = labels 4
    · rw [hi, hBodies 4]
      exact hRight 4
    · exact ((hMax i).end_lt_of_start_lt A _ _ _ _ _ _ (hMax (labels 4))
        (hFamily.ordered (lt_of_le_of_ne hhi hi))).trans
        (by rw [hBodies 4]; exact hRight 4)
  by_cases hLarge : 2 ≤ d
  · apply Nat.lt_of_not_ge
    intro hTerminal
    have hSpan : start + 4 * d ≤ start + t := by
      rw [← hValueFour]
      exact hTerminal
    have hSmallStep : 1 + 3 * d < 4 * d := by
      calc
        1 + 3 * d < d + 3 * d := Nat.add_lt_add_right hLarge (3 * d)
        _ = 4 * d := by rw [Nat.add_comm d, ← Nat.succ_mul]
    have hScanInside : start + 1 + 3 * d < start + t := by
      rw [Nat.add_assoc]
      exact (Nat.add_lt_add_left hSmallStep start).trans_le hSpan
    exact rank_certification_scan_false_of_long_physical_label_period
      hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan a P Q N hword
      (start + 1) d hLarge (Nat.lt_succ_self start) hScanInside
      (by
        intro q hlo hhi
        apply hInside
        · change (labels 0).val ≤ q
          rw [hOrigin]
          exact (Nat.le_succ start).trans hlo
        · change q ≤ (labels 4).val
          rw [hValueFour]
          exact hhi.trans ((by simpa only [Nat.add_assoc] using
            Nat.add_le_add_left hSmallStep.le start)))
      (by
        intro q hlo hhi
        have hTop : start + 1 + 2 * d ≤ start + 3 * d := by
          rw [Nat.add_assoc]
          apply Nat.add_le_add_left
          calc
            1 + 2 * d ≤ d + 2 * d := Nat.add_le_add_right hd _
            _ = 3 * d := by rw [Nat.add_comm d, ← Nat.succ_mul]
        have hqTerm : q < start + t := (hhi.trans hTop).trans_lt
          ((Nat.add_lt_add_right (Nat.lt_succ_self start) (3 * d)).trans hScanInside)
        obtain ⟨next, hnext, hBody, hRoot, hLength, hStart⟩ :=
          hMove ⟨q, hqTerm.trans hScan.end_bound⟩
            (by change (labels 0).val ≤ q; rw [hOrigin]; exact (Nat.le_succ start).trans hlo)
            (by change q ≤ (labels 3).val; rw [h3, hOrigin]; exact hhi.trans hTop)
        have heq : next = ⟨q + d, by have h := next.isLt; rw [hnext] at h; exact h⟩ :=
          Fin.ext hnext
        simpa only [heq] using
          And.intro hBody.symm (And.intro hRoot.symm (And.intro hLength.symm hStart)))
  · have hDOne : d = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hLarge)) hd
    subst d
    have hCover (k : Fin 4) : labels k.castSucc ⋖ labels k.succ := by
      apply Fin.covBy_iff.mpr
      apply Nat.covBy_iff_add_one_eq.mpr
      rw [hValues k.castSucc, hValues k.succ]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.mul_one, Nat.add_assoc]
    have hFull := first_three_tables_eq_of_five_consecutive_translates
      hm hn hbound hr hprev hFamily hNarrow hSigned hTables a b P Q U N hword
      hPeriod labels base hStarts hRoots hBodies hCover hLeft hRight
    have hWindow : start + 4 < J := by
      have h := (labels 4).isLt
      rw [hValueFour] at h
      simpa only [Nat.mul_one] using h
    have hIndex (k : Fin 5) (hk : start + k.val < J) :
        (⟨start + k.val, hk⟩ : Fin J) = labels k :=
      Fin.ext (by simpa only [Nat.mul_one] using (hValues k).symm)
    have hMatch (q : ℕ) (hq : 1 ≤ q) (hq3 : q ≤ 3) (hqb : start + q < J)
        (l side z : Bool) : cost ⟨start + q, hqb⟩ l side z =
          cost ⟨start + 1, hstart⟩ l side z := by
      have hOne := hIndex 1 hstart
      change (⟨start + 1, hstart⟩ : Fin J) = labels 1 at hOne
      rw [hOne]
      obtain hqEq | hqLt := Nat.eq_or_lt_of_le hq3
      · subst q
        have hThree := hIndex 3 hqb
        change (⟨start + 3, hqb⟩ : Fin J) = labels 3 at hThree
        rw [hThree]
        exact (hFull l side z).2.symm
      have hq2 : q ≤ 2 := Nat.le_of_lt_succ hqLt
      obtain hqEq | hqLt := Nat.eq_or_lt_of_le hq2
      · subst q
        have hTwo := hIndex 2 hqb
        change (⟨start + 2, hqb⟩ : Fin J) = labels 2 at hTwo
        rw [hTwo]
        exact (hFull l side z).1.symm
      have hqOne := Nat.le_antisymm (Nat.le_of_lt_succ hqLt) hq
      subst q
      exact congrArg (fun i => cost i l side z) (hIndex 1 hqb)
    have ht : t ≤ 2 := rank_scan_length_le_two_of_initial_matching_tables
      hTables.toRankCertificationMeasureRows hScan (((n / 2 : ℕ) : ℚ) + 46) 31
      (Nat.cast_nonneg 31) rankCertificationSequence (fun _ => rfl)
      rankCertificationSequence_one (rankCertificationSequence_spec exists_overlapFree_binary)
      hWindow hMatch
      (fun l side z l' side' z' hhigh hhigh' =>
        high_integral_rows_own_eq_of_matching_tables hTables
          ((Nat.le_add_right 30 461).trans hbound) ⟨start + 1, hstart⟩ ⟨start + 1, hstart⟩
          l side z l' side' z' (fun _ _ _ => rfl) hhigh hhigh')
      (fun l side z => (cost_lt_other_right_add_thirty_one hSigned hTables
        ⟨start + 1, hstart⟩ (Nat.succ_pos start) l side (!z) z).le) hSuccess
    rw [hValueFour, Nat.mul_one]
    exact Nat.add_lt_add_left (ht.trans_lt (Nat.lt_succ_of_le (Nat.le_succ 2))) start

include hm hn hbound hr hprev hFamily hNarrow hSigned hTables in
/-- A near-left interior origin has an actual original mark at its fourth
physical translate, strictly after the terminal of every successful scan.
This mark ends before `P.length + 11 * |a| + |b|`; it need not be the
terminal's immediate index successor. The translated marks and their
complete-family index periods are constructed here. Twelve ambient copies
contain the required geometry. -/
theorem exists_original_after_successful_scan_in_eleven_period_end_window
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own (integralScanThreshold n rankCertificationSequence) g mask W)
    (hSuccess : ((signedOcc mask ⟨start + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨start + t, hScan.end_bound⟩ : ℚ) ≤
        integralScanThreshold n rankCertificationSequence t)
    (a : FreeGroup (Fin m)) (hPeriod : 0 < a.toWord.length)
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 12 ≤ N)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (reference : Fin J) (hOrigin : reference.val = start)
    (hLeft : P.length < (familyOcc ∅ reference).1.length)
    (hRight : (familyOcc ∅ reference).1.length + (familyOcc ∅ reference).2.1.length <
      P.length + N * a.toWord.length)
    (hShort : (familyOcc ∅ reference).2.1.length <
      a.toWord.length + (familyRoots ∅ reference).toWord.length)
    (hNear : (familyOcc ∅ reference).1.length ≤ P.length + 6 * a.toWord.length) :
    ∃ next : Fin J, start + t < next.val ∧
      (familyOcc ∅ next).2.1 = (familyOcc ∅ reference).2.1 ∧
      familyRoots ∅ next = familyRoots ∅ reference ∧ lengths next = lengths reference ∧
      (familyOcc ∅ next).1.length = (familyOcc ∅ reference).1.length + 4 * a.toWord.length ∧
      (familyOcc ∅ next).1.length + (familyOcc ∅ next).2.1.length <
        P.length + 11 * a.toWord.length + (familyRoots ∅ reference).toWord.length := by
  classical
  let U := (familyOcc ∅ reference).2.1
  let root := familyRoots ∅ reference
  have hActive : reference ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hLong : 78 * root.toWord.length ≤ U.length := by
    simpa only [root, U, (hFamily.stage ∅).period_length reference hActive] using
      (hFamily.original_bounds reference).1
  have hTwice : 2 * root.toWord.length ≤ U.length :=
    (Nat.mul_le_mul_right root.toWord.length (Nat.le_add_right 2 76)).trans hLong
  have hRootSmall : root.toWord.length < a.toWord.length := by
    apply Nat.lt_of_add_lt_add_right
    exact (Nat.two_mul root.toWord.length).symm ▸ hTwice.trans_lt hShort
  have hTwo : U.length < 2 * a.toWord.length := by
    rw [Nat.two_mul]
    exact hShort.trans (Nat.add_lt_add_left hRootSmall a.toWord.length)
  let offset := (familyOcc ∅ reference).1.length - P.length
  have hOffset : P.length + offset = (familyOcc ∅ reference).1.length :=
    Nat.add_sub_of_le hLeft.le
  have hOffsetPos : 0 < offset := Nat.sub_pos_of_lt hLeft
  have hCopies : 12 * a.toWord.length ≤ N * a.toWord.length :=
    Nat.mul_le_mul_right a.toWord.length hN
  have hSpace (k : Fin 5) :
      (familyOcc ∅ reference).1.length + k.val * a.toWord.length + U.length <
        P.length + N * a.toWord.length := by
    have hk : k.val * a.toWord.length ≤ 4 * a.toWord.length :=
      Nat.mul_le_mul_right a.toWord.length (Nat.le_of_lt_succ k.isLt)
    calc
      (familyOcc ∅ reference).1.length + k.val * a.toWord.length + U.length
          < (P.length + 6 * a.toWord.length + 4 * a.toWord.length) + 2 * a.toWord.length :=
        Nat.add_lt_add_of_le_of_lt (Nat.add_le_add hNear hk) hTwo
      _ = P.length + 12 * a.toWord.length := by
        rw [Nat.add_assoc P.length, ← Nat.add_mul, Nat.add_assoc P.length, ← Nat.add_mul]
      _ ≤ P.length + N * a.toWord.length := Nat.add_le_add_left hCopies P.length
  have hAt (k : Fin 5) : ∃ i : Fin J,
      (familyOcc ∅ i).2.1 = U ∧ familyRoots ∅ i = root ∧ lengths i = lengths reference ∧
      (familyOcc ∅ i).1.length = (familyOcc ∅ reference).1.length + k.val * a.toWord.length := by
    have hPhase : ((familyOcc ∅ reference).1.length - P.length) % a.toWord.length =
        (offset + k.val * a.toWord.length) % a.toWord.length := by
      simp only [offset, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
        Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    have hFit : offset + k.val * a.toWord.length + U.length < N * a.toWord.length := by
      have h := hSpace k
      rw [← hOffset, Nat.add_assoc, Nat.add_assoc] at h
      simpa only [Nat.add_assoc] using Nat.lt_of_add_lt_add_left h
    obtain ⟨i, hiBody, hiRoot, hiLength, hiStart⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
        a P Q N hword reference hLeft hRight (offset + k.val * a.toWord.length)
        (hOffsetPos.trans_le (Nat.le_add_right _ _)) hFit hPhase
    refine ⟨i, hiBody, hiRoot, hiLength, ?_⟩
    rw [← Nat.add_assoc, hOffset] at hiStart
    exact hiStart
  choose labels hLabels using hAt
  have hStarts (k : Fin 5) : (familyOcc ∅ (labels k)).1.length =
      (familyOcc ∅ reference).1.length + k.val * a.toWord.length := (hLabels k).2.2.2
  have hZero : labels 0 = reference := hFamily.ordered.injective (by
    simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using hStarts 0)
  have hLabelLeft (k : Fin 5) : P.length < (familyOcc ∅ (labels k)).1.length := by
    rw [hStarts k]
    exact hLeft.trans_le (Nat.le_add_right _ _)
  have hLabelRight (k : Fin 5) : (familyOcc ∅ (labels k)).1.length + U.length <
      P.length + N * a.toWord.length := by
    rw [hStarts k]
    exact hSpace k
  have hStop := successful_scan_before_fourth_physical_translate hm hn hbound hr hprev
    hFamily hNarrow hSigned hTables hScan hSuccess a root P Q U N hword hPeriod labels
    (familyOcc ∅ reference).1.length (by rw [hZero]; exact hOrigin)
    hStarts (fun k => (hLabels k).2.1) (fun k => (hLabels k).1) hLabelLeft hLabelRight
  have hFour : (familyOcc ∅ (labels 4)).1.length =
      (familyOcc ∅ reference).1.length + 4 * a.toWord.length := hStarts 4
  refine ⟨labels 4, hStop, (hLabels 4).1, (hLabels 4).2.1, (hLabels 4).2.2.1,
    hFour, ?_⟩
  rw [hFour, (hLabels 4).1]
  calc
    (familyOcc ∅ reference).1.length + 4 * a.toWord.length + U.length
        < (P.length + 6 * a.toWord.length + 4 * a.toWord.length) +
          (a.toWord.length + root.toWord.length) :=
      Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_right hNear _) hShort
    _ = P.length + 11 * a.toWord.length + root.toWord.length := by
      rw [Nat.add_assoc P.length, ← Nat.add_mul, ← Nat.add_assoc,
        Nat.add_assoc P.length, ← Nat.succ_mul]

end FiveTranslates

end BurnsideX.Proof
