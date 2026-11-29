module

public import BurnsideX.Proof.Semicanonical.LongPeriodicLabels
public import BurnsideX.Proof.Word.FourteenPeriodWindow
public import BurnsideX.Proof.Turns.LocalMaximality
public import BurnsideX.Proof.Semicanonical.CertificationLabelIndex

/-!
# Actual labels in a fourteen-copy comparison word

The literal phase-placement theorem is connected to the existing complete
certification family by same-neighbor maximality and aligned-root uniqueness.
The comparison word contains fourteen copies; the rank construction used by
this adapter is still the existing fixed-fifteen construction with cutoff 491.
No native-fourteen canonical family is asserted to exist here.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

private theorem getLast_append_nonempty {α : Type*} (H P : List α) (hP : P ≠ []) :
    (H ++ P).getLast? = P.getLast? := by
  cases h : P.getLast? with
  | none => exact False.elim (hP (List.getLast?_eq_none_iff.mp h))
  | some a => simp only [List.getLast?_append, h, Option.some_or]

private theorem phase_placement_with_long_branch
    (p phase body : ℕ) (hp : 0 < p) (hPhase : 0 < phase)
    (hPhaseLe : phase ≤ p) (hBody : body < 2 * p) :
    ∃ h : ℕ, (h = 6 ∨ h = 5) ∧ (h = 5 → p ≤ body) ∧
      5 ≤ h ∧ h ≤ 6 ∧ 2 * h * p + phase + body < 14 * p ∧
      6 * p < h * p + phase + body ∧
      h * p + phase + 6 * p < 14 * p := by
  by_cases hLong : p ≤ body
  · obtain ⟨h, hCases, hLo, hHi, hFit, hLeft, hRight⟩ :=
      fourteen_period_phase_placement p phase body hp hPhase hPhaseLe hBody
    exact ⟨h, hCases, fun _ => hLong, hLo, hHi, hFit, hLeft, hRight⟩
  · have hShort : phase + body < 2 * p := by
      calc
        phase + body ≤ p + body := Nat.add_le_add_right hPhaseLe body
        _ < p + p := Nat.add_lt_add_left (Nat.lt_of_not_ge hLong) p
        _ = 2 * p := (Nat.two_mul p).symm
    refine ⟨6, Or.inl rfl, (fun h => False.elim ((Nat.ne_of_gt (Nat.lt_succ_self 5)) h)),
      Nat.le_succ 5, le_rfl, ?_, ?_, ?_⟩
    · change 12 * p + phase + body < 14 * p
      rw [Nat.add_assoc]
      exact (Nat.add_lt_add_left hShort (12 * p)).trans_eq (Nat.add_mul 12 2 p).symm
    · rw [Nat.add_assoc]
      exact Nat.lt_add_of_pos_right (hPhase.trans_le (Nat.le_add_right phase body))
    · calc
        6 * p + phase + 6 * p = 12 * p + phase := by
          rw [Nat.add_right_comm, ← Nat.add_mul]
        _ ≤ 13 * p := by
          exact (Nat.add_le_add_left hPhaseLe (12 * p)).trans_eq (Nat.succ_mul 12 p).symm
        _ < 14 * p := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 13) hp

private theorem window_with_long_branch {α : Type*}
    (a P u R : List α) (N : ℕ) (ha : a ≠ [])
    (hWord : (List.replicate N a).flatten = P ++ u ++ R)
    (hP : P ≠ []) (hR : R ≠ []) (hBody : u.length < 2 * a.length) :
    ∃ q phase h : ℕ,
      0 < phase ∧ phase ≤ a.length ∧ P.length = q * a.length + phase ∧
      (h = 6 ∨ h = 5) ∧ (h = 5 → a.length ≤ u.length) ∧
      6 * a.length < h * a.length + phase + u.length ∧
      h * a.length + phase + 6 * a.length < 14 * a.length ∧
      ∀ k : ℕ, k ≤ 2 * h → ∃ P' R' : List α,
        (List.replicate 14 a).flatten = P' ++ u ++ R' ∧
        P'.length = k * a.length + phase ∧
        P.getLast? = P'.getLast? ∧ R.head? = R'.head? := by
  have hp : 0 < a.length := List.length_pos_iff.mpr ha
  obtain ⟨q, phase, hPhase, hPhaseLe, hCut⟩ :=
    positive_period_phase (List.length_pos_iff.mpr hP) hp
  obtain ⟨h, hCases, hLong, _hLo, _hHi, hFit, hLeft, hRight⟩ :=
    phase_placement_with_long_branch a.length phase u.length hp hPhase hPhaseLe hBody
  refine ⟨q, phase, h, hPhase, hPhaseLe, hCut, hCases, hLong, hLeft, hRight, ?_⟩
  intro k hk
  apply occurrence_between_powers_with_neighbors a P u R N 14
    (k * a.length + phase) hWord hP hR
  · rw [hCut]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  · exact hPhase.trans_le (Nat.le_add_left phase (k * a.length))
  · exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right a.length hk) phase) u.length).trans_lt hFit

/-- Every complete same-phase translate supplied by the fourteen-copy word
window is an actual label in the target family. The original literal mark,
its aligned root, its strict interior cuts, and actual index order survive.
The eleven-label alternative explicitly implies that the mark is at least
one ambient period long, hence gives consecutive actual labels. -/
theorem exists_actual_labels_in_fourteen_period_window
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a b : FreeGroup (Fin m))
    (oldHead oldTail P U R newHead newTail : List (Fin m × Bool)) (N K : ℕ)
    (ha : a.toWord ≠ [])
    (hPower : (List.replicate N a.toWord).flatten = P ++ U ++ R)
    (hP : P ≠ []) (hR : R ≠ []) (hShort : U.length < 2 * a.toWord.length)
    (hMax : IsMaximalRankOccurrence n r A (oldHead ++ P) U (R ++ oldTail))
    (hb : b ^ n ∈ relators n r)
    (hPeriod : U <+: (List.replicate K b.toWord).flatten)
    (hEligible : 78 * b.toWord.length ≤ U.length)
    (hBword : B.toWord = newHead ++ (List.replicate 14 a.toWord).flatten ++ newTail)
    {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n r J B E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots) :
    ∃ q phase h : ℕ, ∃ labels : Fin (2 * h + 1) → Fin J,
      0 < phase ∧ phase ≤ a.toWord.length ∧ P.length = q * a.toWord.length + phase ∧
      (h = 6 ∨ h = 5) ∧ (h = 5 → a.toWord.length ≤ U.length) ∧
      6 * a.toWord.length < h * a.toWord.length + phase + U.length ∧
      h * a.toWord.length + phase + 6 * a.toWord.length < 14 * a.toWord.length ∧
      (∀ k, (familyOcc ∅ (labels k)).2.1 = U ∧ familyRoots ∅ (labels k) = b ∧
        (familyOcc ∅ (labels k)).1.length = newHead.length + k.val * a.toWord.length + phase ∧
        newHead.length < (familyOcc ∅ (labels k)).1.length ∧
        (familyOcc ∅ (labels k)).1.length + U.length <
          newHead.length + 14 * a.toWord.length) ∧
      StrictMono labels ∧
      (a.toWord.length ≤ U.length →
        ∀ k : Fin (2 * h), labels k.castSucc ⋖ labels k.succ) := by
  classical
  have hPeriodPos : 0 < a.toWord.length := List.length_pos_iff.mpr ha
  obtain ⟨q, phase, h, hPhase, hPhaseLe, hCut, hCases, hLongBranch, hLeft, hRight, hAt⟩ :=
    window_with_long_branch a.toWord P U R N ha hPower hP hR hShort
  have hn16 : 16 ≤ n := (Nat.le_add_right 16 475).trans hbound
  have hLabel (k : Fin (2 * h + 1)) : ∃ j : Fin J,
      (familyOcc ∅ j).2.1 = U ∧ familyRoots ∅ j = b ∧
      (familyOcc ∅ j).1.length = newHead.length + k.val * a.toWord.length + phase ∧
      newHead.length < (familyOcc ∅ j).1.length ∧
      (familyOcc ∅ j).1.length + U.length < newHead.length + 14 * a.toWord.length := by
    obtain ⟨P', R', hNewPower, hStart, hLast, hHead⟩ := hAt k.val (Nat.le_of_lt_succ k.isLt)
    have hP' : P' ≠ [] := by
      intro hEmpty
      apply hP
      apply List.getLast?_eq_none_iff.mp
      simpa only [hEmpty, List.getLast?_nil] using hLast
    have hR' : R' ≠ [] := by
      intro hEmpty
      apply hR
      apply List.head?_eq_none_iff.mp
      simpa only [hEmpty, List.head?_nil] using hHead
    have hTargetWord : B.toWord = (newHead ++ P') ++ U ++ (R' ++ newTail) := by
      rw [hBword, hNewPower]
      simp only [List.append_assoc]
    have hTargetMax : IsMaximalRankOccurrence n r B (newHead ++ P') U (R' ++ newTail) :=
      hMax.of_same_neighbors m n hm hn hbound r hprev A B
        (oldHead ++ P) U (R ++ oldTail) (newHead ++ P') (R' ++ newTail)
        hTargetWord
        (by rw [getLast_append_nonempty oldHead P hP,
          getLast_append_nonempty newHead P' hP']; exact hLast)
        (by rw [List.head?_append_of_ne_nil R hR,
          List.head?_append_of_ne_nil R' hR']; exact hHead)
    obtain ⟨j, hj, _hUnique⟩ := exists_unique_rank_certification_label_index hn16 hFamily
      (newHead ++ P', U, R' ++ newTail) b K hTargetMax hb hPeriod hEligible
    have hPrefix : (familyOcc ∅ j).1.length = newHead.length + P'.length := by
      rw [hj.1, List.length_append]
    have hInside : P'.length + U.length < 14 * a.toWord.length := by
      have hLength := congrArg List.length hNewPower
      simp only [List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hLength
      exact (Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hR')).trans_eq hLength.symm
    refine ⟨j, congrArg (fun t => t.2.1) hj.1, hj.2, ?_, ?_, ?_⟩
    · rw [hPrefix, hStart, Nat.add_assoc]
    · rw [hPrefix]
      exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hP')
    · rw [hPrefix, Nat.add_assoc]
      exact Nat.add_lt_add_left hInside newHead.length
  choose labels hLabels using hLabel
  have hStarts (k : Fin (2 * h + 1)) : (familyOcc ∅ (labels k)).1.length =
      (newHead.length + phase) + k.val * a.toWord.length := by
    rw [(hLabels k).2.2.1]
    exact Nat.add_right_comm _ _ _
  have hMono : StrictMono labels := by
    intro i j hij
    apply hFamily.ordered.lt_iff_lt.mp
    rw [hStarts i, hStarts j]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hPeriodPos) _
  refine ⟨q, phase, h, labels, hPhase, hPhaseLe, hCut, hCases, hLongBranch, hLeft, hRight,
    hLabels, hMono, ?_⟩
  intro hLong
  have hr : 0 < r := ((isMaximalRankOccurrence_iff n r A _ _ _).mp hMax).1
  have hnpos : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hRootNonempty : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r → d.toWord ≠ [] := by
    intro d hd hEmpty
    exact (root_properties_of_pow_mem_relators n r hnpos hr d hd).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hEmpty)
  exact translated_long_labels_are_consecutive hFamily hRootNonempty (2 * h) labels
    (newHead.length + phase) a.toWord.length hPeriodPos hStarts
      (fun k => by rw [(hLabels k).1]; exact hLong)


end BurnsideX.Proof
