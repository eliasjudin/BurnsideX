module

public import BurnsideX.Proof.Semicanonical.LongPeriodicLabels
public import BurnsideX.Proof.Semicanonical.PeriodicSignedSourceCuts

/-!
# The first three actual tables in an overlapping periodic window

This adapter is deliberately stated for the existing rank construction and
its actual signed certification family. It constructs adjacency and invokes
the proved physical eight-corner transport. Equal measures alone are never
used as a substitute for equality of a whole table. This is not a construction
of a native-fourteen family.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

theorem first_three_tables_eq_of_five_consecutive_translates
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (a b : FreeGroup (Fin m)) (P Q U : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (_hPeriod : 0 < a.toWord.length) (labels : Fin 5 → Fin J) (base : ℕ)
    (hStarts : ∀ k, (familyOcc ∅ (labels k)).1.length = base + k.val * a.toWord.length)
    (hRoots : ∀ k, familyRoots ∅ (labels k) = b)
    (hBodies : ∀ k, (familyOcc ∅ (labels k)).2.1 = U)
    (hCover : ∀ k : Fin 4, labels k.castSucc ⋖ labels k.succ)
    (hLeft : ∀ k, P.length < (familyOcc ∅ (labels k)).1.length)
    (hRight : ∀ k, (familyOcc ∅ (labels k)).1.length + U.length <
      P.length + N * a.toWord.length) :
    ∀ l own q,
        cost (labels 1) l own q = cost (labels 2) l own q ∧
        cost (labels 1) l own q = cost (labels 3) l own q := by

  have h01 : labels 0 ⋖ labels 1 := hCover 0
  have h12 : labels 1 ⋖ labels 2 := hCover 1
  have h23 : labels 2 ⋖ labels 3 := hCover 2
  have h34 : labels 3 ⋖ labels 4 := hCover 3
  have hNextRight (k : Fin 5) : (familyOcc ∅ (labels k)).1.length ≤
      P.length + N * a.toWord.length :=
    (Nat.le_add_right _ U.length).trans (hRight k).le
  have hShift01 : (familyOcc ∅ (labels 1)).1.length =
      (familyOcc ∅ (labels 0)).1.length + a.toWord.length := by
    rw [hStarts 0, hStarts 1]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.one_mul, Nat.add_zero]
  have hShift12 : (familyOcc ∅ (labels 2)).1.length =
      (familyOcc ∅ (labels 1)).1.length + a.toWord.length := by
    rw [hStarts 1, hStarts 2]
    change base + 2 * a.toWord.length = base + 1 * a.toWord.length + a.toWord.length
    rw [Nat.succ_mul, Nat.add_assoc]
  have hShift23 : (familyOcc ∅ (labels 3)).1.length =
      (familyOcc ∅ (labels 2)).1.length + a.toWord.length := by
    rw [hStarts 2, hStarts 3]
    change base + 3 * a.toWord.length = base + 2 * a.toWord.length + a.toWord.length
    rw [Nat.succ_mul, Nat.add_assoc]
  have hShift34 : (familyOcc ∅ (labels 4)).1.length =
      (familyOcc ∅ (labels 3)).1.length + a.toWord.length := by
    rw [hStarts 3, hStarts 4]
    change base + 4 * a.toWord.length = base + 3 * a.toWord.length + a.toWord.length
    rw [Nat.succ_mul, Nat.add_assoc]
  have hRows12 := rank_certification_eight_corners_of_physical_translates
    hm hn hbound hr hprev hFamily hNarrow hSigned hTables a P Q N hword
      (fun t => if t then labels 1 else labels 0)
      (fun t => if t then labels 2 else labels 1)
      (fun t => if t then labels 3 else labels 2)
      (by intro t; cases t; exact h01; exact h12)
      (by intro t; cases t; exact h12; exact h23)
      b b b U U
      (by intro t; cases t; exact hRoots 0; exact hRoots 1)
      (by intro t; cases t; exact hRoots 1; exact hRoots 2)
      (by intro t; cases t; exact hRoots 2; exact hRoots 3)
      (by intro t; cases t; exact hBodies 0; exact hBodies 1)
      (by intro t; cases t; exact hBodies 1; exact hBodies 2)
      (by intro t; cases t; exact hLeft 0; exact hLeft 1)
      (by intro t; cases t; exact hRight 1; exact hRight 2)
      (by intro t; cases t; exact hNextRight 2; exact hNextRight 3)
      hShift01 hShift12 hShift23
  have hRows23 := rank_certification_eight_corners_of_physical_translates
    hm hn hbound hr hprev hFamily hNarrow hSigned hTables a P Q N hword
      (fun t => if t then labels 2 else labels 1)
      (fun t => if t then labels 3 else labels 2)
      (fun t => if t then labels 4 else labels 3)
      (by intro t; cases t; exact h12; exact h23)
      (by intro t; cases t; exact h23; exact h34)
      b b b U U
      (by intro t; cases t; exact hRoots 1; exact hRoots 2)
      (by intro t; cases t; exact hRoots 2; exact hRoots 3)
      (by intro t; cases t; exact hRoots 3; exact hRoots 4)
      (by intro t; cases t; exact hBodies 1; exact hBodies 2)
      (by intro t; cases t; exact hBodies 2; exact hBodies 3)
      (by intro t; cases t; exact hLeft 1; exact hLeft 2)
      (by intro t; cases t; exact hRight 2; exact hRight 3)
      (by intro t; cases t; exact hNextRight 3; exact hNextRight 4)
      hShift12 hShift23 hShift34
  intro l own q
  exact ⟨hRows12 l own q, (hRows12 l own q).trans (hRows23 l own q)⟩


theorem first_three_tables_eq_of_five_long_translates
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (a b : FreeGroup (Fin m)) (P Q U : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hPeriod : 0 < a.toWord.length) (labels : Fin 5 → Fin J) (base : ℕ)
    (hStarts : ∀ k, (familyOcc ∅ (labels k)).1.length = base + k.val * a.toWord.length)
    (hRoots : ∀ k, familyRoots ∅ (labels k) = b)
    (hBodies : ∀ k, (familyOcc ∅ (labels k)).2.1 = U)
    (hLong : a.toWord.length ≤ U.length)
    (hLeft : ∀ k, P.length < (familyOcc ∅ (labels k)).1.length)
    (hRight : ∀ k, (familyOcc ∅ (labels k)).1.length + U.length <
      P.length + N * a.toWord.length) :
    (∀ k : Fin 4, labels k.castSucc ⋖ labels k.succ) ∧
      ∀ l own q,
        cost (labels 1) l own q = cost (labels 2) l own q ∧
        cost (labels 1) l own q = cost (labels 3) l own q := by

  have hnpos : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hRootNonempty : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r → d.toWord ≠ [] := by
    intro d hd hEmpty
    exact (root_properties_of_pow_mem_relators n r hnpos hr d hd).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hEmpty)
  have hCover := translated_long_labels_are_consecutive hFamily hRootNonempty 4 labels
    base a.toWord.length hPeriod hStarts (fun k => by rw [hBodies k]; exact hLong)
  exact ⟨hCover, first_three_tables_eq_of_five_consecutive_translates hm hn hbound hr hprev
    hFamily hNarrow hSigned hTables a b P Q U N hword hPeriod labels base hStarts
      hRoots hBodies hCover hLeft hRight⟩


end BurnsideX.Proof
