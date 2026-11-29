module

public import BurnsideX.Proof.Word.InitialPeriodicScan
public import BurnsideX.Proof.Rank.StageRunSchemas
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Logic.Function.Basic

/-!
# Initial periodic rows of actual certification scans

The main adapter below uses an explicit `StageRaw.Input`, so its scan-word
interpretation does not choose a nesting parameter. It needs only the first
three matching successor tables and the existence of the fourth successor.
Successful termination is the extra measure inequality in the policy's
certification alternative; the scan's terminal equivalence alone is not
success. No assumption locates a later terminal inside the periodic window.

The threshold gap is explicit, and the row interface has no fixed lower
measure, complement budget, or diameter. Native fourteen-copy geometry must
supply high-own uniqueness and the right-toggle bound. Existing-stage
applications are given in `NearEndFourthTranslate`.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

namespace InitialScan

/-- Normalize a supplied overlap-free sequence by one global complement. -/
def firstHighSequence (raw : ℕ → Bool) (q : ℕ) : Bool :=
  if raw 1 then raw q else !(raw q)

theorem firstHighSequence_one (raw : ℕ → Bool) :
    firstHighSequence raw 1 = true := by
  cases h : raw 1
  · simp only [firstHighSequence, h, Bool.false_eq_true, ite_false, Bool.not_false]
  · simp only [firstHighSequence, h, ite_true]

theorem firstHighSequence_ne {raw : ℕ → Bool} {i j : ℕ}
    (hne : raw i ≠ raw j) : firstHighSequence raw i ≠ firstHighSequence raw j := by
  unfold firstHighSequence
  cases h : raw 1
  · simp only [Bool.false_eq_true, ite_false]
    intro heq
    exact hne (by simpa only [Bool.not_not] using congrArg Bool.not heq)
  · simpa only [h, ite_true] using hne

theorem firstHighSequence_overlap_free (raw : ℕ → Bool)
    (hraw : ∀ start p, 0 < p → ∃ j, j ≤ p ∧
      raw (start + j) ≠ raw (start + p + j)) :
    ∀ start p, 0 < p → ∃ j, j ≤ p ∧
      firstHighSequence raw (start + j) ≠ firstHighSequence raw (start + p + j) := by
  intro start p hp
  obtain ⟨j, hj, hne⟩ := hraw start p hp
  exact ⟨j, hj, firstHighSequence_ne hne⟩

/-- The rectangle identity makes the minimizing left bit independent of the
right column. This is the actual scan's initial comparison, with no extra
minimum hypothesis at another column. -/
theorem rectangle_minimum_all_columns (cost : Bool → Bool → ℚ)
    (hrect : cost false false + cost true true = cost true false + cost false true)
    (b sample : Bool) (h : cost b sample ≤ cost (!b) sample) (right : Bool) :
    cost b right ≤ cost (!b) right := by
  have hrectb : cost b false + cost (!b) true =
      cost (!b) false + cost b true := by
    cases b
    · exact hrect
    · exact hrect.symm
  cases sample with
  | false =>
    cases right with
    | false => exact h
    | true =>
      apply (add_le_add_iff_left (cost b false)).mp
      rw [hrectb]
      exact add_le_add h le_rfl
  | true =>
    cases right with
    | false =>
      apply (add_le_add_iff_right (cost b true)).mp
      rw [← hrectb]
      exact add_le_add le_rfl h
    | true => exact h

/-- Toggling one history entry toggles exactly its label in the finite
mask. Injectivity of Fin values prevents any other label from changing. -/
theorem choice_mask_update_toggle {N : ℕ} (choice : ℕ → Bool) (i : Fin N) :
    Finset.univ.filter (fun k : Fin N =>
        Function.update choice i.val (!(choice i.val)) k.val = true) =
      if i ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true) then
        (Finset.univ.filter (fun k : Fin N => choice k.val = true)).erase i else
        insert i (Finset.univ.filter (fun k : Fin N => choice k.val = true)) := by
  classical
  let mask := Finset.univ.filter (fun k : Fin N => choice k.val = true)
  change Finset.univ.filter (fun k : Fin N =>
    Function.update choice i.val (!(choice i.val)) k.val = true) =
      if i ∈ mask then mask.erase i else insert i mask
  by_cases hi : i ∈ mask
  · rw [ite_eq_left hi]
    have hbit : choice i.val = true := (Finset.mem_filter.mp hi).2
    ext k
    by_cases hki : k = i
    · subst k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        hbit, Bool.not_true, Bool.false_eq_true]
      exact ⟨False.elim, fun hmem => Finset.notMem_erase i mask hmem⟩
    · have hvalue : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.update_of_ne hvalue, Finset.mem_erase]
      exact ⟨fun hmem => ⟨hki, hmem⟩, fun hmem => hmem.2⟩
  · rw [ite_eq_right hi]
    have hbit : choice i.val = false := by
      cases h : choice i.val with
      | false => rfl
      | true => exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    ext k
    by_cases hki : k = i
    · subst k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        hbit, Bool.not_false, Finset.mem_insert, true_or]
    · have hvalue : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.update_of_ne hvalue, Finset.mem_insert, hki, false_or]


/-- The interpretation of a complete choice mask needs only the row
representation fields, with no fixed lower measure or diameter assumption. -/
theorem measure_of_choice {m N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hRows : RankCertificationMeasureRows m N lengths signedOcc cost)
    (choice : ℕ → Bool) (j : Fin N) :
    ((signedOcc (Finset.univ.filter (fun i : Fin N => choice i.val = true)) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j (choice (j.val - 1)) (choice j.val) (choice (j.val + 1)) := by
  classical
  let mask := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  have hmem (i : Fin N) : i ∈ mask ↔ choice i.val = true := by
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdomain : mask.erase j ⊆ Finset.univ.erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ i⟩
  have hleft : ∀ i : Fin N, i ⋖ j → (i ∈ mask.erase j ↔ choice (j.val - 1) = true) := by
    intro i hij
    have hvalues : i.val + 1 = j.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    have hindex : i.val = j.val - 1 := hvalues ▸ (Nat.add_sub_cancel i.val 1).symm
    constructor
    · intro hi
      simpa only [hindex] using (hmem i).mp (Finset.mem_of_mem_erase hi)
    · intro hbit
      exact Finset.mem_erase.mpr ⟨ne_of_lt hij.lt,
        (hmem i).mpr (by simpa only [hindex] using hbit)⟩
  have hright : ∀ i : Fin N, j ⋖ i → (i ∈ mask.erase j ↔ choice (j.val + 1) = true) := by
    intro i hji
    have hvalues : j.val + 1 = i.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
    constructor
    · intro hi
      simpa only [← hvalues] using (hmem i).mp (Finset.mem_of_mem_erase hi)
    · intro hbit
      exact Finset.mem_erase.mpr ⟨ne_of_gt hji.lt,
        (hmem i).mpr (by simpa only [← hvalues] using hbit)⟩
  have hcorner : (if choice j.val then insert j (mask.erase j) else mask.erase j) = mask := by
    cases hbit : choice j.val with
    | false =>
      have hjNot : j ∉ mask := fun hj => Bool.false_ne_true (hbit.symm.trans ((hmem j).mp hj))
      simp only [Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem hjNot]
    | true =>
      have hj : j ∈ mask := (hmem j).mpr hbit
      simp only [ite_true, Finset.insert_erase hj]
  simpa only [hcorner] using hRows.represents j (choice j.val) (mask.erase j)
    (choice (j.val - 1)) (choice (j.val + 1)) hdomain hleft hright

theorem measure_after_next_choice_toggle {m N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hRows : RankCertificationMeasureRows m N lengths signedOcc cost)
    (g : ℕ → Bool) (j k : Fin N) (hk : k.val = j.val + 1) :
    let mask := Finset.univ.filter (fun i : Fin N => g i.val = true)
    ((signedOcc (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j (g (j.val - 1)) (g j.val) (!(g (j.val + 1))) := by
  have h := measure_of_choice hRows (Function.update g k.val (!(g k.val))) j
  rw [choice_mask_update_toggle g k] at h
  have hleft : j.val - 1 < j.val + 1 :=
    (Nat.sub_le j.val 1).trans_lt (Nat.lt_succ_self j.val)
  simpa only [hk, Function.update_of_ne (ne_of_lt hleft),
    Function.update_of_ne (ne_of_lt (Nat.lt_succ_self j.val)), Function.update_self] using h

theorem measure_after_previous_choice_toggle {m N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hRows : RankCertificationMeasureRows m N lengths signedOcc cost)
    (g : ℕ → Bool) (i j : Fin N) (hi : i.val + 1 = j.val) :
    let mask := Finset.univ.filter (fun k : Fin N => g k.val = true)
    ((signedOcc (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j (!(g i.val)) (g j.val) (g (j.val + 1)) := by
  have h := measure_of_choice hRows (Function.update g i.val (!(g i.val))) j
  rw [choice_mask_update_toggle g i] at h
  have hindex : j.val - 1 = i.val := hi ▸ Nat.add_sub_cancel i.val 1
  have hlt : i.val < j.val := hi ▸ Nat.lt_succ_self i.val
  simpa only [hindex, Function.update_self, Function.update_of_ne (ne_of_gt hlt),
    Function.update_of_ne (ne_of_gt (hlt.trans (Nat.lt_succ_self j.val)))] using h

end InitialScan

/-- A successful actual scan has at most two rows when its first three
successor tables agree. The context and low threshold are explicit inputs.
Only the conditional row-three terminal test is used. -/
theorem rank_scan_length_le_two_of_initial_matching_tables
    {m n r N : ℕ} [ctx : StageRaw.Input n r]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hRows : RankCertificationMeasureRows m N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool}
    {threshold : ℕ → ℚ} {g : ℕ → Bool} {mask : Finset (Fin N)}
    {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (low gap : ℚ) (hGap : 0 ≤ gap) (sequence : ℕ → Bool)
    (hThreshold : ∀ q, threshold q = low + if sequence q then gap else 0)
    (hFirst : sequence 1 = true)
    (hOverlap : ∀ start period, 0 < period → ∃ j, j ≤ period ∧
      sequence (start + j) ≠ sequence (start + period + j))
    (hWindow : a + 4 < N)
    (hMatch : ∀ q, 1 ≤ q → q ≤ 3 → ∀ hq : a + q < N,
      ∀ l o z, cost ⟨a + q, hq⟩ l o z = cost ⟨a + 1, ha⟩ l o z)
    (hUnique : ∀ l o z l' o' z', low < cost ⟨a + 1, ha⟩ l o z →
      low < cost ⟨a + 1, ha⟩ l' o' z' → o = o')
    (hRight : ∀ l o z, cost ⟨a + 1, ha⟩ l o (!z) ≤
      cost ⟨a + 1, ha⟩ l o z + gap)
    (hSuccess : ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) ≤ threshold t) : t ≤ 2 := by
  classical
  have hBounds (q : ℕ) : low ≤ threshold q ∧ threshold q ≤ low + gap := by
    rw [hThreshold q]
    cases sequence q with
    | false =>
      simp only [Bool.false_eq_true, ite_false, add_zero]
      exact ⟨le_rfl, le_add_of_nonneg_right hGap⟩
    | true =>
      simp only [ite_true]
      exact ⟨le_add_of_nonneg_right hGap, le_rfl⟩
  have hFirstThreshold : threshold 1 = low + gap := by
    simp only [hThreshold 1, hFirst, ite_true]
  have hDrop : threshold 2 = low ∨ threshold 3 = low := by
    obtain hTwo | hThree := initial_low_of_overlap_free sequence hFirst hOverlap
    · exact Or.inl (by simp only [hThreshold 2, hTwo, Bool.false_eq_true, ite_false, add_zero])
    · exact Or.inr (by simp only [hThreshold 3, hThree, Bool.false_eq_true, ite_false, add_zero])
  have hInitial : ∀ z, cost ⟨a + 1, ha⟩ (g a) (g (a + 1)) z ≤
      cost ⟨a + 1, ha⟩ (g (a + 1)) (g (a + 1)) z := by
    have ha0 : a < N := (Nat.lt_succ_self a).trans ha
    have hcur := InitialScan.measure_of_choice hRows g ⟨a + 1, ha⟩
    have hleft := InitialScan.measure_after_previous_choice_toggle hRows g
      ⟨a, ha0⟩ ⟨a + 1, ha⟩ rfl
    rw [← hScan.mask_eq] at hcur hleft
    have hmin := hScan.initial.1
    rw [hcur, hleft] at hmin
    simp only [Nat.add_sub_cancel] at hmin
    intro z
    have hall := InitialScan.rectangle_minimum_all_columns
      (fun l q => cost ⟨a + 1, ha⟩ l (g (a + 1)) q)
      (hRows.rectangle ⟨a + 1, ha⟩ (g (a + 1))) (g a) (g (a + 1 + 1)) hmin z
    by_cases heq : g (a + 1) = g a
    · rw [heq]
    · simpa only [Bool.eq_not_of_ne heq] using hall
  apply initial_periodic_scan_length_le_two (cost ⟨a + 1, ha⟩) low gap t
    (fun q => g (a + q)) threshold hGap hUnique hRight
    (fun q _ _ _ => hBounds q) hFirstThreshold hDrop
    (by simpa only [Nat.add_zero] using hInitial)
  · intro q hq hq3 hqt
    have hbound : a + q < N := (Nat.add_lt_add_left hqt a).trans hScan.end_bound
    have hnext : a + q + 1 < N := by
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left hqt a).trans_lt hScan.end_bound
    have hcur := InitialScan.measure_of_choice hRows g ⟨a + q, hbound⟩
    have hflip := InitialScan.measure_after_next_choice_toggle hRows g
      ⟨a + q, hbound⟩ ⟨a + q + 1, hnext⟩ rfl
    rw [← hScan.mask_eq] at hcur hflip
    have hrow := hScan.rows q hq hqt
    dsimp only at hrow hflip
    rw [hcur, hflip] at hrow
    simpa only [hMatch q hq hq3 hbound, Nat.add_sub_assoc hq a, Nat.add_assoc] using hrow
  · intro ht z
    subst t
    have hnext : a + 3 + 1 < N := by
      rw [Nat.add_assoc]
      exact hWindow
    have hcur := InitialScan.measure_of_choice hRows g
      ⟨a + 3, hScan.end_bound⟩
    have hflip := InitialScan.measure_after_next_choice_toggle hRows g
      ⟨a + 3, hScan.end_bound⟩ ⟨a + 3 + 1, hnext⟩ rfl
    rw [← hScan.mask_eq] at hcur hflip
    have hleft := hSuccess
    have hright := (hScan.terminal hnext).mp hSuccess
    rw [hcur] at hleft
    rw [hflip] at hright
    have h13 : 1 ≤ 3 := (Nat.le_succ 1).trans (Nat.le_succ 2)
    rw [hMatch 3 h13 le_rfl hScan.end_bound,
      Nat.add_sub_assoc h13 a] at hleft hright
    by_cases hz : z = g (a + 3 + 1)
    · rw [hz]
      exact hleft
    · rw [Bool.eq_not_of_ne hz]
      exact hright

end BurnsideX.Proof
