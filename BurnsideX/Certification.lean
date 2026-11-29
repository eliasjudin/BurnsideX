module

import all ART.Rank.RankTwoNonemptyCorrectionPerimeters
import BurnsideX.NeighborAllowance
public import ART.Rank.RankOneCorrectionShape
public import ART.Rank.PeriodicRunWindows
public import ART.Semicanonical.CommonInitialReferenceMinimum
public import ART.Semicanonical.CertificationShortScan
public import ART.Semicanonical.PeriodicCertificationCubeRows
public import Mathlib.Tactic.NormNum

/-! # Quantitative certification from complementary rows

A matched-corner complement budget and the diameter of just one orientation
already give a uniformly short side. The applications use upstream's actual signed-family, measure-table, and
scan-word interfaces.
-/

@[expose] public section

namespace BurnsideX.Certification

/-- The two thresholds required in ART §5.3 exist exactly at this numerical
boundary. Here `tau ≥ 0` ensures that the required separation is positive. -/
theorem paper_thresholds_iff (n tau : ℚ) (htau : 0 ≤ tau) :
    (∃ lo hi : ℚ, n / 2 + 5 * tau + 2 ≤ lo ∧ lo < hi ∧
      2 * tau + 1 ≤ hi - lo ∧ hi ≤ n - (11 * tau + 5)) ↔ 36 * tau + 16 ≤ n := by
  constructor
  · rintro ⟨lo, hi, hlo, _, hgap, hhi⟩
    linarith
  · intro hn
    refine ⟨n / 2 + 5 * tau + 2, n / 2 + 7 * tau + 3, le_rfl, ?_, ?_, ?_⟩ <;> linarith

/-- If both orientations had a corner at or above the displayed threshold,
compare them at the first of these corners and transport only the second.
Neither attainment of extrema nor finiteness of the corner set is necessary. -/
theorem exists_uniformly_short_side {ι : Type*} (cost : Bool → ι → ℚ)
    (n slack diameter : ℚ)
    (hbudget : ∀ i, cost false i + cost true i < n + slack)
    (hdiam : ∀ i j, cost true i < cost true j + diameter) :
    ∃ own : Bool, ∀ i, cost own i < (n + slack + diameter) / 2 := by
  by_cases h : ∀ i, cost false i < (n + slack + diameter) / 2
  · exact ⟨false, h⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    refine ⟨true, fun i => ?_⟩
    linarith only [hj, hbudget j, hdiam i j]

/-- Keeping the original marginal ceiling and bit separation, but asking
only for the improved short-side floor, gives this exact boundary. -/
theorem short_side_thresholds_iff (n tau : ℚ) (htau : 0 ≤ tau) :
    (∃ lo hi : ℚ, n / 2 + 3 * tau + 1 ≤ lo ∧ lo < hi ∧
      2 * tau + 1 ≤ hi - lo ∧ hi ≤ n - (11 * tau + 5)) ↔ 32 * tau + 14 ≤ n := by
  constructor
  · rintro ⟨lo, hi, hlo, _, hgap, hhi⟩
    linarith
  · intro hn
    refine ⟨n / 2 + 3 * tau + 1, n / 2 + 5 * tau + 2, le_rfl, ?_, ?_, ?_⟩ <;> linarith

/-- Using the one-right-column orientation floor together with the printed
marginal ceiling and binary gap, the new numerical boundary is `34τ + 15`.
Here only these three conditions are asserted. -/
theorem right_column_thresholds_iff (n tau : ℚ) (htau : 0 ≤ tau) :
    (∃ lo hi : ℚ, n / 2 + tau + 3 * (2 * tau + 1) / 2 ≤ lo ∧ lo < hi ∧
      2 * tau + 1 ≤ hi - lo ∧ hi ≤ n - (11 * tau + 5)) ↔ 34 * tau + 15 ≤ n := by
  have hgap : 0 < 2 * tau + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two htau) zero_lt_one
  have hcoefficient : (2 : ℚ) + 5 * 2 + 2 * 11 = 34 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (2 : ℕ) + 5 * 2 + 2 * 11 = 34 from rfl))
  have hconstant : (5 : ℚ) + 2 * 5 = 15 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (congrArg (fun k : ℕ => (k : ℚ)) (show (5 : ℕ) + 2 * 5 = 15 from rfl))
  have hbudget : 2 * tau + 5 * (2 * tau + 1) + 2 * (11 * tau + 5) = 34 * tau + 15 := by
    calc
      _ = (2 * tau + (5 * 2) * tau + (2 * 11) * tau) + (5 + 2 * 5) := by
        rw [mul_add, mul_add, mul_one, ← mul_assoc (5 : ℚ) 2, ← mul_assoc (2 : ℚ) 11,
          ← add_assoc (2 * tau) ((5 * 2) * tau) 5,
          add_add_add_comm (2 * tau + (5 * 2) * tau) 5 ((2 * 11) * tau) (2 * 5)]
      _ = _ := by rw [← add_mul, ← add_mul, hcoefficient, hconstant]
  rw [Estimates.right_column_thresholds_iff_of_gap n tau (2 * tau + 1) (11 * tau + 5) hgap,
    hbudget]

/-- At `n = 301`, `tau = 8`, the marginal upper bound 208 and the required
spacing 17 force the low threshold to be at most 191. These two rectangular
cost tables obey the scaled complement, diameter, and one-neighbour bounds,
yet a side above 191 need not dominate its opposite at every corner. -/
theorem scalar_dominance_counterexample_301 :
    ∃ cost : Bool → Bool → Bool → ℚ,
      (∀ l own q, 9 ≤ cost l own q) ∧
      (∀ own, cost false own false + cost true own true =
        cost true own false + cost false own true) ∧
      (∀ l q, 301 - 16 < cost l false q + cost l true q ∧
        cost l false q + cost l true q < 301 + 16) ∧
      (∀ own l q l' q', cost l own q < cost l' own q' + 34) ∧
      (∀ own l q, cost l own q < cost (!l) own q + 17 ∧
        cost l own q < cost l own (!q) + 17) ∧
      191 < cost false false false ∧ cost true false true < cost true true true := by
  let increment : Bool → ℚ := fun b => if b then 67 / 4 else 0
  let cost : Bool → Bool → Bool → ℚ := fun l own q =>
    if own then 251 / 2 + increment l + increment q
    else 765 / 4 - increment l - increment q
  refine ⟨cost, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l own q; cases l <;> cases own <;> cases q <;> norm_num [cost, increment]
  · intro own; cases own <;> norm_num [cost, increment]
  · intro l q; cases l <;> cases q <;> norm_num [cost, increment]
  · intro own l q l' q'; cases own <;> cases l <;> cases q <;> cases l' <;> cases q' <;>
      norm_num [cost, increment]
  · intro own l q; cases own <;> cases l <;> cases q <;> norm_num [cost, increment]
  · norm_num [cost, increment]
  · norm_num [cost, increment]

/-- At exponent 555 the original high threshold is 385.5. The scalar tables
permit a crossing there while another corner has measure below 78, even when
the original side is eligible and the one-neighbour and rectangle laws hold.
The improved geometric lower budget rules out this obstruction at rank two. -/
theorem scalar_marginal_counterexample_555 :
    ∃ cost : Bool → Bool → Bool → ℚ,
      (∀ own, cost false own false + cost true own true =
        cost true own false + cost false own true) ∧
      (∀ l q, 555 - 30 < cost l false q + cost l true q ∧
        cost l false q + cost l true q < 555 + 30) ∧
      (∀ own l q l' q', cost l own q < cost l' own q' + 62) ∧
      (∀ own l q, cost l own q < cost (!l) own q + 31 ∧
        cost l own q < cost l own (!q) + 31) ∧
      78 ≤ cost false false false ∧ cost true false true < 78 ∧
      cost false true false ≤ 555 / 2 + 108 ∧ 555 / 2 + 108 < cost false true true := by
  let increment : Bool → ℚ := fun b => if b then 495 / 16 else 0
  let cost : Bool → Bool → Bool → ℚ := fun l own q =>
    if own then 3083 / 8 + increment l + increment q
    else 559 / 4 - increment l - increment q
  refine ⟨cost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro own; cases own <;> norm_num [cost, increment]
  · intro l q; cases l <;> cases q <;> norm_num [cost, increment]
  · intro own l q l' q'; cases own <;> cases l <;> cases q <;> cases l' <;> cases q' <;>
      norm_num [cost, increment]
  · intro own l q; cases own <;> cases l <;> cases q <;> norm_num [cost, increment]
  all_goals norm_num [cost, increment]

open ART

/-- Upstream's actual cost tables give the uniform short-side conclusion at
`n / 2 + 46`, improving the `n / 2 + 77` in `CertificationShortSides`. -/
theorem exists_uniformly_short_rank_side
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) : ∃ own : Bool, ∀ l q, cost j l own q < (n : ℚ) / 2 + 46 := by
  obtain ⟨own, hshort⟩ := exists_uniformly_short_side
    (fun own (p : Bool × Bool) => cost j p.1 own p.2) (n : ℚ) 30 62
    (fun p => (hTables.complement_budget j p.1 p.2).2)
    (fun p q => (hTables.diameter j true p.1 p.2 q.1 q.2).1)
  refine ⟨own, fun l q => ?_⟩
  have h := hshort (l, q)
  change cost j l own q < ((n : ℚ) + 30 + 62) / 2 at h
  linarith only [h]

/-- One orientation yields an actual two-label witness under the sharper
short-side threshold. This uses the same geometric inputs and witness predicate
as upstream `exists_rank_certification_short_scan_word`. -/
theorem exists_short_scan_word {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) (threshold : ℕ → ℚ)
    (hthreshold : (n : ℚ) / 2 + 46 ≤ threshold 1) :
    ∃ own : Bool, ∃ g : ℕ → Bool, ∃ mask : Finset (Fin N), ∃ W : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        a 1 ha own threshold g mask W ∧
      ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) / (lengths ⟨a + 1, ha⟩ : ℚ) < threshold 1 := by
  obtain ⟨own, hshort⟩ := exists_uniformly_short_rank_side hTables ⟨a + 1, ha⟩
  obtain ⟨t, g, mask, W, hScan⟩ := exists_rank_certification_scan_word hSigned hTables a ha own threshold
  obtain ⟨hend, hmeasure⟩ := rank_certification_scan_word_end_eq_one_of_uniformly_short hTables hScan
    (fun l q => (hshort l q).trans_le hthreshold)
  exact ⟨own, g, mask, W, by simpa only [hend] using hScan, hmeasure⟩

section PeriodicWindow

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}

include hTables in
/-- Two actual interior rows with matching cost tables must select the same
orientation once both crossing thresholds reach the improved short-side floor. -/
theorem scan_own_eq_of_matching_tables
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (q q' : ℕ) (hq : 1 ≤ q) (hqt : q < t) (hq' : 1 ≤ q') (hqt' : q' < t)
    (hrows : ∀ l o z, cost ⟨a + q, by have := hScan.end_bound; omega⟩ l o z =
      cost ⟨a + q', by have := hScan.end_bound; omega⟩ l o z)
    (hlo : (n : ℚ) / 2 + 46 ≤ threshold q) (hlo' : (n : ℚ) / 2 + 46 ≤ threshold q') :
    g (a + q) = g (a + q') := by
  let index (s : ℕ) (hs : s < t) : Fin N := ⟨a + s, by have := hScan.end_bound; omega⟩
  have high (s : ℕ) (hs : 1 ≤ s) (hst : s < t) : threshold s <
      cost (index s hst) (g (a + s - 1)) (g (a + s)) (!(g (a + s + 1))) := by
    have hcross := (hScan.rows s hs hst).2
    have hturned := rank_certification_measure_after_next_choice_toggle hTables g
      (index s hst) ⟨a + s + 1, by have := hScan.end_bound; omega⟩ rfl
    rw [← hScan.mask_eq] at hturned
    exact hcross.trans_eq hturned
  obtain ⟨short, hshort⟩ := exists_uniformly_short_rank_side hTables (index q hqt)
  have hne : g (a + q) ≠ short := by
    intro heq
    have hh := high q hq hqt
    rw [heq] at hh
    exact (not_lt_of_ge (hlo.trans hh.le)) (hshort _ _)
  have hne' : g (a + q') ≠ short := by
    intro heq
    have hh := high q' hq' hqt'
    change threshold q' < cost ⟨a + q', _⟩ _ _ _ at hh
    rw [heq, ← hrows] at hh
    exact (not_lt_of_ge (hlo'.trans hh.le)) (hshort _ _)
  cases short <;> cases h : g (a + q) <;> cases h' : g (a + q') <;> simp_all

include hSigned hTables in
/-- A matching window of full cost rows forces an overlap of the binary
threshold sequence. Compared with the pinned period-at-least-two lemma, this
allows the lower threshold `n / 2 + 46` and uses no equality of the original
measures beyond the full-row window. The given initial bit fixes its left edge. -/
theorem no_periodic_scan_of_matching_tables
    {lo : ℚ} (hlo : (n : ℚ) / 2 + 46 ≤ lo)
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own (fun q => lo + if rankCertificationSequence q then 31 else 0) g mask W)
    (first period : ℕ) (hfirst : 1 ≤ first) (hperiod : 0 < period)
    (hinside : first + 2 * period < t)
    (hInitial : g (a + first - 1) = g (a + (first + period) - 1))
    (hRows : ∀ q (hq : first ≤ q) (hq' : q ≤ first + period), ∀ l o z,
      cost ⟨a + q, by have := hScan.end_bound; omega⟩ l o z =
        cost ⟨a + (q + period), by have := hScan.end_bound; omega⟩ l o z) : False := by
  have hbound := hScan.end_bound
  have hFloor (q : ℕ) : (n : ℚ) / 2 + 46 ≤ lo + if rankCertificationSequence q then 31 else 0 := by
    cases rankCertificationSequence q <;> simp <;> linarith
  have hOwn (q : ℕ) (hq : first ≤ q) (hq' : q ≤ first + period) :
      g (a + q) = g (a + (q + period)) :=
    scan_own_eq_of_matching_tables hTables hScan q (q + period) (by omega) (by omega)
      (by omega) (by omega) (hRows q hq hq') (hFloor q) (hFloor _)
  let values := fun q => if h : a + q < N then
    ((signedOcc mask ⟨a + q, h⟩).2.1.length : ℚ) / lengths ⟨a + q, h⟩ else 0
  have hvalues (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) : values q =
      ((signedOcc mask ⟨a + q, by omega⟩).2.1.length : ℚ) / lengths ⟨a + q, by omega⟩ := by
    simp only [values, dite_eq_left (by omega : a + q < N)]
  have hrepeat (j : ℕ) (hj : j ≤ period) : values (first + j) = values (first + period + j) := by
    let q := first + j
    have hq : first ≤ q := by dsimp [q]; omega
    have hq' : q ≤ first + period := by dsimp [q]; omega
    have hLeft : g (a + q - 1) = g (a + (q + period) - 1) := by
      by_cases hf : q = first
      · simpa only [hf] using hInitial
      · have hh := hOwn (q - 1) (by omega) (by omega)
        rwa [show a + (q - 1) = a + q - 1 by omega,
          show a + (q - 1 + period) = a + (q + period) - 1 by omega] at hh
    have hmeasure := (rank_certification_scan_next_eq_of_equal_right_corners hTables hScan
      q (q + period) (by omega) (by omega) (by omega) (by omega) (fun z => by
        rw [← hLeft, ← hOwn q hq hq']; exact hRows q hq hq' _ _ z)).2
    rw [show first + period + j = q + period by dsimp [q]; omega]
    change values q = values (q + period)
    rw [hvalues q (by omega) (by omega), hvalues (q + period) (by omega) (by omega)]
    exact hmeasure
  have hoverlap := rank_certification_threshold_overlap_of_repeated_interior_values hSigned hTables
    hScan values hvalues first period hfirst hinside hrepeat
  obtain ⟨j, hj, hne⟩ := rankCertificationSequence_spec exists_overlapFree_binary first period hperiod
  exact hne (hoverlap j hj)

include hSigned hTables in
/-- Changing only the right neighbour changes the cost by less than 31 periods.
At the right boundary the corresponding two costs coincide. -/
theorem cost_lt_other_right_add_thirty_one (j : Fin N) (hj : 0 < j.val)
    (l side z w : Bool) : cost j l side z < cost j l side w + 31 := by
  by_cases heq : z = w
  · rw [heq]; linarith
  have hw : (!z) = w := by cases z <;> cases w <;> simp_all
  by_cases hk : j.val + 1 < N
  · let k : Fin N := ⟨j.val + 1, hk⟩
    let f (p : ℕ) := if p = j.val then side else if p = j.val - 1 then l else z
    let T := Finset.univ.filter (fun i : Fin N => f i.val = true)
    have h := (rank_certification_signed_toggle_measure_bounds hSigned hTables T k j
      (by intro e; have := congrArg Fin.val e; dsimp [k] at this; omega)).1
    have hcur := rank_certification_measure_of_choice hTables f j
    have hflip := rank_certification_measure_after_next_choice_toggle hTables f j k rfl
    change ((signedOcc T j).2.1.length : ℚ) / lengths j = _ at hcur
    change ((signedOcc (if k ∈ T then T.erase k else insert k T) j).2.1.length : ℚ) / lengths j = _ at hflip
    rw [hcur, hflip] at h
    have hfLeft : f (j.val - 1) = l := by unfold f; split_ifs <;> first | rfl | omega
    have hfSide : f j.val = side := by simp [f]
    have hfRight : f (j.val + 1) = z := by unfold f; split_ifs <;> first | rfl | omega
    rw [hfLeft, hfSide, hfRight, hw] at h
    exact h
  · have hnone (k : Fin N) : ¬j ⋖ k := by
      intro h
      have hv := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
      have := k.isLt
      omega
    have h := hTables.right_boundary j hnone l side
    cases z <;> cases w <;> simp_all

include hTables in
/-- A high terminal scan has a column where both possible left choices put
its initial orientation above threshold. Initial left minimization propagates
across right columns by the rectangle identity. -/
theorem high_scan_has_high_initial_column
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (hhigh : threshold t < ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      lengths ⟨a + t, hScan.end_bound⟩) :
    ∃ z, ∀ l, threshold 1 < cost ⟨a + 1, ha⟩ l own z := by
  let j : Fin N := ⟨a + 1, ha⟩
  have hcur := rank_certification_measure_of_choice hTables g j
  have hleft := rank_certification_measure_after_previous_choice_toggle hTables g
    ⟨a, by omega⟩ j rfl
  rw [← hScan.mask_eq] at hcur hleft
  have hmin := hScan.initial.1
  rw [hcur, hleft] at hmin
  change cost j (g (a + 1 - 1)) (g (a + 1)) (g (a + 2)) ≤
    cost j (!(g (a + 1 - 1))) (g (a + 1)) (g (a + 2)) at hmin
  simp only [Nat.add_sub_cancel, hScan.first] at hmin
  have hex : ∃ z, threshold 1 < cost j (g a) own z := by
    by_cases ht : t = 1
    · refine ⟨g (a + 2), ?_⟩
      subst t
      rw [hcur] at hhigh
      simpa only [j, Nat.add_sub_cancel, hScan.first] using hhigh
    · have ht' : 1 < t := by have := hScan.end_pos; omega
      have hc := (hScan.rows 1 (by omega) ht').2
      have hnext := rank_certification_measure_after_next_choice_toggle hTables g j
        ⟨a + 1 + 1, by have := hScan.end_bound; omega⟩ rfl
      rw [← hScan.mask_eq] at hnext
      refine ⟨!(g (a + 2)), ?_⟩
      simpa only [j, Nat.add_sub_cancel, hScan.first] using hc.trans_eq hnext
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, fun l => ?_⟩
  by_cases h : l = g a
  · simpa only [h] using hz
  · have hbit : l = !(g a) := by cases l <;> cases e : g a <;> simp_all
    rw [hbit]
    exact hz.trans_le (rational_rectangle_weak_row_minimum_at_all_columns
      (fun l z => cost j l own z) (hTables.rectangle j own) (g a) (g (a + 2)) hmin z)

include hSigned hTables in
/-- A high terminal outcome forces uniform strict domination at the improved
`n / 2 + 46` floor. The argument uses the actual scan's minimizing initial
left choice, a condition absent from the single-high-corner counterexample. -/
theorem high_scan_side_uniformly_dominates
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (hlo : (n : ℚ) / 2 + 46 ≤ threshold 1)
    (hhigh : threshold t < ((signedOcc mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
      lengths ⟨a + t, hScan.end_bound⟩)
    (l q l' q' : Bool) : cost ⟨a + 1, ha⟩ l' (!own) q' < cost ⟨a + 1, ha⟩ l own q := by
  let j : Fin N := ⟨a + 1, ha⟩
  obtain ⟨z, hz⟩ := high_scan_has_high_initial_column hTables hScan hhigh
  have hsum : cost j l' own z + cost j l' (!own) z < (n : ℚ) + 30 := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using (hTables.complement_budget j l' z).2
  have hown := cost_lt_other_right_add_thirty_one hSigned hTables j (by dsimp [j]; omega) l own z q
  have hopp := cost_lt_other_right_add_thirty_one hSigned hTables j (by dsimp [j]; omega) l' (!own) q' z
  change ∀ l, threshold 1 < cost j l own z at hz
  change cost j l' (!own) q' < cost j l own q
  linarith only [hlo, hz l, hz l', hsum, hown, hopp]

include hSigned hTables in
/-- Changing only the left neighbour of a positive label changes the cost by
less than 31 periods. -/
theorem cost_lt_other_left_add_thirty_one (j : Fin N) (hj : 0 < j.val)
    (l w side z : Bool) : cost j l side z < cost j w side z + 31 := by
  by_cases heq : l = w
  · rw [heq]; linarith
  have hw : (!l) = w := by cases l <;> cases w <;> simp_all
  let k : Fin N := ⟨j.val - 1, by have := j.isLt; omega⟩
  let f (p : ℕ) := if p = j.val then side else if p = j.val - 1 then l else z
  let T := Finset.univ.filter (fun i : Fin N => f i.val = true)
  have h := (rank_certification_signed_toggle_measure_bounds hSigned hTables T k j
    (by intro e; have := congrArg Fin.val e; dsimp [k] at this; omega)).1
  have hcur := rank_certification_measure_of_choice hTables f j
  have hflip := rank_certification_measure_after_previous_choice_toggle hTables f k j (by dsimp [k]; omega)
  change ((signedOcc T j).2.1.length : ℚ) / lengths j = _ at hcur
  change ((signedOcc (if k ∈ T then T.erase k else insert k T) j).2.1.length : ℚ) / lengths j = _ at hflip
  rw [hcur, hflip] at h
  have hfLeft : f (j.val - 1) = l := by unfold f; split_ifs <;> first | rfl | omega
  have hfSide : f j.val = side := by simp [f]
  have hfRight : f (j.val + 1) = z := by unfold f; split_ifs <;> first | rfl | omega
  simpa only [k, hfLeft, hfSide, hfRight, hw] using h

include hSigned hTables in
/-- Matched unprocessed costs with the left bit clear at both choices of the
right neighbour force agreement of interior orientations at the lower floor. -/
theorem high_rows_own_eq_of_matching_right_columns
    (i j : Fin N) (hi : 0 < i.val) (hj : 0 < j.val)
    (l o z l' o' z' : Bool)
    (hmatch : ∀ q, cost i false false q = cost j false false q)
    (hHigh : (n : ℚ) / 2 + 123 / 2 < cost i l o z)
    (hHigh' : (n : ℚ) / 2 + 123 / 2 < cost j l' o' z') : o = o' := by
  have htransport (u v : Fin N) (hu : 0 < u.val) (hv : 0 < v.val)
      (matchRow : ∀ q, cost u false false q = cost v false false q)
      (x y x' y' : Bool) : cost u x false y < cost v x' false y' + 93 := by
    have h₁ := cost_lt_other_left_add_thirty_one hSigned hTables u hu x false false y
    have h₂ := cost_lt_other_left_add_thirty_one hSigned hTables v hv false x' false y
    have h₃ := cost_lt_other_right_add_thirty_one hSigned hTables v hv x' false y y'
    rw [matchRow] at h₁
    linarith only [h₁, h₂, h₃]
  cases o <;> cases o'
  · rfl
  · have h := htransport i j hi hj hmatch l z l' z'
    linarith only [hHigh, hHigh', h, (hTables.complement_budget j l' z').2]
  · have h := htransport j i hj hi (fun q => (hmatch q).symm) l' z' l z
    linarith only [hHigh, hHigh', h, (hTables.complement_budget i l z).2]
  · rfl

include hSigned hTables in
theorem scan_own_eq_of_matching_right_columns
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha own threshold g mask W)
    (q q' : ℕ) (hq : 1 ≤ q) (hqt : q < t) (hq' : 1 ≤ q') (hqt' : q' < t)
    (hmatch : ∀ z, cost ⟨a + q, by have := hScan.end_bound; omega⟩ false false z =
      cost ⟨a + q', by have := hScan.end_bound; omega⟩ false false z)
    (hlo : (n : ℚ) / 2 + 123 / 2 ≤ threshold q) (hlo' : (n : ℚ) / 2 + 123 / 2 ≤ threshold q') :
    g (a + q) = g (a + q') := by
  let index (s : ℕ) (hs : s < t) : Fin N := ⟨a + s, by have := hScan.end_bound; omega⟩
  have high (s : ℕ) (hs : 1 ≤ s) (hst : s < t) : threshold s <
      cost (index s hst) (g (a + s - 1)) (g (a + s)) (!(g (a + s + 1))) := by
    have hcross := (hScan.rows s hs hst).2
    have hturned := rank_certification_measure_after_next_choice_toggle hTables g
      (index s hst) ⟨a + s + 1, by have := hScan.end_bound; omega⟩ rfl
    rw [← hScan.mask_eq] at hturned
    exact hcross.trans_eq hturned
  exact high_rows_own_eq_of_matching_right_columns hSigned hTables (index q hqt) (index q' hqt')
    (by dsimp [index]; omega) (by dsimp [index]; omega) _ _ _ _ _ _ hmatch
    (hlo.trans_lt (high q hq hqt)) (hlo'.trans_lt (high q' hq' hqt'))

end PeriodicWindow

/-- In a selected rank-two face, both pieces cut from the raw complementary
fraction are constant runs. Each costs strictly less than one period of the
nonconstant rank-two root. This bound is independent of the exponent cutoff. -/
theorem rank_two_complement_length_of_selected_diagram
    {m n : ℕ} (hn : 0 < n) (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n 2)
    (K : ℕ) (u raw middle : List (Fin m × Bool))
    (hraw : raw <+: (List.replicate K c.toWord).flatten)
    (hsum : u.length + raw.length = n * c.toWord.length)
    (d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m))
    (hD : RankOneCorrectionShapeHypotheses m d₁ d₂ d₃)
    (hE : RankOneCorrectionShapeHypotheses m e₁ e₂ e₃)
    (hsplit : raw = d₂.toWord ++ middle ++ e₁.toWord) :
    n * c.toWord.length < u.length + middle.length + 2 * c.toWord.length := by
  have hprim := (root_properties_of_pow_mem_relators n 2 hn (by omega) c hc).1
  have hnon := primitive_word_not_constant_of_pow_absent n 1 le_rfl c hprim
    (relator_not_mem_earlier_of_definition n 2 hn (by omega) _ hc)
  have hLeft : d₂.toWord <:+: raw := ⟨[], middle ++ e₁.toWord, by simp [hsplit, List.append_assoc]⟩
  have hRight : e₁.toWord <:+: raw := ⟨d₂.toWord ++ middle, [], by simp [hsplit]⟩
  obtain ⟨x, S, hx⟩ := hD.right
  obtain ⟨y, T, hy⟩ := hE.left
  have hs := constant_run_overlap_lt_period c.toWord d₂.toWord K S x hnon
    (hLeft.trans hraw.isInfix) (hx ▸ List.infix_refl _)
  have ht := constant_run_overlap_lt_period c.toWord e₁.toWord K T y hnon
    (hRight.trans hraw.isInfix) (hy ▸ List.infix_refl _)
  have hlen := congrArg List.length hsplit
  simp only [List.length_append] at hlen
  omega

section RankTwoFaces

variable {m n N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)} {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n 2 N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 557 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles)

include hCert hSigned hm hn hbound hprev in
/-- The improved lower budget holds on the actual designated complementary
occurrence, by the pinned comparison of selected and stored face diagrams. -/
theorem rank_two_signed_face_lower (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T) :
    n * lengths j < (signedOcc T j).2.1.length + (signedOcc (insert j T) j).2.1.length + 2 * lengths j := by
  classical
  have hactive : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have stage := hCert.stage T
  have hold := hSigned.processed_diagram (insert j T) j (Finset.mem_insert_self j T)
  rw [Finset.erase_insert hj, ← stage.period_length j hactive] at hold
  obtain ⟨K, hfrac⟩ := stage.fractional j hactive
  obtain ⟨P, Q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _, hdiagram, _, hselD, hselE⟩ :=
    ART.exists_actual_selected_rank_two_face_diagram hm hn hbound hprev (words T) (words (insert j T))
      (familyRoots T j) (familyOcc T j).1 (familyOcc T j).2.1 (familyOcc T j).2.2
      stage.canonical (stage.relator j hactive) (stage.maximal j hactive) K hfrac
      (stage.sixteen_periods hactive) (stage.upper_le_n_sub_fortysix hactive)
      (hCert.face T j hactive).2.1 _ _ hold
  obtain ⟨AD, BD, pD, qD, XD, hAD, hBD, hD⟩ := hselD
  obtain ⟨AE, BE, pE, qE, XE, hAE, hBE, hE⟩ := hselE
  have shapeD := rankOne_selected_correction_shape (by omega : 0 < m) hn (hprev 1 le_rfl)
    AD BD pD qD XD d₁ d₂ d₃ hAD hBD hD
  have shapeE := rankOne_selected_correction_shape (by omega : 0 < m) hn (hprev 1 le_rfl)
    AE BE pE qE XE e₁ e₂ e₃ hAE hBE hE
  let a := familyRoots T j
  let u := (familyOcc T j).2.1
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  have ha := stage.relator j hactive
  have hcores : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles := fun i hi =>
    (hprev i hi).toRankCoreHypotheses
  have hinv : a⁻¹ ^ n ∈ relators n 2 := by
    simpa only [a, inv_pow] using relators_inv_of_core n 2 (by omega) (by omega) hcores _ ha
  have huN := (stage.upper_le_n_sub_fortysix hactive).trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  obtain ⟨hraw, hsum⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).2 n u K hfrac huN V rfl
  have hsmall := rank_two_complement_length_of_selected_diagram (by omega) a⁻¹ hinv n u V.toWord middle
    (by simpa only [FreeGroup.toWord_inv] using hraw)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, add_comm] using hsum)
    d₁ d₂ d₃ e₁ e₂ e₃ shapeD shapeE hdiagram.raw
  have hstart := hdiagram.contains_start
  have hend := hdiagram.contains_end
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length, a, u, stage.period_length j hactive] at hsmall
  rw [((hSigned.side T j).unprocessed hj).1]
  omega

include hCert hSigned hTables hm hn hbound hprev in
/-- Lower complementary costs at every actual rank-two table corner. -/
theorem rank_two_complement_cost_lower (j : Fin N) (l q : Bool) :
    (n : ℚ) - 2 < cost j l false q + cost j l true q := by
  obtain ⟨T, hT, hleft, hright⟩ := exists_cover_neighbour_mask j l q
  have hj : j ∉ T := fun h => Finset.notMem_erase j Finset.univ (hT h)
  have hfalse := hTables.represents j false T l q hT hleft hright
  have htrue := hTables.represents j true T l q hT hleft hright
  simp only [Bool.false_eq_true, ite_false, ite_true] at hfalse htrue
  rw [← hfalse, ← htrue, ← add_div]
  apply (lt_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j)).mpr
  have hnat := rank_two_signed_face_lower hCert hSigned hm hn hbound hprev T j hj
  have hcast : (n : ℚ) * lengths j <
      ((signedOcc T j).2.1.length : ℚ) + ((signedOcc (insert j T) j).2.1.length : ℚ) + 2 * lengths j := by
    exact_mod_cast hnat
  linarith only [hcast]

end RankTwoFaces

/-- Interior rows of an actual scan with the rank-two lower budget stay at
least 78 at every corner up to threshold `n − 142`. This is the all-mask row
estimate used in the nonempty rank-two correction-perimeter proof. -/
theorem scan_interior_not_marginal_of_complement_budget
    {m n r N : ℕ} {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hbudget : ∀ j l z, (n : ℚ) - 2 < cost j l false z + cost j l true z)
    {a t : ℕ} {ha : a + 1 < N} {initial : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha initial threshold g mask W)
    (q : ℕ) (hq : 1 ≤ q) (hqt : q < t)
    (hlow : 140 ≤ threshold q) (hhigh : threshold q ≤ (n : ℚ) - 142)
    (l own z : Bool) : 78 ≤ cost ⟨a + q, by have := hScan.end_bound; omega⟩ l own z := by
  let j : Fin N := ⟨a + q, by have := hScan.end_bound; omega⟩
  have hcurrent := rank_certification_measure_of_choice hTables g j
  have hflip := rank_certification_measure_after_next_choice_toggle hTables g j
    ⟨a + q + 1, by have := hScan.end_bound; omega⟩ rfl
  rw [← hScan.mask_eq] at hcurrent hflip
  have ⟨hbefore, hafter⟩ := hScan.rows q hq hqt
  have hBefore := hcurrent ▸ hbefore
  have hAfter := hafter.trans_eq hflip
  by_contra! hsmall
  have hSum : (n : ℚ) - 2 < cost j l own z + cost j l (!own) z := by
    cases own <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using hbudget j l z
  change cost j l own z < 78 at hsmall
  by_cases hbit : g (a + q) = own
  · have h := (hTables.diameter j own (g (a + q - 1)) (!(g (a + q + 1))) l z).1
    change threshold q < cost j (g (a + q - 1)) (g (a + q)) (!(g (a + q + 1))) at hAfter
    rw [hbit] at hAfter
    linarith only [h, hsmall, hAfter, hlow]
  · have hbit' : g (a + q) = !own := by cases own <;> cases h : g (a + q) <;> simp_all
    have h := (hTables.diameter j (!own) l z (g (a + q - 1)) (g (a + q + 1))).1
    change cost j (g (a + q - 1)) (g (a + q)) (g (a + q + 1)) ≤ threshold q at hBefore
    rw [hbit'] at hBefore
    linarith only [h, hsmall, hSum, hBefore, hhigh]

end BurnsideX.Certification
