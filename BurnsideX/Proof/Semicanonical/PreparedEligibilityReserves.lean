module

public import BurnsideX.Proof.Semicanonical.OrdinaryScanBand
public import BurnsideX.Proof.Semicanonical.ProcessedMeasureRows

/-! # All-corner reserves for the complementary side of a prepared mark -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section Tables

variable {m n J : ℕ} {lengths : Fin J → ℕ}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)

include hTables in
/-- A cap at one corner controls every corner of the opposite orientation.
Use the same-corner complement budget and then the coupled reserve. -/
theorem rank_certification_opposite_rows_gt_of_prepared_cap
    (j : Fin J) (l own q : Bool) (k : ℕ) (cap : ℚ)
    (hCap : cost j l own q ≤ cap) (hBudget : cap + ((k : ℚ) + 61) ≤ (n : ℚ) - 30) :
    ∀ l' q', (k : ℚ) < cost j l' (!own) q' := by
  have hPair : (n : ℚ) - 30 < cost j l own q + cost j l (!own) q := by
    cases own
    · exact (hTables.complement_budget j l q).1
    · simpa only [Bool.not_true, add_comm] using (hTables.complement_budget j l q).1
  have hUpper : (n : ℚ) - 30 < cap + cost j l (!own) q :=
    hPair.trans_le (add_le_add_left hCap _)
  have hSeed : (k : ℚ) + 61 < cost j l (!own) q :=
    lt_of_add_lt_add_left (hBudget.trans_lt hUpper)
  intro l' q'
  exact hTables.coupled_reserve j (!own) l q l' q' k hSeed.le

include hTables in
/-- The affine source cap form includes the prepared complementary reserves
at 516 and the full product eligibility bound at 522. -/
theorem rank_certification_opposite_rows_gt_of_half_add
    (j : Fin J) (l own q : Bool) (cap k : ℕ)
    (hn : 2 * (cap + (k + 61) + 30) ≤ n)
    (hCap : cost j l own q ≤ (n : ℚ) / 2 + cap) :
    ∀ l' q', (k : ℚ) < cost j l' (!own) q' := by
  have hHalf : ((cap + (k + 61) + 30 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    rw [mul_comm, ← (Nat.cast_ofNat (R := ℚ) (n := 2)), ← Nat.cast_mul]
    exact Nat.cast_le.mpr hn
  apply rank_certification_opposite_rows_gt_of_prepared_cap hTables j l own q k _ hCap
  apply (le_sub_iff_add_le).mpr
  calc
    _ = (n : ℚ) / 2 + ((cap + (k + 61) + 30 : ℕ) : ℚ) := by
      simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc]
    _ ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := add_le_add_right hHalf _
    _ = n := add_halves _

include hTables in
theorem rank_complementary_rows_gt_seventyeight_of_prepared_baseline_517
    (hn : 516 ≤ n) (j : Fin J) (hCap : cost j false false false ≤ (n : ℚ) / 2 + 89)
    (l q : Bool) : 78 < cost j l true q :=
  rank_certification_opposite_rows_gt_of_half_add hTables j false false false 89 78 hn hCap l q

include hTables in
theorem rank_complementary_rows_gt_seventyfive_of_product_baseline_517
    (hn : 516 ≤ n) (j : Fin J) (hCap : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (l q : Bool) : 75 < cost j l true q :=
  rank_certification_opposite_rows_gt_of_half_add hTables j false false false 92 75 hn hCap l q

include hTables in
/-- A full prepared product cap leaves every opposite corner eligible. -/
theorem rank_prepared_opposite_rows_ge_seventyeight
    (hn : 522 ≤ n) (j : Fin J) (l own q : Bool)
    (hCap : cost j l own q ≤ (n : ℚ) / 2 + 92) (l' q' : Bool) :
    78 ≤ cost j l' (!own) q' :=
  (rank_certification_opposite_rows_gt_of_half_add hTables j l own q 92 78 hn hCap l' q').le

include hTables in
theorem rank_complementary_rows_gt_seventyeight_of_prepared_baseline
    (hn : 522 ≤ n) (j : Fin J) (hCap : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (l q : Bool) : 78 < cost j l true q :=
  rank_certification_opposite_rows_gt_of_half_add hTables j false false false 92 78 hn hCap l q

include hTables in
/-- The prepared cap may be supplied directly on an actual signed body. -/
theorem rank_prepared_actual_mask_opposite_rows_ge_seventyeight
    (hn : 522 ≤ n) (base : Finset (Fin J)) (j : Fin J) (own : Bool)
    (hOwn : j ∈ base ↔ own = true)
    (hPrepared : ((signedOcc base j).2.1.length : ℚ) / lengths j ≤ (n : ℚ) / 2 + 92) :
    ∀ l' q', 78 ≤ cost j l' (!own) q' := by
  obtain ⟨l, q, hRow⟩ := hTables.exists_row_at_corner base j
  have hBit : (if j ∈ base then true else false) = own := by
    by_cases h : j ∈ base
    · rw [ite_eq_left h, hOwn.mp h]
    · rw [ite_eq_right h]
      cases own
      · rfl
      · exact (h (hOwn.mpr rfl)).elim
  rw [hBit] at hRow
  exact rank_prepared_opposite_rows_ge_seventyeight hTables hn j l own q (hRow ▸ hPrepared)

include hTables in
theorem rank_prepared_reverse_base_false_rows_ge_seventyeight_523
    (hn : 522 ≤ n) (base : Finset (Fin J)) (j : Fin J) (hj : j ∈ base)
    (hPrepared : ((signedOcc base j).2.1.length : ℚ) / lengths j ≤ (n : ℚ) / 2 + 92) :
    ∀ l q, 78 ≤ cost j l false q :=
  rank_prepared_actual_mask_opposite_rows_ge_seventyeight hTables hn base j true
    ⟨fun _ => rfl, fun _ => hj⟩ hPrepared

include hTables in
/-- At any prepared corner, the all-corner reserve is a literal word-length bound. -/
theorem rank_prepared_processed_length_gt
    (cap k : ℕ) (hn : 2 * (cap + (k + 61) + 30) ≤ n)
    (j : Fin J) (hCap : cost j false false false ≤ (n : ℚ) / 2 + cap)
    (base : Finset (Fin J)) (hj : j ∈ base) :
    k * lengths j < (signedOcc base j).2.1.length := by
  obtain ⟨l, q, hRow⟩ := hTables.exists_row_at_corner base j
  have hShort := rank_certification_opposite_rows_gt_of_half_add hTables j
    false false false cap k hn hCap l q
  simp only [hj, ite_true] at hRow
  simp only [Bool.not_false, ← hRow] at hShort
  have hLength := (lt_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp hShort
  apply (Nat.cast_lt (α := ℚ)).mp
  simpa only [Nat.cast_mul] using hLength

include hTables in
theorem prepared_processed_length_gt_seventy_five
    (hn : 516 ≤ n) (j : Fin J) (hCap : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (base : Finset (Fin J)) (hj : j ∈ base) :
    75 * lengths j < (signedOcc base j).2.1.length :=
  rank_prepared_processed_length_gt hTables 92 75 hn j hCap base hj

include hTables in
/-- At the full product cap, every processed label remains eligible.
With cap 89 the same reserve works from 516. -/
theorem rank_processed_sides_eligible_of_prepared_baseline
    (cap : ℕ) (hn : 2 * (cap + (78 + 61) + 30) ≤ n)
    (hCap : ∀ j, cost j false false false ≤ (n : ℚ) / 2 + cap)
    (base : Finset (Fin J)) :
    ∀ j ∈ base, 78 * lengths j ≤ (signedOcc base j).2.1.length :=
  fun j hj => (rank_prepared_processed_length_gt hTables cap 78 hn j (hCap j) base hj).le

end Tables

/-- The formerly used 117/2 low offset is an instance of the ordinary band. -/
theorem rank_certification_marginal_threshold_band_517 {n : ℕ} (hn : 517 ≤ n) (bit : Bool) :
    140 ≤ (n : ℚ) / 2 + (117 / 2 : ℚ) + (if bit then 31 else 0) ∧
      (n : ℚ) / 2 + (117 / 2 : ℚ) + (if bit then 31 else 0) ≤ (n : ℚ) - 169 := by
  have hDiff : (517 : ℚ) - 400 = 117 :=
    sub_eq_iff_eq_add.mpr (Nat.cast_add (R := ℚ) 117 400)
  have hLow := rank_ordinary_scan_low_for_cutoff (cutoff := 517) (Nat.le_add_right 492 25) hn
  simpa only [Nat.cast_ofNat, hDiff] using ((rank_ordinary_scan_band hLow.1 hLow.2).2 bit).2

end BurnsideX.Proof
