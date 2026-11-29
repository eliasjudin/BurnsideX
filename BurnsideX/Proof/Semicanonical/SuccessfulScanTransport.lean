module

public import BurnsideX.Proof.Semicanonical.InitialPeriodicScanWords

/-!
# Transport of successful certification scans

Only successful scans appear in the certified-policy alternative. A local
comparison therefore needs a stopping bound for those scans only. The first
three homogeneous rows can supply that bound without placing every possible
unsuccessful terminal inside the common word window.

All constructions below use the supplied stage dictionary. Their proofs use
row realization and actual signed-side turns; no numeric reserve field or
exponent lower bound enters a proof. The existing signed-family record still
contains its legacy geometric bounds, so constructing that record for a new
native stage remains a separate obligation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

namespace SuccessfulScan

theorem transport
    {m n r N M : ℕ} [ctx : StageRaw.Input n r]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hRows : RankCertificationMeasureRows m N lengths occ cost)
    {otherE : Fin M → Fin M → Prop} {otherLengths : Fin M → ℕ}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherCores : Fin M → Bool → List (Fin m × Bool)}
    {otherCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hOther : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherOcc otherRoots otherLeft otherRight otherCores otherCoreRoots)
    (hOtherRows : RankCertificationMeasureRows m M otherLengths otherOcc otherCost)
    (a b t : ℕ) (ha : a + 1 < N) (hb : b + 1 < M) (own : Bool) (threshold : ℕ → ℚ)
    (g : ℕ → Bool) (mask : Finset (Fin N)) (W : FreeGroup (Fin m))
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words occ roots
      a t ha own threshold g mask W)
    (hOldNext : a + t + 1 < N) (hNewNext : b + t + 1 < M)
    (hMatch : ∀ q, (hq : 1 ≤ q) → (hqt : q ≤ t) → ∀ l side right,
      otherCost ⟨b + q, (Nat.add_le_add_left hqt b).trans_lt
        ((Nat.lt_succ_self (b + t)).trans hNewNext)⟩ l side right =
      cost ⟨a + q, (Nat.add_le_add_left hqt a).trans_lt hScan.end_bound⟩ l side right) :
    ∃ g' : ℕ → Bool, ∃ mask' : Finset (Fin M), ∃ W' : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r M otherLengths otherWords otherOcc otherRoots
        b t hb own threshold g' mask' W' ∧
      (∀ q, q ≤ t + 1 → g' (b + q) = g (a + q)) ∧
      ((otherOcc mask' ⟨b + t, (Nat.lt_succ_self (b + t)).trans hNewNext⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + t, (Nat.lt_succ_self (b + t)).trans hNewNext⟩ : ℚ) =
      ((occ mask ⟨a + t, hScan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨a + t, hScan.end_bound⟩ : ℚ) := by
  classical
  have hEnd : b + t < M := (Nat.lt_succ_self (b + t)).trans hNewNext
  have hSource (q : ℕ) (hq : q ≤ t) : a + q < N :=
    (Nat.add_le_add_left hq a).trans_lt hScan.end_bound
  have hTarget (q : ℕ) (hq : q ≤ t) : b + q < M :=
    (Nat.add_le_add_left hq b).trans_lt hEnd
  have hSourceNext (q : ℕ) (hq : q ≤ t) : a + q + 1 < N :=
    (Nat.add_le_add_right (Nat.add_le_add_left hq a) 1).trans_lt hOldNext
  have hTargetNext (q : ℕ) (hq : q ≤ t) : b + q + 1 < M :=
    (Nat.add_le_add_right (Nat.add_le_add_left hq b) 1).trans_lt hNewNext
  let g' : ℕ → Bool := fun p =>
    if b ≤ p ∧ p ≤ b + t then g (a + (p - b)) else false
  let mask' := Finset.univ.filter (fun i : Fin M => g' i.val = true)
  have hcopy (q : ℕ) (_hq : q ≤ t + 1) : g' (b + q) = g (a + q) := by
    by_cases hqt : q ≤ t
    · have hin : b ≤ b + q ∧ b + q ≤ b + t :=
        ⟨Nat.le_add_right b q, Nat.add_le_add_left hqt b⟩
      simp only [g', ite_eq_left hin,
        Nat.add_sub_cancel_left]
    · have hfalse := hScan.after (a + q) (Nat.add_lt_add_left (Nat.lt_of_not_ge hqt) a)
      have houtside : ¬(b ≤ b + q ∧ b + q ≤ b + t) :=
        fun h => hqt (Nat.le_of_add_le_add_left h.2)
      simp only [g', ite_eq_right houtside, hfalse]
  have hbits (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      g' (b + q - 1) = g (a + q - 1) ∧ g' (b + q) = g (a + q) ∧
        g' (b + q + 1) = g (a + q + 1) := by
    refine ⟨?_, hcopy q (hqt.trans (Nat.le_succ t)), ?_⟩
    · simpa only [Nat.add_sub_assoc hq] using
        hcopy (q - 1) ((Nat.sub_le q 1).trans (hqt.trans (Nat.le_succ t)))
    · simpa only [Nat.add_assoc] using hcopy (q + 1) (Nat.add_le_add_right hqt 1)
  have hmeasure (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      ((otherOcc mask' ⟨b + q, hTarget q hqt⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + q, hTarget q hqt⟩ : ℚ) =
      ((occ mask ⟨a + q, hSource q hqt⟩).2.1.length : ℚ) /
          (lengths ⟨a + q, hSource q hqt⟩ : ℚ) := by
    have hnew := InitialScan.measure_of_choice hOtherRows g' ⟨b + q, hTarget q hqt⟩
    have hold := InitialScan.measure_of_choice hRows g ⟨a + q, hSource q hqt⟩
    rw [← hScan.mask_eq] at hold
    rw [hMatch q hq hqt, (hbits q hq hqt).1,
      (hbits q hq hqt).2.1, (hbits q hq hqt).2.2] at hnew
    exact hnew.trans hold.symm
  have hnextMeasure (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      ((otherOcc (if (⟨b + q + 1, hTargetNext q hqt⟩ : Fin M) ∈ mask'
          then mask'.erase ⟨b + q + 1, hTargetNext q hqt⟩
          else insert ⟨b + q + 1, hTargetNext q hqt⟩ mask')
        ⟨b + q, hTarget q hqt⟩).2.1.length : ℚ) /
          (otherLengths ⟨b + q, hTarget q hqt⟩ : ℚ) =
      ((occ (if (⟨a + q + 1, hSourceNext q hqt⟩ : Fin N) ∈ mask
          then mask.erase ⟨a + q + 1, hSourceNext q hqt⟩
          else insert ⟨a + q + 1, hSourceNext q hqt⟩ mask)
        ⟨a + q, hSource q hqt⟩).2.1.length : ℚ) /
          (lengths ⟨a + q, hSource q hqt⟩ : ℚ) := by
    have hnew := InitialScan.measure_after_next_choice_toggle hOtherRows g'
      ⟨b + q, hTarget q hqt⟩ ⟨b + q + 1, hTargetNext q hqt⟩ rfl
    have hold := InitialScan.measure_after_next_choice_toggle hRows g
      ⟨a + q, hSource q hqt⟩ ⟨a + q + 1, hSourceNext q hqt⟩ rfl
    dsimp only at hnew hold
    rw [← hScan.mask_eq] at hold
    rw [hMatch q hq hqt, (hbits q hq hqt).1,
      (hbits q hq hqt).2.1, (hbits q hq hqt).2.2] at hnew
    exact hnew.trans hold.symm
  have hpreviousMeasure :
      ((otherOcc (if (⟨b, (Nat.lt_succ_self b).trans hb⟩ : Fin M) ∈ mask'
          then mask'.erase ⟨b, (Nat.lt_succ_self b).trans hb⟩
          else insert ⟨b, (Nat.lt_succ_self b).trans hb⟩ mask')
        ⟨b + 1, hb⟩).2.1.length : ℚ) / (otherLengths ⟨b + 1, hb⟩ : ℚ) =
      ((occ (if (⟨a, (Nat.lt_succ_self a).trans ha⟩ : Fin N) ∈ mask
          then mask.erase ⟨a, (Nat.lt_succ_self a).trans ha⟩
          else insert ⟨a, (Nat.lt_succ_self a).trans ha⟩ mask)
        ⟨a + 1, ha⟩).2.1.length : ℚ) / (lengths ⟨a + 1, ha⟩ : ℚ) := by
    have hnew := InitialScan.measure_after_previous_choice_toggle hOtherRows g'
      ⟨b, (Nat.lt_succ_self b).trans hb⟩ ⟨b + 1, hb⟩ rfl
    have hold := InitialScan.measure_after_previous_choice_toggle hRows g
      ⟨a, (Nat.lt_succ_self a).trans ha⟩ ⟨a + 1, ha⟩ rfl
    dsimp only at hnew hold
    rw [← hScan.mask_eq] at hold
    have hzero : g' b = g a := by
      simpa only [Nat.add_zero] using hcopy 0 (Nat.zero_le _)
    rw [hMatch 1 le_rfl hScan.end_pos, hzero,
      hcopy 1 (hScan.end_pos.trans (Nat.le_succ t)),
      (hbits 1 le_rfl hScan.end_pos).2.2] at hnew
    exact hnew.trans hold.symm
  have hTargetScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
      otherOcc otherRoots b t hb own threshold g' mask' (otherWords mask') := by
    refine {
      end_pos := hScan.end_pos
      end_bound := hEnd
      first := (hcopy 1 (hScan.end_pos.trans (Nat.le_succ t))).trans hScan.first
      before := ?_
      after := ?_
      mask_eq := rfl
      word_eq := rfl
      canonical := (hOther.side mask' ⟨b + 1, hb⟩).canonical
      ordered := hOther.ordered mask'
      toggle := ?_
      initial := ?_
      rows := ?_
      terminal := ?_ }
    · intro p hp
      exact ite_eq_right (fun h => (Nat.not_le_of_lt hp) h.1)
    · intro p hp
      exact ite_eq_right (fun h => (Nat.not_le_of_lt hp) h.2)
    · intro i
      have hi := hOther.side mask' i
      obtain ⟨K, hFraction⟩ := hi.fractional
      exact ⟨⟨hi.canonical, (otherOcc mask' i).1, (otherOcc mask' i).2.1,
        (otherOcc mask' i).2.2, otherRoots mask' i, K, hi.maximal, hi.relator,
        hFraction, hi.output⟩, hi.output⟩
    · dsimp only
      rw [hmeasure 1 le_rfl hScan.end_pos, hpreviousMeasure]
      refine ⟨hScan.initial.1, ?_⟩
      intro heq
      have hzero := hcopy 0 (Nat.zero_le (t + 1))
      simpa only [Nat.add_zero] using hzero.trans (hScan.initial.2 heq)
    · intro q hq hqt
      dsimp only
      rw [hmeasure q hq hqt.le, hnextMeasure q hq hqt.le]
      exact hScan.rows q hq hqt
    · intro hnext
      dsimp only
      rw [hmeasure t hScan.end_pos le_rfl, hnextMeasure t hScan.end_pos le_rfl]
      exact hScan.terminal hOldNext
  exact ⟨g', mask', otherWords mask', hTargetScan, hcopy,
    hmeasure t hScan.end_pos le_rfl⟩

section Policy

variable {m n r N M : ℕ} [ctx : StageRaw.Input n r]
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherE : Fin M → Fin M → Prop}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots)
    (hRows : RankCertificationMeasureRows m N lengths signedOcc cost)
    (hOtherRows : RankCertificationMeasureRows m M otherLengths otherSignedOcc otherCost)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (otherInteracts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)

include hOtherSigned hRows hOtherRows hPolicy hOtherPolicy in
/-- Two matching successor rows and two matching essential edges suffice
when every successful source scan has length at most two. Unsuccessful
scans are unrestricted. The terminal successor is retained explicitly. -/
theorem right_allowed_of_successful_length_le_two
    (j : Fin N) (j' : Fin M) (hOldWindow : j.val + 3 < N) (hNewWindow : j'.val + 3 < M)
    (hMatch : ∀ q, 1 ≤ q → q ≤ 2 → ∀ hq : j.val + q < N,
      ∀ hq' : j'.val + q < M, ∀ l own z,
      otherCost ⟨j'.val + q, hq'⟩ l own z = cost ⟨j.val + q, hq⟩ l own z)
    (hEdges : ∀ q, q ≤ 1 → ∀ hq : j.val + q < N,
      ∀ hnext : j.val + (q + 1) < N, ∀ hq' : j'.val + q < M,
      ∀ hnext' : j'.val + (q + 1) < M,
      interacts ⟨j.val + q, hq⟩ ⟨j.val + (q + 1), hnext⟩ ↔
        otherInteracts ⟨j'.val + q, hq'⟩ ⟨j'.val + (q + 1), hnext'⟩)
    (own : Bool)
    (hStop : ∀ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∀ hscan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        j.val t ha own (integralScanThreshold n sequence) g mask W,
      ((signedOcc mask ⟨j.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨j.val + t, hscan.end_bound⟩ : ℚ) ≤
        integralScanThreshold n sequence t → t ≤ 2)
    (hAllowed : allowedRight j own) : otherAllowedRight j' own := by
  have h13 : 1 ≤ 3 := (Nat.le_succ 1).trans (Nat.le_succ 2)
  have hOld (q : ℕ) (hq : q ≤ 3) : j.val + q < N :=
    (Nat.add_le_add_left hq j.val).trans_lt hOldWindow
  have hNew (q : ℕ) (hq : q ≤ 3) : j'.val + q < M :=
    (Nat.add_le_add_left hq j'.val).trans_lt hNewWindow
  let next : Fin N := ⟨j.val + 1, hOld 1 h13⟩
  let next' : Fin M := ⟨j'.val + 1, hNew 1 h13⟩
  have hCover : j ⋖ next := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hCover' : j' ⋖ next' := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  rcases (hPolicy.right j own).mp hAllowed with
      hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hScan, hEssential, hLow⟩
  · exact False.elim (hnone next hCover)
  · apply (hOtherPolicy.right j' own).mpr
    refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
    intro k hjk hInteraction
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
    have hk : k = next' := Fin.ext hstep.symm
    have hedge := hEdges 0 (Nat.zero_le 1) j.isLt (hOld 1 h13) j'.isLt (hNew 1 h13)
    have htarget : otherInteracts j' next' := hk ▸ hInteraction
    have hsource : interacts j next := by
      exact hedge.mpr htarget
    exact hno next hCover hsource
  · have ht : t ≤ 2 := hStop ha t g mask W hScan hLow
    have htNext : t + 1 ≤ 3 := Nat.add_le_add_right ht 1
    have hOldNext : j.val + t + 1 < N := by
      rw [Nat.add_assoc]
      exact hOld (t + 1) htNext
    have hNewNext : j'.val + t + 1 < M := by
      rw [Nat.add_assoc]
      exact hNew (t + 1) htNext
    obtain ⟨g', mask', W', hTarget, _hChoices, hTerminal⟩ :=
      transport hRows hOtherSigned hOtherRows j.val j'.val t ha (hNew 1 h13) own
        (integralScanThreshold n sequence) g mask W hScan hOldNext hNewNext
        (fun q hq hqt l side z => hMatch q hq (hqt.trans ht) _ _ l side z)
    apply (hOtherPolicy.right j' own).mpr
    refine Or.inr (Or.inr ⟨hNew 1 h13, t, g', mask', W', hTarget, ?_,
      hTerminal.trans_le hLow⟩)
    intro i k hik hstart hend
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    let q := i.val - j'.val
    have hi : j'.val + q = i.val := Nat.add_sub_of_le hstart
    have hk : j'.val + (q + 1) = k.val := by
      rw [← Nat.add_assoc, hi, hstep]
    have hqt : q + 1 ≤ t := by
      have h := hend
      rw [← hk] at h
      exact Nat.le_of_add_le_add_left h
    have hq : q ≤ 1 := Nat.le_of_succ_le_succ (hqt.trans ht)
    have hq3 : q ≤ 3 := hq.trans h13
    have hnext3 : q + 1 ≤ 3 := (hqt.trans ht).trans (Nat.le_succ 2)
    have hsource : interacts ⟨j.val + q, hOld q hq3⟩
        ⟨j.val + (q + 1), hOld (q + 1) hnext3⟩ :=
      hEssential _ _ (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr
        (Nat.add_assoc j.val q 1))) (Nat.le_add_right j.val q)
        (Nat.add_le_add_left hqt j.val)
    have htarget := (hEdges q hq (hOld q hq3) (hOld (q + 1) hnext3)
      (hNew q hq3) (hNew (q + 1) hnext3)).mp hsource
    have hi' : (⟨j'.val + q, hNew q hq3⟩ : Fin M) = i := Fin.ext hi
    have hk' : (⟨j'.val + (q + 1), hNew (q + 1) hnext3⟩ : Fin M) = k := Fin.ext hk
    simpa only [hi', hk'] using htarget

include hOtherSigned hRows hOtherRows hPolicy hOtherPolicy in
/-- The actual short-policy comparison obtained from the first three
homogeneous source rows. Only two cross-family row equalities are used;
the source terminal bound is proved here from its success certificate. -/
theorem right_allowed_of_initial_three_matching_tables
    (j : Fin N) (j' : Fin M) (hOldWindow : j.val + 4 < N) (hNewWindow : j'.val + 3 < M)
    (hMatch : ∀ q, 1 ≤ q → q ≤ 2 → ∀ hq : j.val + q < N,
      ∀ hq' : j'.val + q < M, ∀ l own z,
      otherCost ⟨j'.val + q, hq'⟩ l own z = cost ⟨j.val + q, hq⟩ l own z)
    (hEdges : ∀ q, q ≤ 1 → ∀ hq : j.val + q < N,
      ∀ hnext : j.val + (q + 1) < N, ∀ hq' : j'.val + q < M,
      ∀ hnext' : j'.val + (q + 1) < M,
      interacts ⟨j.val + q, hq⟩ ⟨j.val + (q + 1), hnext⟩ ↔
        otherInteracts ⟨j'.val + q, hq'⟩ ⟨j'.val + (q + 1), hnext'⟩)
    (low gap : ℚ) (hGap : 0 ≤ gap)
    (hThreshold : ∀ q, integralScanThreshold n sequence q = low + if sequence q then gap else 0)
    (hFirst : sequence 1 = true)
    (hOverlap : ∀ start period, 0 < period → ∃ q, q ≤ period ∧
      sequence (start + q) ≠ sequence (start + period + q))
    (hHomogeneous : ∀ q, 1 ≤ q → q ≤ 3 → ∀ hq : j.val + q < N,
      ∀ hfirst : j.val + 1 < N, ∀ l own z,
      cost ⟨j.val + q, hq⟩ l own z = cost ⟨j.val + 1, hfirst⟩ l own z)
    (hUnique : ∀ hfirst : j.val + 1 < N, ∀ l own z l' own' z',
      low < cost ⟨j.val + 1, hfirst⟩ l own z →
      low < cost ⟨j.val + 1, hfirst⟩ l' own' z' → own = own')
    (hRight : ∀ hfirst : j.val + 1 < N, ∀ l own z,
      cost ⟨j.val + 1, hfirst⟩ l own (!z) ≤
        cost ⟨j.val + 1, hfirst⟩ l own z + gap)
    (own : Bool) (hAllowed : allowedRight j own) : otherAllowedRight j' own := by
  have hOldThree : j.val + 3 < N :=
    (Nat.add_le_add_left (Nat.le_succ 3) j.val).trans_lt hOldWindow
  apply right_allowed_of_successful_length_le_two hOtherSigned hRows hOtherRows
    sequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft otherAllowedRight
    hPolicy hOtherPolicy j j' hOldThree hNewWindow hMatch hEdges own ?_ hAllowed
  intro ha t g mask W hScan hLow
  exact rank_scan_length_le_two_of_initial_matching_tables hRows hScan low gap hGap sequence
    hThreshold hFirst hOverlap hOldWindow
    (fun q hq hq3 hbound l side z => hHomogeneous q hq hq3 hbound ha l side z)
    (hUnique ha) (hRight ha) hLow

include hOtherSigned hRows hOtherRows hPolicy hOtherPolicy in
/-- Three realized matching rows transfer right certification in both
directions. Homogeneity, high-own uniqueness, and the right-toggle bound
need only be proved in the source; the matching rows transport them to the
target. This is the local policy comparison used with five consecutive
overlapping translates in a guarded periodic window. -/
theorem right_allowed_iff_of_three_matching_rows
    {E : Fin N → Fin N → Prop}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (j : Fin N) (j' : Fin M) (hOldWindow : j.val + 4 < N) (hNewWindow : j'.val + 4 < M)
    (hMatch : ∀ q, 1 ≤ q → q ≤ 3 → ∀ hq : j.val + q < N,
      ∀ hq' : j'.val + q < M, ∀ l own z,
      otherCost ⟨j'.val + q, hq'⟩ l own z = cost ⟨j.val + q, hq⟩ l own z)
    (hEdges : ∀ q, q ≤ 1 → ∀ hq : j.val + q < N,
      ∀ hnext : j.val + (q + 1) < N, ∀ hq' : j'.val + q < M,
      ∀ hnext' : j'.val + (q + 1) < M,
      interacts ⟨j.val + q, hq⟩ ⟨j.val + (q + 1), hnext⟩ ↔
        otherInteracts ⟨j'.val + q, hq'⟩ ⟨j'.val + (q + 1), hnext'⟩)
    (low gap : ℚ) (hGap : 0 ≤ gap)
    (hThreshold : ∀ q, integralScanThreshold n sequence q = low + if sequence q then gap else 0)
    (hFirst : sequence 1 = true)
    (hOverlap : ∀ start period, 0 < period → ∃ q, q ≤ period ∧
      sequence (start + q) ≠ sequence (start + period + q))
    (hHomogeneous : ∀ q, 1 ≤ q → q ≤ 3 → ∀ hq : j.val + q < N,
      ∀ hfirst : j.val + 1 < N, ∀ l own z,
      cost ⟨j.val + q, hq⟩ l own z = cost ⟨j.val + 1, hfirst⟩ l own z)
    (hUnique : ∀ hfirst : j.val + 1 < N, ∀ l own z l' own' z',
      low < cost ⟨j.val + 1, hfirst⟩ l own z →
      low < cost ⟨j.val + 1, hfirst⟩ l' own' z' → own = own')
    (hRight : ∀ hfirst : j.val + 1 < N, ∀ l own z,
      cost ⟨j.val + 1, hfirst⟩ l own (!z) ≤
        cost ⟨j.val + 1, hfirst⟩ l own z + gap)
    (own : Bool) : allowedRight j own ↔ otherAllowedRight j' own := by
  have h13 : 1 ≤ 3 := (Nat.le_succ 1).trans (Nat.le_succ 2)
  have hSource (q : ℕ) (hq : q ≤ 3) : j.val + q < N :=
    (Nat.add_le_add_left (hq.trans (Nat.le_succ 3)) j.val).trans_lt hOldWindow
  have hNewThree : j'.val + 3 < M :=
    (Nat.add_le_add_left (Nat.le_succ 3) j'.val).trans_lt hNewWindow
  have hOldThree : j.val + 3 < N := hSource 3 le_rfl
  constructor
  · exact right_allowed_of_initial_three_matching_tables hOtherSigned hRows hOtherRows
      sequence interacts otherInteracts allowedLeft allowedRight otherAllowedLeft otherAllowedRight
      hPolicy hOtherPolicy j j' hOldWindow hNewThree
      (fun q hq hq2 => hMatch q hq (hq2.trans (Nat.le_succ 2))) hEdges
      low gap hGap hThreshold hFirst hOverlap hHomogeneous hUnique hRight own
  · apply right_allowed_of_initial_three_matching_tables hSigned hOtherRows hRows
      sequence otherInteracts interacts otherAllowedLeft otherAllowedRight allowedLeft allowedRight
      hOtherPolicy hPolicy j' j hNewWindow hOldThree
      (fun q hq hq2 hnew hold l side z =>
        (hMatch q hq (hq2.trans (Nat.le_succ 2)) hold hnew l side z).symm)
      (fun q hq hnew hnewNext hold holdNext =>
        (hEdges q hq hold holdNext hnew hnewNext).symm)
      low gap hGap hThreshold hFirst hOverlap ?_ ?_ ?_ own
    · intro q hq hq3 hnew hnewFirst l side z
      rw [hMatch q hq hq3 (hSource q hq3) hnew,
        hMatch 1 le_rfl h13 (hSource 1 h13) hnewFirst]
      exact hHomogeneous q hq hq3 (hSource q hq3) (hSource 1 h13) l side z
    · intro hnewFirst l side z l' side' z' hhigh hhigh'
      rw [hMatch 1 le_rfl h13 (hSource 1 h13) hnewFirst] at hhigh hhigh'
      exact hUnique (hSource 1 h13) l side z l' side' z' hhigh hhigh'
    · intro hnewFirst l side z
      rw [hMatch 1 le_rfl h13 (hSource 1 h13) hnewFirst l side (!z),
        hMatch 1 le_rfl h13 (hSource 1 h13) hnewFirst l side z]
      exact hRight (hSource 1 h13) l side z

include hOtherSigned hRows hOtherRows hPolicy hOtherPolicy in
/-- Prefix comparison with a geometric stopping cut. The stopping premise
is required only for the successful scans that witness right certification.
The finite-family words, turns, terminal tests, and essential edges are
transported explicitly. This also applies when the label period exceeds one. -/
theorem right_allowed_of_matching_prefix_and_successful_stopping_cut
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hMatch : ∀ i : Fin K, i.val + 1 < K → ∀ l own z,
      otherCost (Fin.castLE hKM i) l own z = cost (Fin.castLE hKN i) l own z)
    (hEdges : ∀ i k : Fin K,
      interacts (Fin.castLE hKN i) (Fin.castLE hKN k) ↔
        otherInteracts (Fin.castLE hKM i) (Fin.castLE hKM k))
    (j : Fin K) (hNext : j.val + 1 < K) (own : Bool)
    (hStop : ∀ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∀ hscan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        j.val t ha own (integralScanThreshold n sequence) g mask W,
      ((signedOcc mask ⟨j.val + t, hscan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨j.val + t, hscan.end_bound⟩ : ℚ) ≤
        integralScanThreshold n sequence t → j.val + t + 1 < K)
    (hAllowed : allowedRight (Fin.castLE hKN j) own) :
    otherAllowedRight (Fin.castLE hKM j) own := by
  let next : Fin K := ⟨j.val + 1, hNext⟩
  have hCover : Fin.castLE hKN j ⋖ Fin.castLE hKN next :=
    Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hCover' : Fin.castLE hKM j ⋖ Fin.castLE hKM next :=
    Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  rcases (hPolicy.right (Fin.castLE hKN j) own).mp hAllowed with
      hnone | ⟨hfalse, hno⟩ | ⟨ha, t, g, mask, W, hScan, hEssential, hLow⟩
  · exact False.elim (hnone _ hCover)
  · apply (hOtherPolicy.right (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inl ⟨hfalse, ?_⟩)
    intro k hjk hInteraction
    have hstep := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hjk)
    have hk : k = Fin.castLE hKM next := Fin.ext hstep.symm
    exact hno _ hCover ((hEdges j next).mpr (hk ▸ hInteraction))
  · have hCut : j.val + t + 1 < K := hStop ha t g mask W hScan hLow
    have hOldNext : j.val + t + 1 < N := hCut.trans_le hKN
    have hNewNext : j.val + t + 1 < M := hCut.trans_le hKM
    have hIn (q : ℕ) (hq : q ≤ t) : j.val + q + 1 < K :=
      (Nat.add_le_add_right (Nat.add_le_add_left hq j.val) 1).trans_lt hCut
    obtain ⟨g', mask', W', hTarget, _hChoices, hTerminal⟩ :=
      transport hRows hOtherSigned hOtherRows j.val j.val t ha (hNext.trans_le hKM) own
        (integralScanThreshold n sequence) g mask W hScan hOldNext hNewNext
        (by
          intro q hq hqt l side z
          let k : Fin K := ⟨j.val + q, (Nat.lt_succ_self _).trans (hIn q hqt)⟩
          exact hMatch k (hIn q hqt) l side z)
    apply (hOtherPolicy.right (Fin.castLE hKM j) own).mpr
    refine Or.inr (Or.inr ⟨hNext.trans_le hKM, t, g', mask', W', hTarget, ?_,
      hTerminal.trans_le hLow⟩)
    intro i k hik hstart hend
    have hk : k.val < K := hend.trans_lt ((Nat.lt_succ_self _).trans hCut)
    have hikNat : i.val < k.val := hik.lt
    have hi : i.val < K := hikNat.trans hk
    let iK : Fin K := ⟨i.val, hi⟩
    let kK : Fin K := ⟨k.val, hk⟩
    have hstep : i.val + 1 = k.val :=
      Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hik)
    have hsource : interacts (Fin.castLE hKN iK) (Fin.castLE hKN kK) :=
      hEssential _ _ (Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr hstep)) hstart hend
    exact (hEdges iK kK).mp hsource

end Policy

end SuccessfulScan

end BurnsideX.Proof
