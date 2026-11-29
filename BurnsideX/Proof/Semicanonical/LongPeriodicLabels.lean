module

public import BurnsideX.Proof.Rank.StageRunSchemas
public import Mathlib.Order.SuccPred.Fin

/-!
# Overlapping periodic translates in an actual certification family

Only the literal separation and ordering fields of the actual family are
used. The family may be supplied through any `StageRaw.Input`; no existence
of a new-rank family, winner, or canonical representative is asserted here.
The existing schema still has its existing numerical fields. The proof is
independent of those numbers and requires only a nonempty separating marker.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

/-- The long-phase branch of a fourteen-copy window has a body at least
one full ambient period long. Equality is retained, since touching marks
also have to be consecutive in an actual family. -/
theorem body_ge_period_of_long_phase (period phase body : ℕ)
    (hPhase : phase ≤ period) (hLong : 2 * period ≤ phase + body) :
    period ≤ body := by
  apply Nat.le_of_not_gt
  intro hShort
  have hUpper : phase + body < 2 * period := by
    calc
      phase + body ≤ period + body := Nat.add_le_add_right hPhase body
      _ < period + period := Nat.add_lt_add_left hShort period
      _ = 2 * period := (Nat.two_mul period).symm
  exact (Nat.not_lt_of_ge hLong) hUpper

section ActualFamily

variable {m n r N : ℕ} [ctx : StageRaw.Input n r]
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hRootNonempty : ∀ a : FreeGroup (Fin m),
      a ^ n ∈ ctx.relators m → a.toWord ≠ [])

include hFamily hRootNonempty in
/-- Two actual original marks that overlap or touch are consecutive.
A non-neighbor pair would have a literal gap containing a nonempty current
marker, which is incompatible even with equality of the two endpoints. -/
theorem original_labels_consecutive_of_touching
    (i j : Fin N) (hij : i < j)
    (hTouch : (familyOcc ∅ j).1.length ≤
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length) : i ⋖ j := by
  classical
  by_contra hNotCover
  have hNotEdge : ¬E i j := by
    intro hEdge
    rcases (hFamily.graph i j).mp hEdge with hForward | hBackward
    · exact hNotCover hForward
    · exact (not_lt_of_ge hij.le) hBackward.lt
  have hi : i ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_empty j⟩
  obtain ⟨_, _, gap, a, ha, hStart, _, hMarker⟩ :=
    (hFamily.stage ∅).separated i hi j hj hij hNotEdge
  have hPeriod : 0 < a.toWord.length := List.length_pos_iff.mpr (hRootNonempty a ha)
  have hMarkerPositive : 0 < (List.replicate 15 a.toWord).flatten.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_pos (Nat.succ_pos 14) hPeriod
  have hGapPositive : 0 < gap.length := hMarkerPositive.trans_le hMarker.length_le
  have hGapLength := congrArg List.length hStart
  simp only [List.length_append] at hGapLength
  have hAfter : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      (familyOcc ∅ j).1.length := by
    rw [hGapLength]
    exact Nat.lt_add_of_pos_right hGapPositive
  exact (Nat.not_lt_of_ge hTouch) hAfter

include hFamily hRootNonempty in
/-- An actual translate by one ambient period is the next family label if
the original mark has at least that period's length. -/
theorem original_labels_consecutive_of_long_translate
    (i j : Fin N) (period : ℕ) (hPeriod : 0 < period)
    (hStart : (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + period)
    (hBody : period ≤ (familyOcc ∅ i).2.1.length) : i ⋖ j := by
  have hij : i < j := hFamily.ordered.lt_iff_lt.mp (by
    rw [hStart]
    exact Nat.lt_add_of_pos_right hPeriod)
  apply original_labels_consecutive_of_touching hFamily hRootNonempty i j hij
  rw [hStart]
  exact Nat.add_le_add_left hBody _

include hFamily hRootNonempty in
/-- Apply the actual-family adjacency theorem directly to the long-phase
alternative used by `FourteenPeriodWindow`. -/
theorem original_labels_consecutive_of_long_phase
    (i j : Fin N) (period phase : ℕ) (hPeriod : 0 < period)
    (hPhase : phase ≤ period)
    (hStart : (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + period)
    (hLong : 2 * period ≤ phase + (familyOcc ∅ i).2.1.length) : i ⋖ j :=
  original_labels_consecutive_of_long_translate hFamily hRootNonempty i j period hPeriod
    hStart (body_ge_period_of_long_phase period phase _ hPhase hLong)

include hFamily hRootNonempty in
/-- Every adjacent pair in a finite string of overlapping physical
translates is adjacent in the actual complete family. No intervening label
is suppressed by reindexing the translated occurrences. -/
theorem translated_long_labels_are_consecutive
    (K : ℕ) (labels : Fin (K + 1) → Fin N) (base period : ℕ)
    (hPeriod : 0 < period)
    (hStarts : ∀ k, (familyOcc ∅ (labels k)).1.length = base + k.val * period)
    (hBodies : ∀ k, period ≤ (familyOcc ∅ (labels k)).2.1.length) :
    ∀ k : Fin K, labels k.castSucc ⋖ labels k.succ := by
  intro k
  apply original_labels_consecutive_of_long_translate hFamily hRootNonempty
    (labels k.castSucc) (labels k.succ) period hPeriod
  · rw [hStarts k.castSucc, hStarts k.succ]
    change base + (k.val + 1) * period = base + k.val * period + period
    rw [Nat.succ_mul, Nat.add_assoc]
  · exact hBodies k.castSucc

end ActualFamily


end BurnsideX.Proof
