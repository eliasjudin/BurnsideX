module

public import ART.Word.PeriodicOccurrenceTranslation

/-! # Literal fourteen-period windows at the original phase

The occurrence and both adjacent letters are retained.  The long-phase
branch uses eleven complete translates; the short-phase branch uses thirteen.
No rank, winner, or canonical-language law is assumed in this word lemma.
-/

@[expose] public section

namespace BurnsideX.Proof

private theorem mul_sum (p a b : ℕ) : a * p + b * p = (a + b) * p :=
  (Nat.add_mul a b p).symm

private theorem length_repetition {α : Type*} (a : List α) (k : ℕ) :
    (List.replicate k a).flatten.length = k * a.length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id]

/-- The centre moves by one whole period exactly when the right end of the
unshifted occurrence reaches the second period boundary. -/
theorem fourteen_period_phase_placement
    (p phase body : ℕ) (hp : 0 < p) (hPhase : 0 < phase)
    (hPhaseLe : phase ≤ p) (hBody : body < 2 * p) :
    ∃ h : ℕ, (h = 6 ∨ h = 5) ∧ 5 ≤ h ∧ h ≤ 6 ∧
      2 * h * p + phase + body < 14 * p ∧
      6 * p < h * p + phase + body ∧
      h * p + phase + 6 * p < 14 * p := by
  have hPositive : 0 < phase + body := hPhase.trans_le (Nat.le_add_right phase body)
  have hThree : phase + body < 3 * p := by
    calc
      phase + body ≤ p + body := Nat.add_le_add_right hPhaseLe body
      _ < p + 2 * p := Nat.add_lt_add_left hBody p
      _ = 3 * p := (congrArg (fun z => z + 2 * p) (Nat.one_mul p).symm).trans
        (mul_sum p 1 2)
  by_cases hShort : phase + body < 2 * p
  · refine ⟨6, Or.inl rfl, Nat.le_succ 5, Nat.le_refl 6, ?_, ?_, ?_⟩
    · change 12 * p + phase + body < 14 * p
      rw [Nat.add_assoc]
      exact (Nat.add_lt_add_left hShort (12 * p)).trans_eq (mul_sum p 12 2)
    · rw [Nat.add_assoc]
      exact Nat.lt_add_of_pos_right hPositive
    · calc
        6 * p + phase + 6 * p = 12 * p + phase := by
          rw [Nat.add_right_comm, mul_sum]
        _ ≤ 13 * p := by
          exact (Nat.add_le_add_left hPhaseLe (12 * p)).trans_eq
            ((congrArg (fun z => 12 * p + z) (Nat.one_mul p).symm).trans (mul_sum p 12 1))
        _ < 14 * p := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 13) hp
  · have hLong : 2 * p ≤ phase + body := Nat.le_of_not_gt hShort
    refine ⟨5, Or.inr rfl, Nat.le_refl 5, Nat.le_succ 5, ?_, ?_, ?_⟩
    · change 10 * p + phase + body < 14 * p
      rw [Nat.add_assoc]
      exact ((Nat.add_lt_add_left hThree (10 * p)).trans_eq
        (mul_sum p 10 3)).trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 13) hp)
    · calc
        6 * p < 7 * p := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 6) hp
        _ = 5 * p + 2 * p := (mul_sum p 5 2).symm
        _ ≤ 5 * p + (phase + body) := Nat.add_le_add_left hLong (5 * p)
        _ = 5 * p + phase + body := (Nat.add_assoc _ _ _).symm
    · calc
        5 * p + phase + 6 * p = 11 * p + phase := by
          rw [Nat.add_right_comm, mul_sum]
        _ ≤ 12 * p := by
          exact (Nat.add_le_add_left hPhaseLe (11 * p)).trans_eq
            ((congrArg (fun z => 11 * p + z) (Nat.one_mul p).symm).trans (mul_sum p 11 1))
        _ < 14 * p := Nat.mul_lt_mul_of_pos_right
          ((Nat.lt_succ_self 12).trans (Nat.lt_succ_self 13)) hp

/-- Use phases in `(0,p]`: a cut at a period boundary belongs to the
preceding copy.  This convention preserves its actual left neighbour. -/
theorem positive_period_phase {cut p : ℕ} (hCut : 0 < cut) (hp : 0 < p) :
    ∃ q phase : ℕ, 0 < phase ∧ phase ≤ p ∧ cut = q * p + phase := by
  refine ⟨(cut - 1) / p, (cut - 1) % p + 1, Nat.succ_pos _,
    Nat.succ_le_of_lt (Nat.mod_lt _ hp), ?_⟩
  calc
    cut = (cut - 1) + 1 := (Nat.sub_add_cancel hCut).symm
    _ = ((cut - 1) % p + p * ((cut - 1) / p)) + 1 :=
      congrArg (fun k => k + 1) (Nat.mod_add_div (cut - 1) p).symm
    _ = (cut - 1) / p * p + ((cut - 1) % p + 1) := by
      rw [Nat.mul_comm p, Nat.add_comm ((cut - 1) % p), Nat.add_assoc]

/-- A displayed interior occurrence transfers between finite powers at
the same phase, with both of its original adjacent letters unchanged. -/
theorem occurrence_between_powers_with_neighbors {α : Type*}
    (a P u R : List α) (N M target : ℕ)
    (hWord : (List.replicate N a).flatten = P ++ u ++ R)
    (hP : P ≠ []) (hR : R ≠ [])
    (hPhase : P.length % a.length = target % a.length)
    (hTarget : 0 < target) (hFit : target + u.length < M * a.length) :
    ∃ P' R' : List α,
      (List.replicate M a).flatten = P' ++ u ++ R' ∧ P'.length = target ∧
      P.getLast? = P'.getLast? ∧ R.head? = R'.head? := by
  let J := max N M
  let tailN := (List.replicate (J - N) a).flatten
  let tailM := (List.replicate (J - M) a).flatten
  have hNJ : N ≤ J := Nat.le_max_left N M
  have hMJ : M ≤ J := Nat.le_max_right N M
  have hSplitN : (List.replicate J a).flatten =
      (List.replicate N a).flatten ++ tailN := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNJ]
  have hSplitM : (List.replicate J a).flatten =
      (List.replicate M a).flatten ++ tailM := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hMJ]
  have hBigWord : (List.replicate J a).flatten = P ++ u ++ (R ++ tailN) := by
    rw [hSplitN, hWord, List.append_assoc]
  have hTailNonempty : R ++ tailN ≠ [] := by
    intro hz
    exact hR (List.append_eq_nil_iff.mp hz).1
  have hBigFit : target + u.length < (List.replicate J a).flatten.length := by
    rw [length_repetition]
    exact hFit.trans_le (Nat.mul_le_mul_right a.length hMJ)
  obtain ⟨P', Rbig, hBig, hLength, hLast, hHead⟩ :=
    ART.exists_periodic_occurrence_translation_with_neighbors
      (List.replicate J a).flatten P u (R ++ tailN) a.length target
      (ART.hasPeriod_flatten_replicate a J) hBigWord hP hTailNonempty
      hPhase hTarget hBigFit
  have hPrefix : P' ++ u <+: (List.replicate M a).flatten := by
    apply List.prefix_of_prefix_length_le (show P' ++ u <+:
      (List.replicate J a).flatten from ⟨Rbig, hBig.symm⟩)
      (ART.flatten_replicate_prefix a hMJ)
    rw [List.length_append, hLength, length_repetition]
    exact hFit.le
  obtain ⟨R', hSmall⟩ := hPrefix
  have hRight : Rbig = R' ++ tailM := by
    apply List.append_cancel_left (as := P' ++ u)
    calc
      (P' ++ u) ++ Rbig = (List.replicate J a).flatten := hBig.symm
      _ = (List.replicate M a).flatten ++ tailM := hSplitM
      _ = ((P' ++ u) ++ R') ++ tailM := congrArg (fun z => z ++ tailM) hSmall.symm
      _ = (P' ++ u) ++ (R' ++ tailM) := List.append_assoc _ _ _
  have hR' : R' ≠ [] := by
    intro hz
    have h := congrArg List.length hSmall
    rw [hz, List.append_nil, List.length_append, hLength,
      length_repetition] at h
    exact (ne_of_lt hFit) h
  refine ⟨P', R', hSmall.symm, hLength, hLast, ?_⟩
  rw [List.head?_append_of_ne_nil R hR, hRight,
    List.head?_append_of_ne_nil R' hR'] at hHead
  exact hHead

/-- Construct every one of the eleven or thirteen complete same-phase
translates in fourteen copies, preserving the actual source cut and both
neighbouring letters.  The centre has room for a six-period context in both
orientations. -/
theorem exists_fourteen_period_window_with_neighbors {α : Type*}
    (a P u R : List α) (N : ℕ) (ha : a ≠ [])
    (hWord : (List.replicate N a).flatten = P ++ u ++ R)
    (hP : P ≠ []) (hR : R ≠ []) (hBody : u.length < 2 * a.length) :
    ∃ q phase h : ℕ,
      0 < phase ∧ phase ≤ a.length ∧ P.length = q * a.length + phase ∧
      (h = 6 ∨ h = 5) ∧ 5 ≤ h ∧ h ≤ 6 ∧
      6 * a.length < h * a.length + phase + u.length ∧
      h * a.length + phase + 6 * a.length < 14 * a.length ∧
      ∀ k : ℕ, k ≤ 2 * h → ∃ P' R' : List α,
        (List.replicate 14 a).flatten = P' ++ u ++ R' ∧
        P'.length = k * a.length + phase ∧
        P.getLast? = P'.getLast? ∧ R.head? = R'.head? := by
  have hp : 0 < a.length := List.length_pos_iff.mpr ha
  obtain ⟨q, phase, hPhase, hPhaseLe, hCut⟩ :=
    positive_period_phase (List.length_pos_iff.mpr hP) hp
  obtain ⟨h, hCases, hLo, hHi, hFit, hLeft, hRight⟩ :=
    fourteen_period_phase_placement a.length phase u.length hp hPhase hPhaseLe hBody
  refine ⟨q, phase, h, hPhase, hPhaseLe, hCut, hCases, hLo, hHi, hLeft, hRight, ?_⟩
  intro k hk
  apply occurrence_between_powers_with_neighbors a P u R N 14
    (k * a.length + phase) hWord hP hR
  · rw [hCut]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  · exact hPhase.trans_le (Nat.le_add_left phase (k * a.length))
  · exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right a.length hk) phase) u.length).trans_lt hFit

/-- The same phase window is realized on both sides of a comparison.  The
old occurrence has six ambient periods of room at either end; the selected
centre on the fourteen-period side may be at the fifth or sixth translate.
Every returned source translate retains its original neighbours, and the
central source offset is exactly the supplied source cut. -/
theorem exists_paired_fourteen_period_windows {α : Type*}
    (a P u R : List α) (N : ℕ) (ha : a ≠ [])
    (hWord : (List.replicate N a).flatten = P ++ u ++ R)
    (hP : P ≠ []) (hR : R ≠ []) (hBody : u.length < 2 * a.length)
    (hDeepLeft : 6 * a.length < P.length)
    (hDeepRight : P.length + u.length + 6 * a.length < N * a.length) :
    ∃ q phase h : ℕ,
      0 < phase ∧ phase ≤ a.length ∧ P.length = q * a.length + phase ∧
      (h = 6 ∨ h = 5) ∧ h ≤ q ∧
      ((q - h) + h) * a.length + phase = P.length ∧
      ∀ k : ℕ, k ≤ 2 * h →
        (∃ P' R' : List α,
          (List.replicate N a).flatten = P' ++ u ++ R' ∧
          P'.length = ((q - h) + k) * a.length + phase ∧
          P.getLast? = P'.getLast? ∧ R.head? = R'.head?) ∧
        (∃ P' R' : List α,
          (List.replicate 14 a).flatten = P' ++ u ++ R' ∧
          P'.length = k * a.length + phase ∧
          P.getLast? = P'.getLast? ∧ R.head? = R'.head?) := by
  obtain ⟨q, phase, h, hPhase, hPhaseLe, hCut, hCases,
    _hLo, hHi, _hLeft, _hRight, hAt⟩ :=
    exists_fourteen_period_window_with_neighbors a P u R N ha hWord hP hR hBody
  have hSix : 6 ≤ q := by
    apply Nat.le_of_not_gt
    intro hq
    have hEnd : P.length ≤ 6 * a.length := by
      calc
        P.length = q * a.length + phase := hCut
        _ ≤ q * a.length + a.length := Nat.add_le_add_left hPhaseLe _
        _ = (q + 1) * a.length := (Nat.succ_mul q a.length).symm
        _ ≤ 6 * a.length := Nat.mul_le_mul_right a.length (Nat.succ_le_of_lt hq)
    exact (not_lt_of_ge hEnd) hDeepLeft
  have hhq : h ≤ q := hHi.trans hSix
  refine ⟨q, phase, h, hPhase, hPhaseLe, hCut, hCases, hhq, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hhq]
    exact hCut.symm
  · intro k hk
    refine ⟨?_, hAt k hk⟩
    apply occurrence_between_powers_with_neighbors a P u R N N
      (((q - h) + k) * a.length + phase) hWord hP hR
    · rw [hCut]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
        Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    · exact hPhase.trans_le (Nat.le_add_left phase (((q - h) + k) * a.length))
    · have hIndex : (q - h) + k ≤ q + h := by
        calc
          (q - h) + k ≤ (q - h) + 2 * h := Nat.add_le_add_left hk _
          _ = q + h := by rw [Nat.two_mul, ← Nat.add_assoc, Nat.sub_add_cancel hhq]
      calc
        ((q - h) + k) * a.length + phase + u.length ≤
            (q + h) * a.length + phase + u.length :=
          Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul_right a.length hIndex) phase) u.length
        _ = P.length + u.length + h * a.length := by
          rw [hCut, Nat.add_mul, Nat.add_right_comm (q * a.length) (h * a.length),
            Nat.add_right_comm (q * a.length + phase) (h * a.length)]
        _ ≤ P.length + u.length + 6 * a.length :=
          Nat.add_le_add_left (Nat.mul_le_mul_right a.length hHi) _
        _ < N * a.length := hDeepRight

end BurnsideX.Proof
