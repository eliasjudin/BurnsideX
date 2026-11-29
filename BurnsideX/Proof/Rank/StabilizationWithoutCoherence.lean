module

public import BurnsideX.Proof.Rank.NestingRelators
public import ART.FiniteStages

/-! # Stabilization from one future-free output middle

The finite-rank argument uses no comparison of triangles at different ranks.
The canonical maps, sets, and relators are explicit data.  The conclusion is
proved from their ordinary compatibility, immediate-canonicality, and output
localization laws; eventual stabilization is never an input.

The elementary word estimate below uses one extra period to align a fractional
factor with the original root.  It consequently needs the immediate threshold
to be at least `τ + 2`, and requires no rotation-closure assumption on arbitrary
relator data.  For native nesting fourteen this is the harmless threshold 16.
-/

@[expose] public section

namespace BurnsideX.Proof.RankStabilization

open ART

/-- Literal exclusion of powers whose relators have not appeared by rank `r`. -/
def FutureFree {m : ℕ} (τ n : ℕ) (R : ℕ → Set (FreeGroup (Fin m)))
    (r : ℕ) (W : List (Fin m × Bool)) : Prop :=
  ∀ a : FreeGroup (Fin m), IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ r, R i) → ¬(List.replicate τ a.toWord).flatten <:+: W

/-- The integral form of the actual bound on every marked fractional power. -/
def FractionalBound {m : ℕ} (n : ℕ) (R : Set (FreeGroup (Fin m)))
    (q : ℕ) (W : List (Fin m × Bool)) : Prop :=
  ∀ a : FreeGroup (Fin m), IsPrimitive a →
    FreeGroup.IsCyclicallyReduced a.toWord → a ^ n ∈ R →
    ∀ K : ℕ, ∀ u : List (Fin m × Bool),
      u <:+: (List.replicate K a.toWord).flatten → u <:+: W →
        u.length ≤ q * a.toWord.length

/-- Bounds for the two pieces add even when the fractional occurrence crosses
their seam.  Every fragment retains its original period witness. -/
theorem fractional_length_le_append {α : Type*} (a X Y : List α)
    (K p q : ℕ)
    (hX : ∀ v : List α, v <:+: (List.replicate K a).flatten → v <:+: X → v.length ≤ p)
    (hY : ∀ v : List α, v <:+: (List.replicate K a).flatten → v <:+: Y → v.length ≤ q)
    (u : List α) (hperiod : u <:+: (List.replicate K a).flatten)
    (hword : u <:+: X ++ Y) : u.length ≤ p + q := by
  rcases List.infix_append_iff.mp hword with hleft | hright | hcross
  · exact (hX u hperiod hleft).trans (Nat.le_add_right p q)
  · exact (hY u hperiod hright).trans (Nat.le_add_left q p)
  · obtain ⟨v, w, hsplit, hv, hw⟩ := hcross
    rw [hsplit] at hperiod ⊢
    rw [List.length_append]
    exact Nat.add_le_add
      (hX v (List.infix_append_left.trans hperiod) hv.isInfix)
      (hY w (List.infix_append_right.trans hperiod) hw.isInfix)

/-- A future-free middle and exterior caps shorter than the root give the
`τ + 2` fractional bound without any cyclic-rotation closure hypothesis. -/
theorem fractional_length_lt_of_free_middle {α : Type*}
    (τ K : ℕ) (a L D R u : List α)
    (hfree : ¬(List.replicate τ a).flatten <:+: D)
    (hcaps : L.length + R.length < a.length)
    (hperiod : u <:+: (List.replicate K a).flatten)
    (hword : u <:+: L ++ D ++ R) : u.length < (τ + 2) * a.length := by
  have hD (v : List α) (hvperiod : v <:+: (List.replicate K a).flatten)
      (hvD : v <:+: D) : v.length ≤ (τ + 1) * a.length := by
    apply (Nat.lt_of_not_ge _).le
    intro hlong
    exact hfree ((replicate_infix_of_long_factor a τ K v hvperiod hlong).trans hvD)
  have hLD (v : List α) (hvperiod : v <:+: (List.replicate K a).flatten)
      (hvLD : v <:+: L ++ D) : v.length ≤ L.length + (τ + 1) * a.length :=
    fractional_length_le_append a L D K L.length ((τ + 1) * a.length)
      (fun _ _ h => h.length_le) hD v hvperiod hvLD
  have htotal := fractional_length_le_append a (L ++ D) R K
    (L.length + (τ + 1) * a.length) R.length hLD
      (fun _ _ h => h.length_le) u hperiod hword
  calc
    u.length ≤ L.length + (τ + 1) * a.length + R.length := htotal
    _ = (τ + 1) * a.length + (L.length + R.length) := by
      rw [Nat.add_comm L.length, Nat.add_assoc]
    _ < (τ + 1) * a.length + a.length := Nat.add_lt_add_left hcaps _
    _ = (τ + 2) * a.length := (Nat.succ_mul (τ + 1) a.length).symm

/-- Finitely many possible short roots are exhausted at a finite rank.  This
uses only the finite alphabet and pairwise disjoint relator sets. -/
theorem exists_rank_above_short_roots {m n : ℕ}
    (R : ℕ → Set (FreeGroup (Fin m)))
    (hdisjoint : ∀ i j, i < j → Disjoint (R i) (R j)) (M : ℕ) :
    ∃ r, ∀ s, r ≤ s → ∀ a : FreeGroup (Fin m), a ^ n ∈ R s → M < a.toWord.length := by
  let S : Set (FreeGroup (Fin m)) :=
    {a | a.toWord.length ≤ M ∧ ∃ s, a ^ n ∈ R s}
  have hfinite : S.Finite := (finite_freeGroup_length_le M).subset (fun _ ha => ha.1)
  obtain ⟨r, hr⟩ := exists_uniform_rank_bound hfinite
    (fun a s => a ^ n ∈ R s) (fun _ ha => ha.2)
  refine ⟨r, ?_⟩
  intro s hrs a ha
  apply Nat.lt_of_not_ge
  intro hshort
  obtain ⟨i, hir, hai⟩ := hr a ⟨hshort, s, ha⟩
  exact Set.disjoint_left.mp (hdisjoint i s (hir.trans_le hrs)) hai ha

/-- Finite support for the already constructed native relator recursion.  No
canonical-map, gluing, winner, or rank-realization law is a premise. -/
theorem native_relators_eventually_have_long_roots {m τ n : ℕ} (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (M : ℕ) :
    ∃ r, ∀ s, r ≤ s → ∀ a : FreeGroup (Fin m),
      a ^ n ∈ Nesting.relators τ n canonical s → M < a.toWord.length :=
  exists_rank_above_short_roots (Nesting.relators τ n canonical)
    (fun _ _ h => Nesting.relators_disjoint_of_lt hn canonical h) M

/-- A free output middle obtained at rank `r` controls every later rank once
the later roots are longer than its two retained caps. -/
theorem future_free_middle_fractionalBound {m τ n q r s : ℕ}
    (R : ℕ → Set (FreeGroup (Fin m)))
    (hdisjoint : ∀ i j, i < j → Disjoint (R i) (R j))
    (hrs : r < s) (hq : τ + 2 ≤ q)
    (L D F : List (Fin m × Bool)) (hfree : FutureFree τ n R r D)
    (hlong : ∀ a : FreeGroup (Fin m), a ^ n ∈ R s → L.length + F.length < a.toWord.length) :
    FractionalBound n (R s) q (L ++ D ++ F) := by
  intro a ha _ hrel K u hperiod hword
  have hnot : a ^ n ∉ (⋃ i ≤ r, R i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
    exact Set.disjoint_left.mp (hdisjoint i s (hir.trans_lt hrs)) hai hrel
  exact (fractional_length_lt_of_free_middle τ K a.toWord L D F u
    (hfree a ha hnot) (hlong a hrel) hperiod hword).le.trans
      (Nat.mul_le_mul_right a.toWord.length hq)

/-- Short literal words satisfy the fractional bound for every relator set. -/
theorem fractionalBound_of_length_le {m n q : ℕ}
    (R : Set (FreeGroup (Fin m))) (W : List (Fin m × Bool)) (hshort : W.length ≤ q) :
    FractionalBound n R q W := by
  intro a ha _ _ _ u _ hu
  have hpos : 1 ≤ a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  calc
    u.length ≤ W.length := hu.length_le
    _ ≤ q := hshort
    _ = q * 1 := (Nat.mul_one q).symm
    _ ≤ q * a.toWord.length := Nat.mul_le_mul_left q hpos

/-- The immediate-canonicality law makes every sufficiently short word
canonical at every rank, directly from the rank-zero language. -/
theorem canonical_all_ranks_of_length_le {m n q : ℕ}
    (R : ℕ → Set (FreeGroup (Fin m))) (C : ℕ → Set (FreeGroup (Fin m)))
    (hzero : C 0 = Set.univ)
    (himmediate : ∀ r W, W ∈ C r → FractionalBound n (R (r + 1)) q W.toWord → W ∈ C (r + 1))
    (W : FreeGroup (Fin m)) (hshort : W.toWord.length ≤ q) : ∀ r, W ∈ C r := by
  intro r
  induction r with
  | zero => rw [hzero]; exact Set.mem_univ W
  | succ r ih => exact himmediate r W ih (fractionalBound_of_length_le _ _ hshort)

/-- The product of two words canonical at every rank stabilizes after choosing
one localized output.  No input-side freeness or coherence between ranks is used. -/
theorem stabilizes_persistent_product {m τ n q : ℕ}
    (R : ℕ → Set (FreeGroup (Fin m))) (C : ℕ → Set (FreeGroup (Fin m)))
    (normal : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m))
    (hdisjoint : ∀ i j, i < j → Disjoint (R i) (R j)) (hq : τ + 2 ≤ q)
    (hmem : ∀ r W, normal r W ∈ C r)
    (hfixed : ∀ r W, W ∈ C r → normal r W = W)
    (hcomp : ∀ i j, i ≤ j → ∀ W, normal j (normal i W) = normal j W)
    (himmediate : ∀ r W, W ∈ C r → FractionalBound n (R (r + 1)) q W.toWord → W ∈ C (r + 1))
    (hlocal : ∀ r A B, A ∈ C r → B ∈ C r →
      ∃ L D F : List (Fin m × Bool),
        (normal r (A * B)).toWord = L ++ D ++ F ∧
        L.length + F.length ≤ A.toWord.length + B.toWord.length ∧ FutureFree τ n R r D)
    (A B : FreeGroup (Fin m)) (hA : ∀ r, A ∈ C r) (hB : ∀ r, B ∈ C r) :
    ∃ r, ∀ s, r ≤ s → normal s (A * B) = normal r (A * B) := by
  obtain ⟨r, hr⟩ := exists_rank_above_short_roots (n := n) R hdisjoint
    (A.toWord.length + B.toWord.length)
  obtain ⟨L, D, F, hword, hcaps, hfree⟩ := hlocal r A B (hA r) (hB r)
  have hkeep : ∀ s, r ≤ s → normal r (A * B) ∈ C s := by
    intro s hrs
    induction s, hrs using Nat.le_induction with
    | base => exact hmem r (A * B)
    | succ s hrs ih =>
      apply himmediate s (normal r (A * B)) ih
      rw [hword]
      exact future_free_middle_fractionalBound R hdisjoint
        (hrs.trans_lt (Nat.lt_succ_self s)) hq L D F hfree
        (fun a ha => hcaps.trans_lt (hr (s + 1) (hrs.trans (Nat.le_succ s)) a ha))
  refine ⟨r, ?_⟩
  intro s hrs
  exact (hcomp r s hrs (A * B)).symm.trans (hfixed s _ (hkeep s hrs))

/-- A stable value belongs to every rank, using image membership and nestedness. -/
theorem persistent_of_stable {m : ℕ}
    (C : ℕ → Set (FreeGroup (Fin m)))
    (normal : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m))
    (hnested : Antitone C) (hmem : ∀ r W, normal r W ∈ C r)
    (W : FreeGroup (Fin m)) (r : ℕ)
    (hstable : ∀ s, r ≤ s → normal s W = normal r W) :
    ∀ s, normal r W ∈ C s := by
  intro s
  rcases le_total s r with hsr | hrs
  · exact hnested hsr (hmem r W)
  · rw [← hstable s hrs]
    exact hmem s W

/-- End-to-end stabilization of compatible canonical maps from output-only
localization.  Neither prefix localization, periodic gluing, selected triangles,
nor cross-rank triangle coherence is used by this theorem. -/
theorem canonical_maps_stabilize {m τ n q : ℕ}
    (R : ℕ → Set (FreeGroup (Fin m))) (C : ℕ → Set (FreeGroup (Fin m)))
    (normal : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m))
    (hdisjoint : ∀ i j, i < j → Disjoint (R i) (R j)) (hq : τ + 2 ≤ q)
    (hzero : C 0 = Set.univ) (hnested : Antitone C)
    (hmem : ∀ r W, normal r W ∈ C r)
    (hfixed : ∀ r W, W ∈ C r → normal r W = W)
    (hinv : ∀ r W, normal r W⁻¹ = (normal r W)⁻¹)
    (hcomp : ∀ i j, i ≤ j → ∀ W, normal j (normal i W) = normal j W)
    (hmulcomp : ∀ i j, i ≤ j → ∀ A B,
      normal j (normal i A * normal i B) = normal j (A * B))
    (himmediate : ∀ r W, W ∈ C r → FractionalBound n (R (r + 1)) q W.toWord → W ∈ C (r + 1))
    (hlocal : ∀ r A B, A ∈ C r → B ∈ C r →
      ∃ L D F : List (Fin m × Bool),
        (normal r (A * B)).toWord = L ++ D ++ F ∧
        L.length + F.length ≤ A.toWord.length + B.toWord.length ∧ FutureFree τ n R r D)
    (W : FreeGroup (Fin m)) :
    ∃ r, ∀ s, r ≤ s → normal s W = normal r W := by
  have hshort (Z : FreeGroup (Fin m)) (hZ : Z.toWord.length ≤ q) :
      ∃ r, ∀ s, r ≤ s → normal s Z = normal r Z := by
    have hcan := canonical_all_ranks_of_length_le R C hzero himmediate Z hZ
    exact ⟨0, fun s _ => (hfixed s Z (hcan s)).trans (hfixed 0 Z (hcan 0)).symm⟩
  refine FreeGroup.induction_on W ?_ ?_ ?_ ?_
  · apply hshort 1
    rw [FreeGroup.toWord_one, List.length_nil]
    exact Nat.zero_le q
  · intro a
    apply hshort (FreeGroup.of a)
    rw [FreeGroup.toWord_of, List.length_singleton]
    exact (Nat.le_add_left 1 (τ + 1)).trans hq
  · intro A ih
    obtain ⟨r, hr⟩ := ih
    exact ⟨r, fun s hrs => by rw [hinv, hinv, hr s hrs]⟩
  · intro A B hA hB
    obtain ⟨ra, hra⟩ := hA
    obtain ⟨rb, hrb⟩ := hB
    let r := max ra rb
    have hAat : ∀ s, r ≤ s → normal s A = normal r A := by
      intro s hrs
      exact (hra s ((le_max_left _ _).trans hrs)).trans (hra r (le_max_left _ _)).symm
    have hBat : ∀ s, r ≤ s → normal s B = normal r B := by
      intro s hrs
      exact (hrb s ((le_max_right _ _).trans hrs)).trans (hrb r (le_max_right _ _)).symm
    obtain ⟨t, ht⟩ := stabilizes_persistent_product R C normal hdisjoint hq
      hmem hfixed hcomp himmediate hlocal (normal r A) (normal r B)
        (persistent_of_stable C normal hnested hmem A r hAat)
        (persistent_of_stable C normal hnested hmem B r hBat)
    refine ⟨max r t, ?_⟩
    intro s hs
    calc
      normal s (A * B) = normal s (normal r A * normal r B) :=
        (hmulcomp r s ((le_max_left _ _).trans hs) A B).symm
      _ = normal t (normal r A * normal r B) := ht s ((le_max_right _ _).trans hs)
      _ = normal (max r t) (normal r A * normal r B) :=
        (ht (max r t) (le_max_right _ _)).symm
      _ = normal (max r t) (A * B) := hmulcomp r (max r t) (le_max_left _ _) A B

end BurnsideX.Proof.RankStabilization
