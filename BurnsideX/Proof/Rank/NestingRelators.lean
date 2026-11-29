module

public import BurnsideX.Proof.Rank.NestingParameter
public import Mathlib.Order.Lattice.Nat

/-!
# The rank recursion for the nesting parameter

The canonical sets are explicit inputs. The relator sets and histories below
are actual recursively defined sets, with the rank-two exception retained.
No theorem asserting that those canonical sets satisfy the rank invariants
is assumed by the construction. The nesting theorem names the precise
preceding-rank extension law it uses.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

structure RelatorData (m : ℕ) where
  relators : Set (FreeGroup (Fin m))
  history : Set (FreeGroup (Fin m))

def RelatorData.extend {m : ℕ} (previous : RelatorData m)
    (current : Set (FreeGroup (Fin m))) : RelatorData m :=
  ⟨current, previous.history ∪ current⟩

def relatorStage {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) : ℕ → RelatorData m :=
  Nat.rec ⟨{1}, {1}⟩ (fun r previous =>
    match r with
    | 0 => previous.extend (OneRelators n)
    | 1 => previous.extend (SecondRelators τ n (canonical 1))
    | k + 2 => previous.extend (NextRelators τ n (canonical (k + 2)) previous.history))

def relators {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) : Set (FreeGroup (Fin m)) :=
  (relatorStage τ n canonical r).relators

def history {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) : Set (FreeGroup (Fin m)) :=
  (relatorStage τ n canonical r).history

theorem relators_zero {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) : relators τ n canonical 0 = {1} := rfl

theorem relators_one {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) :
    relators τ n canonical 1 = OneRelators n := rfl

theorem relators_two {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) :
    relators τ n canonical 2 = SecondRelators τ n (canonical 1) := rfl

theorem relators_three_add {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) :
    relators τ n canonical (r + 3) =
      NextRelators τ n (canonical (r + 2)) (history τ n canonical (r + 2)) := rfl

theorem history_one {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) :
    history τ n canonical 1 = OneHistory n := rfl

theorem history_succ {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) :
    history τ n canonical (r + 1) =
      history τ n canonical r ∪ relators τ n canonical (r + 1) := by
  cases r with
  | zero => rfl
  | succ r =>
    cases r with
    | zero => rfl
    | succ r => rfl

theorem history_eq {m : ℕ} (τ n : ℕ)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) :
    history τ n canonical r = ⋃ i ≤ r, relators τ n canonical i := by
  induction r with
  | zero =>
    apply Set.ext
    intro w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨le_rfl, hw⟩⟩
    · intro hw
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
      obtain ⟨hi, hwi⟩ := Set.mem_iUnion.mp hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact hwi
  | succ r ih => rw [history_succ, ih, Set.biUnion_le_succ]

theorem relators_succ_disjoint_history {m τ n : ℕ} (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ) :
    Disjoint (history τ n canonical r) (relators τ n canonical (r + 1)) := by
  cases r with
  | zero =>
    apply Set.disjoint_left.mpr
    intro w hzero hone
    obtain ⟨a, ha, rfl⟩ := hone
    exact primitive_power_ne_one hn (isPrimitive_of_length_eq_one a ha)
      (Set.mem_singleton_iff.mp hzero)
  | succ r =>
    cases r with
    | zero =>
      exact Set.disjoint_left.mpr
        (fun _ hOld hNew => second_relator_absent_previous hn hNew hOld)
    | succ r => exact next_relators_disjoint_previous hn _ _

theorem relators_disjoint_of_lt {m τ n : ℕ} (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m))) {i r : ℕ} (hir : i < r) :
    Disjoint (relators τ n canonical i) (relators τ n canonical r) := by
  cases r with
  | zero => exact False.elim (Nat.not_lt_zero i hir)
  | succ r =>
    apply Set.disjoint_left.mpr
    intro w hwi hwr
    have hwHist : w ∈ history τ n canonical r := by
      rw [history_eq]
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Nat.le_of_lt_succ hir, hwi⟩⟩
    exact Set.disjoint_left.mp (relators_succ_disjoint_history hn canonical r) hwHist hwr

/-- Higher-rank nesting for the recursively constructed relator sets. The
only rank hypothesis is IH 11 at the immediately preceding rank. -/
theorem exists_rank_relator_cyclicPowerSubword {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m))) (r : ℕ)
    (hext : PeriodicExtension τ n (canonical (r + 2)) (history τ n canonical (r + 2)))
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical τ n (canonical (r + 2)) (history τ n canonical (r + 2)) x)
    (hnot : x ^ n ∉ history τ n canonical (r + 3)) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      a ^ n ∈ relators τ n canonical (r + 3) ∧ CyclicPowerSubword τ a x := by
  rw [history_succ, relators_three_add] at hnot
  rw [relators_three_add]
  exact exists_next_relator_cyclicPowerSubword hτ hn hext x hx hcan hnot

/-- The separate rank-two conclusion includes its one-letter alternative. -/
theorem exists_rank_two_relator_cyclicPowerSubword {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n)
    (canonical : ℕ → Set (FreeGroup (Fin m)))
    (hext : PeriodicExtension τ n (canonical 1) (history τ n canonical 1))
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical τ n (canonical 1) (history τ n canonical 1) x)
    (hnot : x ^ n ∉ history τ n canonical 2) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ relators τ n canonical 1 ∨ a ^ n ∈ relators τ n canonical 2) ∧
      CyclicPowerSubword τ a x := by
  rw [history_one] at hext hcan
  rw [relators_one, relators_two]
  apply exists_second_relator_cyclicPowerSubword hτ hn hext x hx hcan
  intro h
  apply hnot
  rw [history_succ, history_one, relators_two]
  exact h.elim (fun hOne => Or.inl (Or.inr hOne)) Or.inr

end BurnsideX.Proof.Nesting
