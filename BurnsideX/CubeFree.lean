module

public import ART.Rank.Core
public import ART.CubeFree.Infinitude
public import BurnsideX.RankTwoRelators
public import BurnsideX.RankedPresentation
import ART.Rank.RankOneInterface
import Mathlib.Tactic.Linarith

/-! # Separation of cube-free words up to a finite rank

The numerical input to this part of the ART infinitude argument is
`3 ≤ n/2 - 77`. Finite support of the normal closure then suffices to pass
separation to the union of the ranked relators.
-/

public section

namespace BurnsideX

open ART

variable {m n : ℕ}
variable {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
  FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
  FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}

/-- A cube-free reduced word occurs in the designated canonical set at every
rank. At positive successor ranks its winner run has no marked fractions. -/
theorem cubeFree_mem_all_canonicalWords (hn : Odd n) (hmin : 126 ≤ n)
    {x : FreeGroup (Fin m)} (hx : IsCubeFree x.toWord) (r : ℕ) :
    x ∈ canonicalWords n r := by
  induction r with
  | zero => rw [canonicalWords_zero]; exact Set.mem_univ x
  | succ r ih =>
    cases r with
    | zero =>
      apply (canonicalWords_one_iff n hn x).mpr
      intro i b k hk
      by_contra! h
      have hlen : k = 3 + (k - 3) := by omega
      have hpre : List.replicate 3 (i, b) <+: List.replicate k (i, b) :=
        ⟨List.replicate (k - 3) (i, b), by rw [← List.replicate_add, ← hlen]⟩
      exact hx [(i, b)] (by simp) (by simpa using hpre.isInfix.trans hk)
    | succ r =>
      have hq : (126 : ℚ) ≤ n := by exact_mod_cast hmin
      apply (canonicalWords_succ_iff_winner_output n _ (by omega) x).mpr
      exact ⟨x, ih, hx.not_hasLargeRankPower n _ _ (by linarith),
        is_rank_winner_output_self_of_short_fractions (by omega) (by omega) x ih 3
          (by norm_num) (by linarith) (hx.not_hasLargeRankPower n _ 3 le_rfl)⟩

/-- There are infinitely many words which belong to every canonical set at
once. This statement concerns words in the free group. -/
theorem infinite_inter_canonicalWords (hm : 2 ≤ m) (hn : Odd n) (hmin : 126 ≤ n) :
    (⋂ r, canonicalWords (m := m) n r).Infinite := by
  apply (infinite_cubeFree_freeGroup m hm).mono
  intro x hx
  exact Set.mem_iInter.mpr (cubeFree_mem_all_canonicalWords hn hmin hx)

/-- For the full Burnside quotient it suffices to fix cube-free witnesses
at every finite rank and to kill all powers in the ranked quotient. -/
theorem infinite_burnside_of_cubeFree_fixed_of_powers (hm : 2 ≤ m)
    (hfixed : ∀ r (x : FreeGroup (Fin m)), IsCubeFree x.toWord → rankCanonicalForm n r x = x)
    (hpowers : ∀ w : FreeGroup (Fin m), w ^ n ∈ Subgroup.normalClosure (⋃ r, relators n r)) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) := by
  apply infinite_presentedGroup_of_ranked_separation _ (relators n)
    {x | IsCubeFree x.toWord} (infinite_cubeFree_freeGroup m hm)
  · rintro _ ⟨w, rfl⟩
    exact hpowers w
  · intro r x hx y hy hxy
    exact (hfixed r x hx).symm.trans
      ((rank_canonical_form_eq_of_quotient_eq x y hxy).trans (hfixed r y hy))

/-- The canonicality test for cube-free words only needs the completed ranks
up to the rank in question. -/
theorem cubeFree_mem_canonicalWords {r : ℕ} (hn : 160 ≤ n)
    (h : ∀ j ≤ r, RankCoreHypotheses m n j triangles)
    {x : FreeGroup (Fin m)} (hx : IsCubeFree x.toWord) :
    x ∈ canonicalWords n r := by
  induction r with
  | zero => rw [canonicalWords_zero]; exact Set.mem_univ x
  | succ r ih =>
    apply (h (r + 1) le_rfl).immediate (Nat.zero_lt_succ _) x
    · exact ih fun j hj => h j (hj.trans (Nat.le_succ _))
    · have hq : (160 : ℚ) ≤ n := by exact_mod_cast hn
      exact hx.not_hasLargeRankPower n _ _ (by linarith only [hq])

/-- No two distinct cube-free words become equal in any completed finite rank
above the numerical threshold for immediate canonicality. -/
theorem cubeFree_injOn_rankQuotient {r : ℕ} (hn : 160 ≤ n)
    (h : ∀ j ≤ r, RankCoreHypotheses m n j triangles) :
    Set.InjOn (PresentedGroup.mk (⋃ j ≤ r, relators (m := m) n j))
      {w | IsCubeFree w.toWord} := by
  intro x hx y hy heq
  have hxy := ((h r le_rfl).classify x y).mpr heq
  rwa [(h r le_rfl).fixed x (cubeFree_mem_canonicalWords hn h hx),
    (h r le_rfl).fixed y (cubeFree_mem_canonicalWords hn h hy)] at hxy

/-- Given the core rank invariants, the quotient by all *ranked* relators is
infinite already for `n ≥ 160`. This step uses finite support of relations. -/
theorem infinite_ranked_quotient (hm : 2 ≤ m) (hn : 160 ≤ n)
    (h : ∀ r, RankCoreHypotheses m n r triangles) :
    Infinite (PresentedGroup (⋃ r, relators (m := m) n r)) := by
  let S := {w : FreeGroup (Fin m) | IsCubeFree w.toWord}
  let : Infinite S := (infinite_cubeFree_freeGroup m hm).to_subtype
  apply Infinite.of_injective (f := fun w : S => PresentedGroup.mk (⋃ r, relators n r) w.val)
  intro x y heq
  obtain ⟨r, hr⟩ := (mem_normalClosure_iUnion_iff (relators n) (x.val / y.val)).mp
    (QuotientGroup.eq_iff_div_mem.mp heq)
  apply Subtype.ext
  apply cubeFree_injOn_rankQuotient hn (fun j (_ : j ≤ r) => h j) x.property y.property
  exact QuotientGroup.eq_iff_div_mem.mpr hr

end BurnsideX
