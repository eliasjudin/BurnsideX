module

public import ART
public import BurnsideX.Infinitude
import Mathlib.Data.Fin.SuccPred

/-! # Reduction of the uniform cutoff to rank two in the uncovered interval -/

public section

namespace BurnsideX

/-- Infinitude passes from two generators to any larger number of generators at the
same exponent, by retracting the generating set. -/
theorem infinite_of_rank_two (m n : ℕ) (hm : 2 ≤ m)
    (h : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ n))) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) := by
  classical
  let i : Fin 2 → Fin m := Fin.castLE hm
  let p : Fin m → Fin 2 := Function.invFun i
  have hpi : p ∘ i = id := (Function.leftInverse_invFun (Fin.castLE_injective hm)).comp_eq_id
  let f := FreeGroup.map p
  have hrel : (Set.range fun w : FreeGroup (Fin m) => w ^ n).MapsTo f
      (Set.range fun w : FreeGroup (Fin 2) => w ^ n) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨f w, (map_pow f w n).symm⟩
  apply Infinite.of_surjective (PresentedGroup.map f hrel)
  intro y
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ y
  refine ⟨PresentedGroup.mk _ (FreeGroup.map i v), ?_⟩
  change PresentedGroup.mk _ (FreeGroup.map p (FreeGroup.map i v)) = _
  rw [FreeGroup.map.comp, hpi, FreeGroup.map.id]

/-- A uniform bound leaves a finite interval of odd exponents to check
on two generators. The index counts odd exponents starting at 301. -/
theorem infinite_from_301_iff_rank_two_below (d : ℕ)
    (hlarge : ∀ m n : ℕ, 2 ≤ m → Odd n → 301 + 2 * d ≤ n →
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n))) :
    (∀ m n : ℕ, 2 ≤ m → Odd n → 301 ≤ n →
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n))) ↔
    (∀ k : Fin d,
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ (301 + 2 * k.val)))) := by
  constructor
  · intro h k
    have hodd : Odd (301 : ℕ) := ⟨150, rfl⟩
    exact h 2 _ le_rfl (hodd.add_even ⟨k.val, Nat.two_mul _⟩) (Nat.le_add_right _ _)
  · intro h m n hm hn hmin
    by_cases hknown : 301 + 2 * d ≤ n
    · exact hlarge m n hm hn hknown
    obtain ⟨j, hj⟩ := hn
    have hstart : 2 * 150 + 1 ≤ 2 * j + 1 := hj ▸ hmin
    have hjmin := Nat.le_of_mul_le_mul_left (Nat.le_of_succ_le_succ hstart) (Nat.succ_pos 1)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjmin
    have he : n = 301 + 2 * k := by
      rw [hj, hk, Nat.mul_add, Nat.add_right_comm]
      rfl
    have hsmall : 301 + 2 * k < 301 + 2 * d := he ▸ Nat.lt_of_not_ge hknown
    have hklt := Nat.lt_of_mul_lt_mul_left (Nat.add_lt_add_iff_left.mp hsmall)
    apply infinite_of_rank_two m n hm
    rw [he]
    exact h ⟨k, hklt⟩

/-- The 128 cases left by the pinned upstream theorem. -/
theorem infinite_from_301_iff_rank_two :
    (∀ m n : ℕ, 2 ≤ m → Odd n → 301 ≤ n →
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n))) ↔
    (∀ k : Fin 128,
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ (301 + 2 * k.val)))) :=
  infinite_from_301_iff_rank_two_below 128 ART.freeBurnside_infinite

/-- The remaining cases after lowering the uniform cutoff. -/
theorem infinite_from_301_iff_remaining_rank_two :
    (∀ m n : ℕ, 2 ≤ m → Odd n → 301 ≤ n →
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n))) ↔
    (∀ k : Fin 95,
      Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ (301 + 2 * k.val)))) :=
  infinite_from_301_iff_rank_two_below 95 BurnsideX.freeBurnside_infinite

end BurnsideX
