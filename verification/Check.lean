import BurnsideX

/-- info: 'BurnsideX.freeBurnside_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BurnsideX.freeBurnside_infinite

example (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hcut : 491 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) :=
  BurnsideX.freeBurnside_infinite m n hm hn hcut

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 491)) :=
  BurnsideX.freeBurnside_infinite 2 491 le_rfl ⟨245, rfl⟩ le_rfl

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 493)) :=
  BurnsideX.freeBurnside_infinite 2 493 le_rfl ⟨246, rfl⟩ (Nat.le_add_right 491 2)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 515)) :=
  BurnsideX.freeBurnside_infinite 2 515 le_rfl ⟨257, rfl⟩ (Nat.le_add_right 491 24)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 517)) :=
  BurnsideX.freeBurnside_infinite 2 517 le_rfl ⟨258, rfl⟩ (Nat.le_add_right 491 26)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 519)) :=
  BurnsideX.freeBurnside_infinite 2 519 le_rfl ⟨259, rfl⟩ (Nat.le_add_right 491 28)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 523)) :=
  BurnsideX.freeBurnside_infinite 2 523 le_rfl ⟨261, rfl⟩ (Nat.le_add_right 491 32)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 525)) :=
  BurnsideX.freeBurnside_infinite 2 525 le_rfl ⟨262, rfl⟩ (Nat.le_add_right 491 34)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 549)) :=
  BurnsideX.freeBurnside_infinite 2 549 le_rfl ⟨274, rfl⟩ (Nat.le_add_right 491 58)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 551)) :=
  BurnsideX.freeBurnside_infinite 2 551 le_rfl ⟨275, rfl⟩ (Nat.le_add_right 491 60)

example : Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin 2) => w ^ 557)) :=
  ART.freeBurnside_infinite 2 557 le_rfl ⟨278, rfl⟩ le_rfl

example : (⋂ r, ART.canonicalWords (m := 2) 301 r).Infinite :=
  BurnsideX.infinite_inter_canonicalWords le_rfl ⟨150, rfl⟩ (Nat.le_add_right 126 175)

example : (⋂ r, ART.canonicalWords (m := 2) 303 r).Infinite :=
  BurnsideX.infinite_inter_canonicalWords le_rfl ⟨151, rfl⟩ (Nat.le_add_right 126 177)

example (r : ℕ) (hr : 2 ≤ r) : ART.canonicalWords (m := 2) 101 r = ∅ :=
  BurnsideX.canonicalWords_eq_empty_of_lt_123 le_rfl ⟨50, rfl⟩
    (Nat.le_add_right 2 99) (Nat.lt_of_succ_le (Nat.le_add_right 102 21)) hr

-- The exact right-column bounds include the two last feasible integral choices.
example : ∃ lo hi : ℚ, 101 / 2 + 2 + 3 * (2 * 2 + 1) / 2 ≤ lo ∧ lo < hi ∧
    2 * 2 + 1 ≤ hi - lo ∧ hi ≤ 101 - (11 * 2 + 5) :=
  (BurnsideX.Estimates.right_column_thresholds_101_iff 2).mpr le_rfl

example : ∃ lo hi : ℚ, 301 / 2 + 8 + 3 * (2 * 8 + 1) / 2 ≤ lo ∧ lo < hi ∧
    2 * 8 + 1 ≤ hi - lo ∧ hi ≤ 301 - (11 * 8 + 5) :=
  (BurnsideX.Estimates.right_column_thresholds_301_iff 8).mpr le_rfl

-- Seven-power nesting at 101 under a hypothetical three-period neighbor bound.
example : ∃ lo hi : ℚ, (101 : ℚ) / 2 + 7 + 3 * 3 / 2 ≤ lo ∧ lo < hi ∧
    3 ≤ hi - lo ∧ hi ≤ 101 - (3 * 7 + 1 + 4 * 3) := by
  apply (BurnsideX.Estimates.right_column_thresholds_iff_of_eligibility_reserve 101 7 3
    (Nat.cast_pos.mpr (Nat.succ_pos 2))).mpr
  have h : ((8 * 7 + 13 * 3 + 2 : ℕ) : ℚ) ≤ ((101 : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_add_right 97 4)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
