module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.GroupTheory.PresentedGroup

/-! Independent statement for Comparator. The proof library never imports this module. -/

public section

namespace BurnsideX

theorem freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) := by
  sorry

end BurnsideX
