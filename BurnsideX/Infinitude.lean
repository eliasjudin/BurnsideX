module

public import BurnsideX.Proof
public import BurnsideX.RankedPresentation

public section

namespace BurnsideX

/-- The quotient of the free group on at least two generators by all
`n`-th powers is infinite for every odd exponent at least 491. -/
theorem freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n)) :=
  BurnsideX.Proof.freeBurnside_infinite m n hm hn hbound

end BurnsideX
