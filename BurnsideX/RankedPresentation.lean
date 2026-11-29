module

public import ART.GroupTheory
public import Mathlib.GroupTheory.PresentedGroup

/-! # Passing separation from finite ranks to a presented group -/

public section

namespace BurnsideX

/-- An infinite common set of witnesses survives imposing the prescribed relations
if the ranked relators kill those relations and separate the witnesses at each
finite stage. Only the finite support of membership in a normal closure is used. -/
theorem infinite_presentedGroup_of_ranked_separation {ι : Type*}
    (relations : Set (FreeGroup ι)) (rank : ℕ → Set (FreeGroup ι))
    (witness : Set (FreeGroup ι)) (hinfinite : witness.Infinite)
    (hcover : relations ⊆ Subgroup.normalClosure (⋃ r, rank r))
    (hseparate : ∀ r, Set.InjOn (PresentedGroup.mk (⋃ i ≤ r, rank i)) witness) :
    Infinite (PresentedGroup relations) := by
  let : Infinite witness := hinfinite.to_subtype
  apply Infinite.of_injective (f := fun x : witness => PresentedGroup.mk relations x.val)
  intro x y hxy
  have hranked := Subgroup.normalClosure_le_normal hcover (QuotientGroup.eq_iff_div_mem.mp hxy)
  obtain ⟨r, hr⟩ := (ART.mem_normalClosure_iUnion_iff rank (x.val / y.val)).mp hranked
  exact Subtype.ext (hseparate r x.property y.property (QuotientGroup.eq_iff_div_mem.mpr hr))

end BurnsideX
