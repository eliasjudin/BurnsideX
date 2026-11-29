module

public import BurnsideX.Proof.Rank.StageRunSchemas

/-! # Centering the right-neighbor contribution in a certification table -/

public section

namespace BurnsideX

/-- An actual cost table determines a signed half-change for the right neighbor.
Adding it in column zero or subtracting it in column one gives the same value,
for either choice on the left. Transporting a raw threshold keeps its decision. -/
theorem exists_right_neighbor_correction {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (tables : BurnsideX.Proof.RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (j : Fin N) (own : Bool) :
    ∃ δ : ℚ, δ = (cost j false own true - cost j false own false) / 2 ∧
      ∀ l, cost j l own true - δ = cost j l own false + δ ∧
        ∀ t : ℚ, (t < cost j l own true ↔ t - δ < cost j l own false + δ) := by
  let δ := (cost j false own true - cost j false own false) / 2
  refine ⟨δ, rfl, ?_⟩
  intro l
  have hdiff : cost j l own true - cost j l own false =
      cost j false own true - cost j false own false := by
    cases l with
    | false => rfl
    | true =>
      apply sub_eq_sub_iff_add_eq_add.mpr
      exact (add_comm _ _).trans ((tables.rectangle j own).trans (add_comm _ _))
  have htwo : cost j l own true - cost j l own false = δ + δ :=
    hdiff.trans (add_halves _).symm
  have hcenter : cost j l own true - δ = cost j l own false + δ := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_assoc, ← htwo, add_sub_cancel]
  refine ⟨hcenter, fun t => ?_⟩
  rw [← hcenter, sub_lt_sub_iff_right]

end BurnsideX
