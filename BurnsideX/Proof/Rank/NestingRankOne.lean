module

public import BurnsideX.Proof.Rank.NestingParameter
public import ART.Word.ConstantRuns

/-!
# The actual rank-one extension law for every nesting parameter at least two

The canonical set here is the bounded signed-run language used by the ART
rank-one construction. Its periodic extension law is proved directly from
literal runs. No rank-one or higher-rank theorem specialized to fifteen is
imported. This discharges the extension premise in the fourteen-copy
rank-two nesting theorem.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

def boundedWords {m : ℕ} (n : ℕ) : Set (FreeGroup (Fin m)) :=
  {x | ∀ (i : Fin m) (b : Bool) (k : ℕ),
    List.replicate k (i, b) <:+: x.toWord → k ≤ n / 2}

theorem reduced_glue_repetition {α : Type*} {τ : ℕ} (hτ : 2 ≤ τ)
    (a L₁ R₁ L₂ R₂ : List (α × Bool)) (ha : a ≠ [])
    (h₁ : FreeGroup.IsReduced (L₁ ++ (List.replicate τ a).flatten ++ R₁))
    (h₂ : FreeGroup.IsReduced (L₂ ++ (List.replicate τ a).flatten ++ R₂))
    (N : ℕ) (hN : τ ≤ N) :
    FreeGroup.IsReduced (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have hτpos : 1 ≤ τ := (Nat.le_succ 1).trans hτ
  have hfirst : a <+: (List.replicate τ a).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a hτpos
  have hleft : FreeGroup.IsReduced (L₁ ++ a) := by
    apply h₁.infix
    exact ((List.prefix_append_right_inj L₁).mpr hfirst).isInfix.trans
      List.infix_append_left
  have hlast : (List.replicate τ a).flatten = (List.replicate (τ - 1) a).flatten ++ a := by
    conv_lhs => rw [← Nat.sub_add_cancel hτpos]
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hright : FreeGroup.IsReduced (a ++ R₂) := by
    apply h₂.infix
    refine ⟨L₂ ++ (List.replicate (τ - 1) a).flatten, [], ?_⟩
    rw [hlast]
    simp only [List.append_nil, List.append_assoc]
  have hredone := FreeGroup.IsReduced.append_overlap hleft hright ha
  have hredperiod : FreeGroup.IsReduced (List.replicate τ a).flatten :=
    h₁.infix ⟨L₁, R₁, rfl⟩
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ hredperiod
    (two_copies_prefix a hτ).isInfix
  exact FreeGroup.IsReduced.append_flatten_replicate_append hcyc hredone
    (Nat.ne_of_gt (hτpos.trans hN))

theorem toWord_mul_pow_reduced {α : Type*} [DecidableEq α]
    (L a R : FreeGroup α) (N : ℕ)
    (hred : FreeGroup.IsReduced
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord)) :
    (L * a ^ N * R).toWord =
      L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord := by
  have hmk : FreeGroup.mk
      (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) = L * a ^ N * R := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk,
      FreeGroup.mk_toWord, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [← hmk, FreeGroup.toWord_mk]
  exact hred.reduce_eq

/-- An absent primitive period is nonconstant. Every constant run in a
glued word therefore occurs in an old endpoint or across a single seam. -/
theorem periodicExtension_boundedWords {m τ : ℕ} (hτ : 2 ≤ τ) (n : ℕ) :
    PeriodicExtension (m := m) τ n (boundedWords n) (OneHistory n) := by
  intro a ha hnot L₁ R₁ L₂ R₂ hred₁ hred₂ hcan₁ hcan₂ N hN
  have hanon : ∀ c, ¬∀ x ∈ a.toWord, x = c := by
    intro c hall
    have hrep : a.toWord = List.replicate a.toWord.length c :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hroot : (FreeGroup.mk [c]) ^ a.toWord.length = a := by
      rw [FreeGroup.pow_mk, List.flatten_replicate_singleton, ← hrep, FreeGroup.mk_toWord]
    have halen : a.toWord.length = 1 := ha.exponent_eq_one hroot
    exact hnot (Or.inr ⟨a, halen, rfl⟩)
  have hred := reduced_glue_repetition hτ a.toWord L₁.toWord R₁.toWord L₂.toWord R₂.toWord
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) hred₁ hred₂ N hN
  refine ⟨?_, hred⟩
  intro i b k hrun
  rw [toWord_mul_pow_reduced L₁ a R₂ N hred] at hrun
  change ∀ i b k, List.replicate k (i, b) <:+: (L₁ * a ^ τ * R₁).toWord → k ≤ n / 2 at hcan₁
  change ∀ i b k, List.replicate k (i, b) <:+: (L₂ * a ^ τ * R₂).toWord → k ≤ n / 2 at hcan₂
  rw [toWord_mul_pow_reduced L₁ a R₁ τ hred₁] at hcan₁
  rw [toWord_mul_pow_reduced L₂ a R₂ τ hred₂] at hcan₂
  have hτpos : 1 ≤ τ := (Nat.le_succ 1).trans hτ
  have hfirst : a.toWord <+: (List.replicate τ a.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a.toWord hτpos
  have hleft : L₁.toWord ++ a.toWord <:+:
      L₁.toWord ++ (List.replicate τ a.toWord).flatten ++ R₁.toWord :=
    ((List.prefix_append_right_inj L₁.toWord).mpr hfirst).isInfix.trans List.infix_append_left
  have hmiddle : a.toWord ++ a.toWord <:+:
      L₁.toWord ++ (List.replicate τ a.toWord).flatten ++ R₁.toWord :=
    (two_copies_prefix a.toWord hτ).isInfix.trans ⟨L₁.toWord, R₁.toWord, rfl⟩
  have hlastword : (List.replicate τ a.toWord).flatten =
      (List.replicate (τ - 1) a.toWord).flatten ++ a.toWord := by
    conv_lhs => rw [← Nat.sub_add_cancel hτpos]
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hright : a.toWord ++ R₂.toWord <:+:
      L₂.toWord ++ (List.replicate τ a.toWord).flatten ++ R₂.toWord := by
    refine ⟨L₂.toWord ++ (List.replicate (τ - 1) a.toWord).flatten, [], ?_⟩
    rw [hlastword]
    simp only [List.append_nil, List.append_assoc]
  exact bounded_runs_periodic_context L₁.toWord a.toWord R₂.toWord (n / 2) N
    (hτpos.trans hN) hanon
    (fun c t ht => hcan₁ c.1 c.2 t (ht.trans hleft))
    (fun c t ht => hcan₁ c.1 c.2 t (ht.trans hmiddle))
    (fun c t ht => hcan₂ c.1 c.2 t (ht.trans hright)) (i, b) k hrun

/-- Native fourteen-copy rank-two nesting, with its preceding-rank extension
premise discharged for the actual bounded-run canonical language. -/
theorem rank_two_nesting_fourteen {m n : ℕ} (hn : 0 < n)
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical 14 n (boundedWords n) (OneHistory n) x)
    (hnot : x ^ n ∉ OneRelators n ∪ SecondRelators 14 n (boundedWords n)) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ OneRelators n ∨ a ^ n ∈ SecondRelators 14 n (boundedWords n)) ∧
      CyclicPowerSubword 14 a x :=
  exists_second_relator_cyclicPowerSubword_fourteen hn
    (periodicExtension_boundedWords (Nat.le_add_right 2 12) n) x hx hcan hnot

end BurnsideX.Proof.Nesting
