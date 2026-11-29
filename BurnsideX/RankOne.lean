/-
Portions adapted from BurnsideART by Elias Judin and Stefano Rocca,
licensed under the Apache License, Version 2.0. This adaptation removes
the numerical exponent bound and generator-count restriction at rank one.
-/
module

public import ART.Rank.ConstructionInterface
import ART.Rank.Basis
import ART.Rank.Core
import ART.Rank.RankOneClosure
import ART.Rank.RankOneGluing
import ART.Rank.RankOnePowers
import ART.Rank.RankOneTriangles

/-!
# Rank one for every odd exponent

The selected rank-one triangles are the balanced product witnesses. The
small-cancellation and rotation laws follow directly from the one-letter
relators. Eventual powers use the cyclic free-product representatives and one
fixed-context argument at each end.
-/

@[expose] public section

namespace BurnsideX

open ART

/-- A fixed left context changes only the fixed end of a canonical periodic
family. One long protected block survives the selected product triangle; IH 11
then extends that one canonical word to every later exponent. -/
private theorem canonical_periodic_left_context_of_core (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (r : ℕ) (h : RankCoreHypotheses m n r triangles) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (A R Y Z : FreeGroup (Fin m)) (K Mbase t : ℕ)
    (hshape : ∀ M, Mbase ≤ M → (rankCanonicalForm n r (a ^ M * R)).toWord =
      Y.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord)
    (hZ : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) Z =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ t * R)) :
    ∃ K' M₀ : ℕ, ∃ W : FreeGroup (Fin m), t ≤ K' ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) W =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (A * a ^ (K' - t)) ∧
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A * a ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K') a.toWord).flatten ++ Z.toWord := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  let A₀ := rankCanonicalForm n r A
  let M₀ := Mbase + K + t + A₀.toWord.length + 90
  let K' := M₀ - 15
  let B := rankCanonicalForm n r (a ^ M₀ * R)
  let U := Y.toWord ++ (List.replicate (M₀ - K - 30) a.toWord).flatten
  have hMbase : Mbase ≤ M₀ := by dsimp only [M₀]; omega
  have hMlarge : K + 30 + A₀.toWord.length ≤ M₀ := by dsimp only [M₀]; omega
  have hMt : t + 30 ≤ M₀ := by dsimp only [M₀]; omega
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hw => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hw))
  have hmul : M₀ - K - 30 ≤ (M₀ - K - 30) * a.toWord.length := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (M₀ - K - 30) (show 1 ≤ a.toWord.length by omega)
  have hshort : A₀.toWord.length ≤ U.length := by
    simp [U]
    omega
  have hBword : B.toWord = U ++ (List.replicate 15 a.toWord).flatten ++
      ((List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [hshape M₀ hMbase]
    rw [show M₀ - K = (M₀ - K - 30) + 15 + 15 by omega]
    simp only [U, List.replicate_add, List.flatten_append, List.append_assoc]
  have htail := periodic_suffix_retained_in_product h A₀ B
    (rankCanonicalForm_mem h A) (rankCanonicalForm_mem h (a ^ M₀ * R)) a ha hnot U
      ((List.replicate 15 a.toWord).flatten ++ Z.toWord) hBword hshort
  obtain ⟨Wraw, hWraw⟩ := htail
  let C := rankCanonicalForm n r (A₀ * B)
  have hWred : FreeGroup.IsReduced Wraw := by
    have hc : FreeGroup.IsReduced
        (Wraw ++ ((List.replicate 15 a.toWord).flatten ++ Z.toWord)) := by
      rw [hWraw]
      exact FreeGroup.isReduced_toWord
    exact hc.left_of_append
  let W := FreeGroup.mk Wraw
  have hWword : W.toWord = Wraw := by rw [FreeGroup.toWord_mk, hWred.reduce_eq]
  have hCword : C.toWord = W.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord := by
    rw [hWword, List.append_assoc]
    exact hWraw.symm
  have hCgroup : C = W * a ^ 15 * Z := by
    simpa only [← word_pow_of_cyclicallyReduced a hcyc 15, ← FreeGroup.mul_mk,
      FreeGroup.mk_toWord] using congrArg FreeGroup.mk hCword
  have hmem : W * a ^ 15 * Z ∈ canonicalWords n r := by
    rw [← hCgroup]
    exact rankCanonicalForm_mem h (A₀ * B)
  have hred : FreeGroup.IsReduced
      (W.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [← hCword]
    exact FreeGroup.isReduced_toWord
  have hCquot : f C = f (A * a ^ M₀ * R) := by
    have hc := rankCanonicalForm_preserves_coset h (A₀ * B)
    have hA₀ := rankCanonicalForm_preserves_coset h A
    have hB := rankCanonicalForm_preserves_coset h (a ^ M₀ * R)
    change f C = f (A₀ * B) at hc
    change f A₀ = f A at hA₀
    change f B = f (a ^ M₀ * R) at hB
    rw [map_mul, hA₀, hB, ← map_mul] at hc
    simpa only [mul_assoc] using hc
  have hZ' : f Z = f (a ^ t * R) := hZ
  have hprod : f W * f a ^ (15 + t) = f A * f a ^ M₀ := by
    apply mul_right_cancel (b := f R)
    rw [hCgroup, map_mul, map_mul, hZ', map_mul] at hCquot
    simpa only [map_mul, map_pow, pow_add, mul_assoc] using hCquot
  have hK't : t ≤ K' := by dsimp only [K']; omega
  have hWquot : f W = f (A * a ^ (K' - t)) := by
    have hsplit : M₀ = (K' - t) + (15 + t) := by dsimp only [K']; omega
    have heq : f W * f a ^ (15 + t) = (f A * f a ^ (K' - t)) * f a ^ (15 + t) := by
      calc
        _ = f A * f a ^ M₀ := hprod
        _ = _ := by rw [hsplit, pow_add, mul_assoc]
    simpa only [map_mul, map_pow] using mul_right_cancel heq
  refine ⟨K', M₀, W, hK't, hWquot, ?_⟩
  intro M hM
  have hN : 15 ≤ M - K' := by dsimp only [K']; omega
  obtain ⟨hnew, hnewred⟩ := h.extend a ha hnot W Z W Z hred hred hmem hmem (M - K') hN
  have heq : f (W * a ^ (M - K') * Z) = f (A * a ^ M * R) := by
    rw [map_mul, map_mul, hWquot, hZ']
    simp only [map_mul, map_pow]
    calc
      f A * f a ^ (K' - t) * f a ^ (M - K') * (f a ^ t * f R) =
          (f A * (f a ^ (K' - t) * f a ^ (M - K') * f a ^ t)) * f R := by
        simp only [mul_assoc]
      _ = (f A * f a ^ (K' - t + (M - K') + t)) * f R := by rw [pow_add, pow_add]
      _ = _ := by rw [show K' - t + (M - K') + t = M by omega]
  have hcan : rankCanonicalForm n r (A * a ^ M * R) = W * a ^ (M - K') * Z :=
    ((h.classify _ _).mpr heq.symm).trans (h.fixed _ hnew)
  rw [hcan, FreeGroup.toWord_mul, FreeGroup.toWord_mul,
    word_pow_of_cyclicallyReduced a hcyc (M - K'),
    FreeGroup.IsReduced.reduce_eq hnewred.left_of_append, hnewred.reduce_eq]

/-- A primitive whose powers already have balanced normal forms has the same
eventual period after adding fixed contexts. -/
private theorem rank_one_power_shape_in_context (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n 1 triangles) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ 1, relators n i))
    (hfixed : ∀ M : ℕ, rankCanonicalForm n 1 (a ^ M) = a ^ M)
    (L R : FreeGroup (Fin m)) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n 1 (L * a ^ M * R)).toWord =
        W.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i))
  have hnotInv : a⁻¹ ^ n ∉ (⋃ i ≤ 1, relators n i) := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hi, hmem⟩ := Set.mem_iUnion.mp hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · rw [relators_zero, Set.mem_singleton_iff, inv_pow, inv_eq_one] at hmem
      apply hnot
      refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
      rw [relators_zero, Set.mem_singleton_iff]
      exact hmem
    · have hi := h.rel_inv _ hmem
      rw [inv_pow, inv_inv] at hi
      exact hnot (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨le_rfl, hi⟩⟩)
  have hbase (M : ℕ) (_hM : 0 ≤ M) :
      (rankCanonicalForm n 1 (a⁻¹ ^ M * 1)).toWord =
        (1 : FreeGroup (Fin m)).toWord ++ (List.replicate (M - 0) a⁻¹.toWord).flatten ++
          (1 : FreeGroup (Fin m)).toWord := by
    rw [mul_one, inv_pow, h.inv, hfixed, ← inv_pow,
      word_pow_of_cyclicallyReduced a⁻¹ (cyclicallyReduced_inv a hcyc) M]
    simp only [FreeGroup.toWord_one, List.nil_append, List.append_nil, Nat.sub_zero]
  have hbaseZ : f 1 = f (a⁻¹ ^ 0 * 1) := by rw [pow_zero, one_mul]
  obtain ⟨K₁, M₁, W₁, _, hW₁, hshape₁⟩ := canonical_periodic_left_context_of_core
    m n 1 h a⁻¹ ha.inv (cyclicallyReduced_inv a hcyc) hnotInv
    R⁻¹ 1 1 1 0 0 0 hbase hbaseZ
  have hright (M : ℕ) (hM : M₁ ≤ M) : (rankCanonicalForm n 1 (a ^ M * R)).toWord =
      (1 : FreeGroup (Fin m)).toWord ++ (List.replicate (M - K₁) a.toWord).flatten ++
        W₁⁻¹.toWord := by
    rw [show a ^ M * R = (R⁻¹ * a⁻¹ ^ M * 1)⁻¹ by
      simp only [mul_one, mul_inv_rev, inv_pow, inv_inv]]
    rw [h.inv, FreeGroup.toWord_inv, hshape₁ M hM]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev, FreeGroup.toWord_one, List.append_nil, List.nil_append]
  have hrightZ : f W₁⁻¹ = f (a ^ K₁ * R) := by
    rw [map_inv, hW₁, ← map_inv, Nat.sub_zero, mul_inv_rev, inv_pow, inv_inv, inv_inv]
  obtain ⟨K₂, M₂, W₂, _, _, hshape₂⟩ := canonical_periodic_left_context_of_core
    m n 1 h a ha hcyc hnot L R 1 W₁⁻¹ K₁ M₁ K₁ hright hrightZ
  exact ⟨K₂, M₂, W₂, W₁⁻¹, hshape₂⟩

/-- IH 13 at rank one follows for every odd exponent. -/
theorem rank_one_powers_of_core (m n : ℕ) (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n 1 triangles)
    (x : FreeGroup (Fin m))
    (hx : x ^ n ∉ Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) :
    ∃ K M₀ : ℕ, ∃ W Z b : FreeGroup (Fin m),
      (∀ M, M₀ ≤ M → (rankCanonicalForm n 1 (x ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) x)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) b) := by
  let N := Subgroup.normalClosure (⋃ i ≤ 1, relators (m := m) n i)
  let q := QuotientGroup.mk' N
  let φ : FreeGroup (Fin m) →* Monoid.CoprodI
      (fun _ : Fin m => Multiplicative (ZMod n)) :=
    FreeGroup.lift (fun i => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1))
  have hφ : ∀ i : Fin m, φ (FreeGroup.of i) =
      Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd 1) :=
    fun _ => FreeGroup.lift_apply_of
  obtain ⟨e, he⟩ := RankOneQuotient.exists_rankOne_quotient_mulEquiv m n
  have heq (z : FreeGroup (Fin m)) : e (q z) = φ z := he z
  have hxn : q (x ^ n) ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff (x ^ n)).mp h)
  have hφxn : (φ x) ^ n ≠ 1 := by
    intro h
    apply hxn
    apply e.injective
    rw [heq, map_one, map_pow, h]
  obtain ⟨b, hconj, hbcyc, hfixed⟩ :=
    RankOnePowers.exists_balanced_period_with_fixed_powers n φ hφ (φ x) hφxn
  have hconjq : IsConj (q x) (q b) := by
    rw [← heq x, ← heq b] at hconj
    have h := e.symm.toMonoidHom.map_isConj hconj
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulEquiv.symm_apply_apply] using h
  have hbn : q (b ^ n) ≠ 1 := by
    intro hb
    have h := IsConj.pow n hconjq
    rw [← map_pow, ← map_pow, hb] at h
    exact hxn (isConj_one_left.mp h)
  have hbne : b ≠ 1 := by
    intro hb
    apply hbn
    rw [hb, one_pow, map_one]
  obtain ⟨a, k, ha, hk, hroot⟩ := exists_primitive_root b hbne
  have hacyc := cyclicallyReduced_of_pow a k hk (hroot ▸ hbcyc)
  have hnot : a ^ n ∉ (⋃ i ≤ 1, relators n i) := by
    intro h
    have han : q (a ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h)
    apply hbn
    have hp : b ^ n = (a ^ n) ^ k := by
      rw [hroot, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
    rw [hp, map_pow, han, one_pow]
  have hfixeda (M : ℕ) : rankCanonicalForm n 1 (a ^ M) = a ^ M := by
    have hcan : b ^ M ∈ canonicalWords n 1 := by
      rw [rankOne_image m n hn]
      refine ⟨b ^ M, ?_⟩
      rw [rankCanonicalForm_one n hn]
      exact hfixed M
    apply rankOne_fixed n hn
    apply (canonicalWords_one_iff n hn _).mpr
    intro i s j hj
    apply (canonicalWords_one_iff n hn _).mp hcan i s j
    apply hj.trans
    rw [hroot, ← pow_mul, word_pow_of_cyclicallyReduced a hacyc,
      word_pow_of_cyclicallyReduced a hacyc]
    have hM : M ≤ k * M := by
      simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
    exact (flatten_replicate_prefix a.toWord hM).isInfix
  obtain ⟨c, hc⟩ := isConj_iff.mp hconjq
  obtain ⟨L, hL⟩ := QuotientGroup.mk'_surjective N c⁻¹
  have hxgroup : q x = q L * q b * (q L)⁻¹ := by
    rw [hL, inv_inv, ← hc]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  obtain ⟨J, N₀, W, Z, hshape⟩ :=
    rank_one_power_shape_in_context m n hcore a ha hacyc hnot hfixeda L L⁻¹
  let M₀ := J + N₀
  let d := k * J - J
  have hle (M : ℕ) : M ≤ k * M := by
    simpa only [one_mul] using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
  have hdesc (M : ℕ) (hM : M₀ ≤ M) :
      (rankCanonicalForm n 1 (x ^ M)).toWord =
        W.toWord ++ (List.replicate (d + k * (M - J)) a.toWord).flatten ++ Z.toWord := by
    have hquot : q (x ^ M) = q (L * a ^ (k * M) * L⁻¹) := by
      rw [pow_mul, map_pow, hxgroup, conj_pow, map_mul, map_mul, map_inv, map_pow, ← hroot]
    rw [(hcore.classify _ _).mpr hquot, hshape _ (by dsimp [M₀] at hM; exact le_trans (by omega) (hle M))]
    have hsplit : M = J + (M - J) := by dsimp only [M₀] at hM; omega
    have hexp : k * M - J = d + k * (M - J) := by
      conv_lhs => rw [hsplit, Nat.mul_add]
      dsimp only [d]
      have hJ := hle J
      omega
    rw [hexp]
  have hfull : FreeGroup.IsReduced
      (W.toWord ++ (List.replicate d a.toWord).flatten ++
        (List.replicate (k * (M₀ - J)) a.toWord).flatten ++ Z.toWord) := by
    have hw := hdesc M₀ le_rfl
    rw [List.replicate_add, List.flatten_append] at hw
    have hr := FreeGroup.isReduced_toWord (x := rankCanonicalForm n 1 (x ^ M₀))
    rw [hw] at hr
    simpa only [List.append_assoc] using hr
  let W' := FreeGroup.mk (W.toWord ++ (List.replicate d a.toWord).flatten)
  have hW' : W'.toWord = W.toWord ++ (List.replicate d a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hfull.left_of_append.left_of_append]
  refine ⟨J, M₀, W', Z, b, ?_, hconjq⟩
  intro M hM
  rw [hdesc M hM, List.replicate_add, List.flatten_append, hW', hroot,
    flatten_replicate_word_pow a hacyc k (M - J)]
  simp only [List.append_assoc]

private theorem to_word_pow_of_to_word_eq_singleton {m : ℕ} (a : FreeGroup (Fin m))
    (c : Fin m × Bool) (hc : a.toWord = [c]) (n : ℕ) :
    (a ^ n).toWord = List.replicate n c := by
  have hcyc : FreeGroup.IsCyclicallyReduced a.toWord := by
    rw [hc]
    exact FreeGroup.IsCyclicallyReduced.singleton
  rw [word_pow_of_cyclicallyReduced a hcyc, hc, List.flatten_replicate_singleton]

private theorem relators_one_inv {m n : ℕ} (x : FreeGroup (Fin m))
    (hx : x ∈ relators n 1) : x⁻¹ ∈ relators n 1 := by
  obtain ⟨a, hlen, hpow⟩ := (mem_relators_one_iff n x).mp hx
  apply (mem_relators_one_iff n x⁻¹).mpr
  refine ⟨a⁻¹, ?_, ?_⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlen
  · rw [hpow, inv_pow]

private theorem relators_one_rotate {m n : ℕ} (x : FreeGroup (Fin m))
    (hx : x ∈ relators n 1) (k : ℕ) :
    FreeGroup.mk (x.toWord.rotate k) ∈ relators n 1 := by
  obtain ⟨a, hlen, rfl⟩ := (mem_relators_one_iff n x).mp hx
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
  rw [to_word_pow_of_to_word_eq_singleton a c hc n, List.rotate_replicate,
    ← to_word_pow_of_to_word_eq_singleton a c hc n, FreeGroup.mk_toWord]
  exact hx

private theorem rank_one_small_cancellation {m n : ℕ} (hn : n ≠ 0)
    (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ 1) (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ relators n i) (hy : y ^ n ∈ relators n 1)
    (c : List (Fin m × Bool)) (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    (i < 1 → c.length < 2 * y.toWord.length) ∧
      (i = 1 → x ≠ y → x.toWord.length ≤ y.toWord.length →
        c.length < min (16 * x.toWord.length) (2 * y.toWord.length)) := by
  refine ⟨fun hlt => False.elim (by omega), ?_⟩
  intro heq hxy _
  subst i
  have hword (z : FreeGroup (Fin m)) (hz : z ^ n ∈ relators n 1) :
      ∃ d : Fin m × Bool, z.toWord = [d] ∧ (z ^ n).toWord = List.replicate n d := by
    obtain ⟨a, hlen, hpow⟩ := (mem_relators_one_iff n _).mp hz
    obtain rfl := pow_left_injective hn hpow
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨d, hd, to_word_pow_of_to_word_eq_singleton _ d hd n⟩
  obtain ⟨dx, hxword, hxpow⟩ := hword x hx
  obtain ⟨dy, hyword, hypow⟩ := hword y hy
  rw [hxpow] at hcx
  rw [hypow] at hcy
  cases c with
  | nil =>
    rw [hxword, hyword]
    exact Nat.succ_pos 1
  | cons d T =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [List.replicate_succ] at hcx hcy
    have hdx := (List.cons_prefix_cons.mp hcx).1
    have hdy := (List.cons_prefix_cons.mp hcy).1
    have hletters : dx = dy := hdx.symm.trans hdy
    apply (hxy (FreeGroup.toWord_injective ?_)).elim
    rw [hxword, hyword, hletters]

/-- Assemble the rank-one core from a coherent choice of product triangles. -/
private theorem rank_core_hypotheses_one_of_triangle (m n : ℕ) (hn : Odd n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (htriangle : ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
      let (p, q, X, d₁, d₂, d₃) := triangles 1 A B
      TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
        (let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles 0 A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))) :
    RankCoreHypotheses m n 1 triangles := by
  have hnpos : 0 < n := by
    obtain ⟨k, hk⟩ := hn
    omega
  refine {
    image := rankOne_image m n hn
    nested := ?_
    rel_inv := relators_one_inv
    rel_rotate := relators_one_rotate
    rel_disjoint := ?_
    rel_zero := ?_
    rel_power := ?_
    immediate := ?_
    smallCancellation := rank_one_small_cancellation (Nat.ne_of_gt hnpos)
    fixed := rankOne_fixed n hn
    inv := rankOne_inv n hn
    classify := rankOne_classify n hn
    subword_ne_one := rankOne_subword_ne_one n hn
    triangle := ?_
    triangle_zero := ?_
    extend := rankOne_extend n hn
    prefix_triangle := rankOne_prefix_triangle n hn }
  · intro _ x _
    rw [canonicalWords_zero]
    exact Set.mem_univ x
  · intro i hi
    exact relators_disjoint_of_lt n hnpos i 1 hi
  · intro hzeroone
    omega
  · intro _ x hx
    exact relator_exists_primitive_root n 1 hnpos (by omega) x hx
  · intro _ x _ hsmall
    exact rankOne_immediate n hn x hsmall
  · intro A hA B hB
    exact ⟨(htriangle A hA B hB).1, fun _ => (htriangle A hA B hB).2⟩
  · intro hzeroone
    omega

/-- Every completed rank-zero family has a completed rank-one extension whose
selected incoming sides are either trivial or powers of one signed letter. -/
theorem exists_rank_hypotheses_one_extend (m n : ℕ) (hn : Odd n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hzero : RankHypotheses m n 0 triangles) :
    ∃ next, next 0 = triangles 0 ∧
      (∀ i, i ≤ 1 → RankHypotheses m n i next) ∧
      (∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
        let (_, _, _, d₁, d₂, _) := next 1 A B
        (d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
        (d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ, a.toWord.length = 1 ∧ d₂ = a ^ k)) := by
  classical
  have hpoint : ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
      ∃ t : FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
          FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m),
        let (p, q, X, d₁, d₂, d₃) := t
        TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
          (let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles 0 A B;
            X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
              (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) ∧
          (d₁ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
            a.toWord.length = 1 ∧ d₁ = a ^ k) ∧
          (d₂ = 1 ∨ ∃ a : FreeGroup (Fin m), ∃ k : ℕ,
            a.toWord.length = 1 ∧ d₂ = a ^ k) := by
    intro A hA B hB
    rcases hparent : triangles 0 A B with ⟨p₀, q₀, X, e₁, e₂, e₃⟩
    have hz := hzero.triangle_zero rfl A B
    rw [hparent] at hz
    obtain ⟨rfl, rfl, rfl⟩ := hz
    have hA₀ : A ∈ canonicalWords n 0 := by rw [canonicalWords_zero]; exact Set.mem_univ A
    have hB₀ : B ∈ canonicalWords n 0 := by rw [canonicalWords_zero]; exact Set.mem_univ B
    have hreal := (hzero.triangle A hA₀ B hB₀).1
    rw [hparent] at hreal
    obtain ⟨p, q, d₁, d₂, d₃, htri, hp, hq, hcoh, hd₁, hd₂⟩ :=
      exists_rankOne_product_triangle n hn A B hA hB p₀ q₀ X hreal
    refine ⟨(p, q, X, d₁, d₂, d₃), ?_⟩
    exact ⟨htri, ⟨rfl, hp, hq, hcoh⟩, hd₁, hd₂⟩
  choose t ht using hpoint
  let next : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
    fun r A B => if r = 1 then
      if hA : A ∈ canonicalWords n 1 then
        if hB : B ∈ canonicalWords n 1 then t A hA B hB else triangles r A B
      else triangles r A B
    else triangles r A B
  have hnextzero : next 0 = triangles 0 := by
    funext A B
    simp only [next, show (0 : ℕ) ≠ 1 by omega, ite_false]
  have hzeroNext : RankHypotheses m n 0 next := by
    apply hzero.congr_upto
    intro i hi
    have hi₀ : i = 0 := by omega
    subst i
    exact hnextzero.symm
  have htriangle : ∀ A ∈ canonicalWords n 1, ∀ B ∈ canonicalWords n 1,
      let (p, q, X, d₁, d₂, d₃) := next 1 A B
      TriangleRealizes n 1 A B p q X d₁ d₂ d₃ ∧
        (let (p₀, q₀, X₀, e₁, e₂, e₃) := next 0 A B;
          X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
            (d₁ = e₁ → d₂ = e₂ → d₃ = e₃)) := by
    intro A hA B hB
    have hs := ht A hA B hB
    simpa only [next, ite_eq_left rfl, dite_eq_left hA, dite_eq_left hB,
      ite_true, dite_true, show (0 : ℕ) ≠ 1 by omega, ite_false] using And.intro hs.1 hs.2.1
  have hcore := rank_core_hypotheses_one_of_triangle m n hn next htriangle
  have hone : RankHypotheses m n 1 next :=
    { toRankCoreHypotheses := hcore, powers := rank_one_powers_of_core m n hn hcore }
  refine ⟨next, hnextzero, ?_, ?_⟩
  · intro i hi
    by_cases hi₀ : i = 0
    · subst i
      exact hzeroNext
    · have hi₁ : i = 1 := by omega
      subst i
      exact hone
  · intro A hA B hB
    have hs := ht A hA B hB
    simpa only [next, ite_eq_left rfl, dite_eq_left hA, dite_eq_left hB,
      ite_true, dite_true] using And.intro hs.2.2.1 hs.2.2.2

/-- The rank-zero-to-one case of the upstream simultaneous induction, with
its selected-side invariant, holds for every odd exponent. -/
theorem exists_rank_construction_hypotheses_zero_extend (m n : ℕ) (hn : Odd n)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ 0 → RankConstructionHypotheses m n i triangles) :
    ∃ next, (∀ i, i ≤ 0 → next i = triangles i) ∧
      ∀ i, i ≤ 0 + 1 → RankConstructionHypotheses m n i next := by
  obtain ⟨next, hnextzero, hnext, hshape⟩ := exists_rank_hypotheses_one_extend
    m n hn triangles (hprev 0 le_rfl).toRankHypotheses
  refine ⟨next, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hnextzero
  · intro i hi
    exact { toRankHypotheses := hnext i hi, rankOne_sides := fun _ => hshape }

/-- The first two stages of the simultaneous rank construction exist for every
odd exponent. -/
theorem exists_rank_construction_hypotheses_through_one (m n : ℕ) (hn : Odd n) :
    ∃ triangles, ∀ i, i ≤ 1 → RankConstructionHypotheses m n i triangles := by
  obtain ⟨initial, hzero⟩ := exists_rankHypotheses_zero m n
  have hprev : ∀ i, i ≤ 0 → RankConstructionHypotheses m n i initial := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact { toRankHypotheses := hzero, rankOne_sides := fun h => False.elim (by omega) }
  obtain ⟨next, _, hnext⟩ := exists_rank_construction_hypotheses_zero_extend m n hn initial hprev
  exact ⟨next, hnext⟩

end BurnsideX
