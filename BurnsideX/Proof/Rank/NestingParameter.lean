module

public import ART.Primitive
public import ART.Word.RotationPowers

/-!
# Nesting with an explicit repetition parameter

These definitions use the preceding canonical set and relator history as
arguments. They do not import the fixed-fifteen rank construction. The
successor relator set is the literal ART higher-rank membership rule with its
repetition parameter exposed. The sole canonical-language input to its
nesting proof is the preceding rank's periodic extension law.
-/

@[expose] public section

namespace BurnsideX.Proof.Nesting

open ART

def CyclicPowerSubword {m : ℕ} (τ : ℕ) (b a : FreeGroup (Fin m)) : Prop :=
  ∃ i : ℕ, (List.replicate τ b.toWord).flatten <:+: a.toWord.rotate i

def CyclicCanonical {m : ℕ} (τ n : ℕ)
    (C history : Set (FreeGroup (Fin m))) (a : FreeGroup (Fin m)) : Prop :=
  FreeGroup.IsCyclicallyReduced a.toWord ∧
    (∃ A ∈ C, (List.replicate τ a.toWord).flatten <:+: A.toWord) ∧
    ∃ b : FreeGroup (Fin m), ∃ k : ℕ, IsPrimitive b ∧ 0 < k ∧ a = b ^ k ∧
      b ^ n ∉ history

def PeriodicExtension {m : ℕ} (τ n : ℕ)
    (C history : Set (FreeGroup (Fin m))) : Prop :=
  ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∉ history →
    ∀ L₁ R₁ L₂ R₂ : FreeGroup (Fin m),
      FreeGroup.IsReduced
        (L₁.toWord ++ (List.replicate τ a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced
        (L₂.toWord ++ (List.replicate τ a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ τ * R₁ ∈ C → L₂ * a ^ τ * R₂ ∈ C →
      ∀ N, τ ≤ N → L₁ * a ^ N * R₂ ∈ C ∧
        FreeGroup.IsReduced
          (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)

def NextRelators {m : ℕ} (τ n : ℕ)
    (C history : Set (FreeGroup (Fin m))) : Set (FreeGroup (Fin m)) :=
  {w | ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ w = a ^ n ∧
    CyclicCanonical τ n C history (a ^ n) ∧
    ∀ b : FreeGroup (Fin m), IsPrimitive b →
      FreeGroup.IsCyclicallyReduced b.toWord →
      CyclicPowerSubword τ b a → b ^ n ∈ history}

def OneRelators {m : ℕ} (n : ℕ) : Set (FreeGroup (Fin m)) :=
  {w | ∃ a : FreeGroup (Fin m), a.toWord.length = 1 ∧ w = a ^ n}

def OneHistory {m : ℕ} (n : ℕ) : Set (FreeGroup (Fin m)) :=
  {1} ∪ OneRelators n

/-- The rank-two exception excludes every nonempty cyclic nesting root,
before primitive-root extraction in its descent argument. -/
def SecondRelators {m : ℕ} (τ n : ℕ)
    (C : Set (FreeGroup (Fin m))) : Set (FreeGroup (Fin m)) :=
  {w | ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ 1 < a.toWord.length ∧ w = a ^ n ∧
    CyclicCanonical τ n C (OneHistory n) (a ^ n) ∧
    ∀ b : FreeGroup (Fin m), FreeGroup.IsCyclicallyReduced b.toWord → b ≠ 1 →
      ¬CyclicPowerSubword τ b a}

theorem length_repetition {α : Type*} (a : List α) (τ : ℕ) :
    (List.replicate τ a).flatten.length = τ * a.length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id]

theorem two_copies_prefix {α : Type*} (a : List α) {τ : ℕ} (hτ : 2 ≤ τ) :
    a ++ a <+: (List.replicate τ a).flatten := by
  have hp := flatten_replicate_prefix a hτ
  simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil] using hp

theorem CyclicPowerSubword.length_lt {m τ : ℕ} (hτ : 2 ≤ τ)
    {a b : FreeGroup (Fin m)} (hb : IsPrimitive b)
    (hba : CyclicPowerSubword τ b a) : b.toWord.length < a.toWord.length := by
  obtain ⟨i, hsub⟩ := hba
  have hlen : τ * b.toWord.length ≤ a.toWord.length := by
    simpa only [length_repetition, List.length_rotate] using hsub.length_le
  have hpos : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hτ' : 1 < τ := (Nat.lt_succ_self 1).trans_le hτ
  have hstrict : b.toWord.length < τ * b.toWord.length := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hτ' hpos
  exact hstrict.trans_le hlen

theorem CyclicPowerSubword.power_in_double {m τ : ℕ}
    {a b : FreeGroup (Fin m)} (hba : CyclicPowerSubword τ b a) :
    (List.replicate τ b.toWord).flatten <:+: a.toWord ++ a.toWord := by
  obtain ⟨i, hsub⟩ := hba
  let P := a.toWord.take (i % a.toWord.length)
  let Q := a.toWord.drop (i % a.toWord.length)
  have hsplit : P ++ Q = a.toWord := List.take_append_drop _ _
  have hrot : a.toWord.rotate i = Q ++ P := List.rotate_eq_drop_append_take_mod
  have hin : a.toWord.rotate i <:+: a.toWord ++ a.toWord := by
    refine ⟨P, Q, ?_⟩
    rw [hrot]
    calc
      _ = (P ++ Q) ++ (P ++ Q) := by simp only [List.append_assoc]
      _ = _ := by rw [hsplit]
  exact hsub.trans hin

theorem CyclicPowerSubword.transfer {m τ : ℕ} (hτ : 2 ≤ τ)
    {a b : FreeGroup (Fin m)} {W : List (Fin m × Bool)}
    (hba : CyclicPowerSubword τ b a)
    (ha : (List.replicate τ a.toWord).flatten <:+: W) :
    (List.replicate τ b.toWord).flatten <:+: W :=
  (hba.power_in_double.trans (two_copies_prefix a.toWord hτ).isInfix).trans ha

theorem CyclicPowerSubword.trans {m τ : ℕ} (hτ : 2 ≤ τ)
    {a b c : FreeGroup (Fin m)}
    (hcb : CyclicPowerSubword τ c b) (hba : CyclicPowerSubword τ b a) :
    CyclicPowerSubword τ c a := by
  obtain ⟨i, hsub⟩ := hba
  exact ⟨i, hcb.transfer hτ hsub⟩

theorem CyclicPowerSubword.of_pow {m τ k : ℕ} {a b : FreeGroup (Fin m)}
    (hsub : CyclicPowerSubword τ (b ^ k) a)
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord) (hk : 0 < k) :
    CyclicPowerSubword τ b a := by
  obtain ⟨i, hocc⟩ := hsub
  rw [flatten_replicate_word_pow b hbcyc k τ] at hocc
  have hcopies : τ ≤ k * τ := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right τ hk
  exact ⟨i, (flatten_replicate_prefix b.toWord hcopies).isInfix.trans hocc⟩

theorem CyclicPowerSubword.primitive_subperiod {m τ : ℕ}
    {a d : FreeGroup (Fin m)} (hd : d ≠ 1)
    (hdcyc : FreeGroup.IsCyclicallyReduced d.toWord)
    (hsub : CyclicPowerSubword τ d a) :
    ∃ b : FreeGroup (Fin m), IsPrimitive b ∧
      FreeGroup.IsCyclicallyReduced b.toWord ∧ CyclicPowerSubword τ b a := by
  obtain ⟨b, k, hb, hk, hroot⟩ := exists_primitive_root d hd
  have hbcyc := cyclicallyReduced_of_pow b k hk (hroot ▸ hdcyc)
  rw [hroot] at hsub
  exact ⟨b, hb, hbcyc, hsub.of_pow hbcyc hk⟩

theorem cyclicCanonical_of_occurrence {m τ n : ℕ} (hτ : 2 ≤ τ)
    {C history : Set (FreeGroup (Fin m))} {a : FreeGroup (Fin m)}
    (ha : IsPrimitive a) (hnot : a ^ n ∉ history)
    (hocc : ∃ A ∈ C, (List.replicate τ a.toWord).flatten <:+: A.toWord) :
    CyclicCanonical τ n C history a := by
  obtain ⟨A, hA, hsub⟩ := hocc
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord
    ((two_copies_prefix a.toWord hτ).isInfix.trans hsub)
  exact ⟨hcyc, ⟨A, hA, hsub⟩, a, 1, ha, Nat.succ_pos 0, (pow_one a).symm, hnot⟩

theorem CyclicCanonical.subperiod {m τ n : ℕ} (hτ : 2 ≤ τ)
    {C history : Set (FreeGroup (Fin m))} {a b : FreeGroup (Fin m)}
    (ha : CyclicCanonical τ n C history a) (hb : IsPrimitive b)
    (hsub : CyclicPowerSubword τ b a) (hnot : b ^ n ∉ history) :
    CyclicCanonical τ n C history b := by
  obtain ⟨A, hA, hocc⟩ := ha.2.1
  exact cyclicCanonical_of_occurrence hτ hb hnot ⟨A, hA, hsub.transfer hτ hocc⟩

theorem exists_canonical_with_power {m τ n : ℕ}
    {C history : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension τ n C history) (b : FreeGroup (Fin m))
    (hb : IsPrimitive b) (hcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hnot : b ^ n ∉ history)
    (hocc : ∃ A ∈ C, (List.replicate τ b.toWord).flatten <:+: A.toWord)
    (N : ℕ) (hN : τ ≤ N) :
    ∃ A ∈ C, (List.replicate N b.toWord).flatten <:+: A.toWord := by
  obtain ⟨A, hA, L, R, hword⟩ := hocc
  have hred : FreeGroup.IsReduced (L ++ (List.replicate τ b.toWord).flatten ++ R) := by
    rw [hword]
    exact FreeGroup.isReduced_toWord
  have hL : FreeGroup.IsReduced L := hred.left_of_append.left_of_append
  have hR : FreeGroup.IsReduced R := hred.right_of_append
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hL.reduce_eq]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, hR.reduce_eq]
  have hgroup : FreeGroup.mk L * b ^ τ * FreeGroup.mk R = A := by
    simpa only [← word_pow_of_cyclicallyReduced b hcyc τ,
      ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  have hred' : FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate τ b.toWord).flatten ++
        (FreeGroup.mk R).toWord) := by
    rw [hLword, hRword]
    exact hred
  have hmem : FreeGroup.mk L * b ^ τ * FreeGroup.mk R ∈ C := hgroup.symm ▸ hA
  obtain ⟨hnew, hnewred⟩ := hext b hb hnot
    (FreeGroup.mk L) (FreeGroup.mk R) (FreeGroup.mk L) (FreeGroup.mk R)
    hred' hred' hmem hmem N hN
  refine ⟨FreeGroup.mk L * b ^ N * FreeGroup.mk R, hnew, L, R, ?_⟩
  rw [hLword, hRword] at hnewred
  rw [← FreeGroup.mk_toWord (x := b ^ N), word_pow_of_cyclicallyReduced b hcyc N,
    FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk, hnewred.reduce_eq]

theorem CyclicCanonical.pow {m τ n : ℕ}
    {C history : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension τ n C history) {a : FreeGroup (Fin m)}
    (ha : CyclicCanonical τ n C history a) (k : ℕ) (hk : 0 < k) :
    CyclicCanonical τ n C history (a ^ k) := by
  obtain ⟨hacyc, ⟨A, hA, hocc⟩, b, l, hb, hl, hroot, hnot⟩ := ha
  have hbcyc := cyclicallyReduced_of_pow b l hl (hroot ▸ hacyc)
  have hpowcyc : FreeGroup.IsCyclicallyReduced (a ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc k]
    exact hacyc.flatten_replicate k
  have hbaseWord : (List.replicate τ a.toWord).flatten =
      (List.replicate (l * τ) b.toWord).flatten := by
    rw [hroot, flatten_replicate_word_pow b hbcyc l τ]
  have hbaseCount : τ ≤ l * τ := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right τ hl
  have hpref := flatten_replicate_prefix b.toWord hbaseCount
  rw [← hbaseWord] at hpref
  have hnewCount : τ ≤ l * k * τ := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right τ (Nat.mul_pos hl hk)
  obtain ⟨B, hB, hBsub⟩ := exists_canonical_with_power hext b hb hbcyc hnot
    ⟨A, hA, hpref.isInfix.trans hocc⟩ (l * k * τ) hnewCount
  have hnewWord : (List.replicate τ (a ^ k).toWord).flatten =
      (List.replicate (l * k * τ) b.toWord).flatten := by
    rw [hroot, ← pow_mul, flatten_replicate_word_pow b hbcyc (l * k) τ]
  refine ⟨hpowcyc, ⟨B, hB, ?_⟩, b, l * k, hb, Nat.mul_pos hl hk, ?_, hnot⟩
  · rw [hnewWord]
    exact hBsub
  · rw [hroot, pow_mul]

/-- The higher-rank nesting alternative. This is well-founded induction on
the actual reduced-word length, over the explicit successor relator set. -/
theorem exists_next_relator_cyclicPowerSubword {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n)
    {C history : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension τ n C history)
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical τ n C history x)
    (hnot : x ^ n ∉ history ∪ NextRelators τ n C history) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      a ^ n ∈ NextRelators τ n C history ∧ CyclicPowerSubword τ a x := by
  suffices h : ∀ L : ℕ, ∀ x : FreeGroup (Fin m), x.toWord.length = L →
      IsPrimitive x → CyclicCanonical τ n C history x →
      x ^ n ∉ history ∪ NextRelators τ n C history →
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
        FreeGroup.IsCyclicallyReduced a.toWord ∧
        a ^ n ∈ NextRelators τ n C history ∧ CyclicPowerSubword τ a x from
    h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hlen hx hcan hnot
    by_contra hno
    apply hnot
    apply Or.inr
    refine ⟨x, hx, rfl, hcan.pow hext n hn, ?_⟩
    intro b hb hbcyc hsub
    by_cases hearly : b ^ n ∈ history
    · exact hearly
    · apply False.elim
      have hbcan := hcan.subperiod hτ hb hsub hearly
      by_cases hbnew : b ^ n ∈ NextRelators τ n C history
      · exact hno ⟨b, hb, hbcyc, hbnew, hsub⟩
      · have hbnot : b ^ n ∉ history ∪ NextRelators τ n C history :=
          fun h => h.elim hearly hbnew
        have hshort : b.toWord.length < L := by
          rw [← hlen]
          exact hsub.length_lt hτ hb
        obtain ⟨a, ha, hacyc, harel, hab⟩ :=
          ih b.toWord.length hshort b rfl hb hbcan hbnot
        exact hno ⟨a, ha, hacyc, harel, hab.trans hτ hsub⟩

/-- The native fourteen-copy specialization has no fixed-fifteen predicates
and no exponent-cutoff premise. It consumes only the preceding stage's IH 11. -/
theorem exists_next_relator_cyclicPowerSubword_fourteen {m n : ℕ} (hn : 0 < n)
    {C history : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension 14 n C history)
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical 14 n C history x)
    (hnot : x ^ n ∉ history ∪ NextRelators 14 n C history) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      a ^ n ∈ NextRelators 14 n C history ∧ CyclicPowerSubword 14 a x :=
  exists_next_relator_cyclicPowerSubword (Nat.le_add_right 2 12) hn hext x hx hcan hnot

theorem primitive_power_ne_one {m n : ℕ} (hn : 0 < n)
    {a : FreeGroup (Fin m)} (ha : IsPrimitive a) : a ^ n ≠ 1 := by
  intro h
  have heq : a ^ n = (1 : FreeGroup (Fin m)) ^ n := h.trans (one_pow n).symm
  exact ha.ne_one (pow_left_injective (Nat.ne_of_gt hn) heq)

/-- The exceptional rank-two descent is also on actual word length. The
terminal period can be a one-letter root or a root of the second relator set. -/
theorem exists_second_relator_cyclicPowerSubword {m τ n : ℕ}
    (hτ : 2 ≤ τ) (hn : 0 < n) {C : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension τ n C (OneHistory n))
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical τ n C (OneHistory n) x)
    (hnot : x ^ n ∉ OneRelators n ∪ SecondRelators τ n C) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ OneRelators n ∨ a ^ n ∈ SecondRelators τ n C) ∧
      CyclicPowerSubword τ a x := by
  suffices h : ∀ L : ℕ, ∀ x : FreeGroup (Fin m), x.toWord.length = L →
      IsPrimitive x → CyclicCanonical τ n C (OneHistory n) x →
      x ^ n ∉ OneRelators n ∪ SecondRelators τ n C →
      ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
        FreeGroup.IsCyclicallyReduced a.toWord ∧
        (a ^ n ∈ OneRelators n ∨ a ^ n ∈ SecondRelators τ n C) ∧
        CyclicPowerSubword τ a x from
    h x.toWord.length x rfl hx hcan hnot
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hlen hx hcan hnot
    have hxpos : 0 < x.toWord.length := List.length_pos_iff.mpr
      (fun h => hx.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have hxne : x.toWord.length ≠ 1 :=
      fun h => hnot (Or.inl ⟨x, h, rfl⟩)
    have hxlong : 1 < x.toWord.length := lt_of_le_of_ne hxpos hxne.symm
    by_contra hno
    apply hnot
    apply Or.inr
    refine ⟨x, hx, hxlong, rfl, hcan.pow hext n hn, ?_⟩
    intro d hdcyc hd hsub
    obtain ⟨b, hb, hbcyc, hbx⟩ := hsub.primitive_subperiod hd hdcyc
    have hbnotOne : b ^ n ∉ OneRelators n :=
      fun h => hno ⟨b, hb, hbcyc, Or.inl h, hbx⟩
    have hbnotSecond : b ^ n ∉ SecondRelators τ n C :=
      fun h => hno ⟨b, hb, hbcyc, Or.inr h, hbx⟩
    have hbnotHistory : b ^ n ∉ OneHistory n := by
      intro h
      rcases h with hzero | hone
      · exact primitive_power_ne_one hn hb (Set.mem_singleton_iff.mp hzero)
      · exact hbnotOne hone
    have hbcan := hcan.subperiod hτ hb hbx hbnotHistory
    have hbnot : b ^ n ∉ OneRelators n ∪ SecondRelators τ n C :=
      fun h => h.elim hbnotOne hbnotSecond
    have hshort : b.toWord.length < L := by
      rw [← hlen]
      exact hbx.length_lt hτ hb
    obtain ⟨a, ha, hacyc, harel, hab⟩ :=
      ih b.toWord.length hshort b rfl hb hbcan hbnot
    exact hno ⟨a, ha, hacyc, harel, hab.trans hτ hbx⟩

theorem CyclicCanonical.primitive_power_absent {m τ n : ℕ} (hn : 0 < n)
    {C history : Set (FreeGroup (Fin m))} {a : FreeGroup (Fin m)}
    (ha : IsPrimitive a) (hcan : CyclicCanonical τ n C history (a ^ n)) :
    a ^ n ∉ history := by
  obtain ⟨b, k, hb, hk, hroot, hnot⟩ := hcan.2.2
  have hab : a = b := ha.eq_of_pow_eq_pow hb hn hk hroot
  exact hab ▸ hnot

theorem next_relator_absent_previous {m τ n : ℕ} (hn : 0 < n)
    {C history : Set (FreeGroup (Fin m))} {w : FreeGroup (Fin m)}
    (hw : w ∈ NextRelators τ n C history) : w ∉ history := by
  obtain ⟨a, ha, rfl, hcan, _⟩ := hw
  exact hcan.primitive_power_absent hn ha

theorem next_relators_disjoint_previous {m τ n : ℕ} (hn : 0 < n)
    (C history : Set (FreeGroup (Fin m))) :
    Disjoint history (NextRelators τ n C history) :=
  Set.disjoint_left.mpr (fun _ hOld hNew => next_relator_absent_previous hn hNew hOld)

theorem pow_mem_nextRelators_iff {m τ n : ℕ} (hn : 0 < n)
    (C history : Set (FreeGroup (Fin m))) (a : FreeGroup (Fin m)) :
    a ^ n ∈ NextRelators τ n C history ↔ IsPrimitive a ∧
      CyclicCanonical τ n C history (a ^ n) ∧
      ∀ b : FreeGroup (Fin m), IsPrimitive b →
        FreeGroup.IsCyclicallyReduced b.toWord →
        CyclicPowerSubword τ b a → b ^ n ∈ history := by
  constructor
  · rintro ⟨b, hb, hpow, hcan, hperiods⟩
    have hab : a = b := pow_left_injective (Nat.ne_of_gt hn) hpow
    exact hab ▸ ⟨hb, hcan, hperiods⟩
  · rintro ⟨ha, hcan, hperiods⟩
    exact ⟨a, ha, rfl, hcan, hperiods⟩

theorem next_relator_roots_do_not_nest {m τ n : ℕ} (hn : 0 < n)
    {C history : Set (FreeGroup (Fin m))} {a b : FreeGroup (Fin m)}
    (ha : a ^ n ∈ NextRelators τ n C history)
    (hb : b ^ n ∈ NextRelators τ n C history) : ¬CyclicPowerSubword τ a b := by
  obtain ⟨haprim, hacan, _⟩ := (pow_mem_nextRelators_iff hn C history a).mp ha
  obtain ⟨_, _, hperiods⟩ := (pow_mem_nextRelators_iff hn C history b).mp hb
  have hacyc := cyclicallyReduced_of_pow a n hn hacan.1
  exact fun h => next_relator_absent_previous hn ha (hperiods a haprim hacyc h)

/-- Fine--Wilf supplies the same-rank bound for every explicit nesting
parameter. In particular fourteen-copy nonnesting gives the factor fifteen. -/
theorem smallCancellation_of_no_nesting {m τ n : ℕ}
    (hτ : 1 ≤ τ) (hn : τ ≤ n) (x y : FreeGroup (Fin m))
    (hx : IsPrimitive x) (hy : IsPrimitive y)
    (hxcyc : FreeGroup.IsCyclicallyReduced x.toWord)
    (hycyc : FreeGroup.IsCyclicallyReduced y.toWord) (hxy : x ≠ y)
    (hlenxy : x.toWord.length ≤ y.toWord.length)
    (hno : ¬(List.replicate τ x.toWord).flatten <:+: y.toWord)
    (c : List (Fin m × Bool))
    (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < min ((τ + 1) * x.toWord.length) (2 * y.toWord.length) := by
  have hnpos : 0 < n := hτ.trans hn
  have hcommon := common_prefix_length_lt_of_distinct_primitives x y hx hy hxcyc hycyc hxy
    n hnpos c hcx hcy
  have hsum : c.length < x.toWord.length + y.toWord.length :=
    hcommon.trans_le (Nat.sub_le _ _)
  have htwo : c.length < 2 * y.toWord.length := by
    rw [two_mul]
    exact hsum.trans_le (Nat.add_le_add_right hlenxy _)
  have hsmall : c.length < (τ + 1) * x.toWord.length := by
    apply Nat.lt_of_not_ge
    intro hlen
    have hwordlen : τ * x.toWord.length ≤ y.toWord.length := by
      have h := hlen.trans_lt hsum
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm x.toWord.length y.toWord.length] at h
      exact (Nat.lt_of_add_lt_add_right h).le
    have hclen : τ * x.toWord.length ≤ c.length :=
      (Nat.mul_le_mul_right x.toWord.length (Nat.le_succ τ)).trans hlen
    have hxpref : (List.replicate τ x.toWord).flatten <+: (x ^ n).toWord := by
      rw [word_pow_of_cyclicallyReduced x hxcyc n]
      exact flatten_replicate_prefix _ hn
    have hxc : (List.replicate τ x.toWord).flatten <+: c :=
      List.prefix_of_prefix_length_le hxpref hcx
        (by simpa only [length_repetition] using hclen)
    have hypref : y.toWord <+: (y ^ n).toWord := by
      rw [word_pow_of_cyclicallyReduced y hycyc n]
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using flatten_replicate_prefix y.toWord hnpos
    exact hno (List.prefix_of_prefix_length_le (hxc.trans hcy) hypref
      (by simpa only [length_repetition] using hwordlen)).isInfix
  exact lt_min hsmall htwo

theorem next_relators_same_rank_smallCancellation {m τ n : ℕ}
    (hτ : 1 ≤ τ) (hn : τ ≤ n) {C history : Set (FreeGroup (Fin m))}
    (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ NextRelators τ n C history)
    (hy : y ^ n ∈ NextRelators τ n C history)
    (hxy : x ≠ y) (hlenxy : x.toWord.length ≤ y.toWord.length)
    (c : List (Fin m × Bool))
    (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < min ((τ + 1) * x.toWord.length) (2 * y.toWord.length) := by
  have hnpos : 0 < n := hτ.trans hn
  obtain ⟨hxprim, hxcan, _⟩ := (pow_mem_nextRelators_iff hnpos C history x).mp hx
  obtain ⟨hyprim, hycan, _⟩ := (pow_mem_nextRelators_iff hnpos C history y).mp hy
  apply smallCancellation_of_no_nesting hτ hn x y hxprim hyprim
    (cyclicallyReduced_of_pow x n hnpos hxcan.1)
    (cyclicallyReduced_of_pow y n hnpos hycan.1) hxy hlenxy ?_ c hcx hcy
  intro hsub
  apply next_relator_roots_do_not_nest hnpos hx hy
  exact ⟨0, by simpa only [List.rotate_zero] using hsub⟩

theorem pow_mem_secondRelators_iff {m τ n : ℕ} (hn : 0 < n)
    (C : Set (FreeGroup (Fin m))) (a : FreeGroup (Fin m)) :
    a ^ n ∈ SecondRelators τ n C ↔ IsPrimitive a ∧ 1 < a.toWord.length ∧
      CyclicCanonical τ n C (OneHistory n) (a ^ n) ∧
      ∀ b : FreeGroup (Fin m), FreeGroup.IsCyclicallyReduced b.toWord → b ≠ 1 →
        ¬CyclicPowerSubword τ b a := by
  constructor
  · rintro ⟨b, hb, hblen, hpow, hcan, hperiods⟩
    have hab : a = b := pow_left_injective (Nat.ne_of_gt hn) hpow
    exact hab ▸ ⟨hb, hblen, hcan, hperiods⟩
  · rintro ⟨ha, hlen, hcan, hperiods⟩
    exact ⟨a, ha, hlen, rfl, hcan, hperiods⟩

theorem second_relator_absent_previous {m τ n : ℕ} (hn : 0 < n)
    {C : Set (FreeGroup (Fin m))} {w : FreeGroup (Fin m)}
    (hw : w ∈ SecondRelators τ n C) : w ∉ OneHistory n := by
  obtain ⟨a, ha, _, rfl, hcan, _⟩ := hw
  exact hcan.primitive_power_absent hn ha

theorem second_relators_same_rank_smallCancellation {m τ n : ℕ}
    (hτ : 1 ≤ τ) (hn : τ ≤ n) {C : Set (FreeGroup (Fin m))}
    (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ SecondRelators τ n C)
    (hy : y ^ n ∈ SecondRelators τ n C)
    (hxy : x ≠ y) (hlenxy : x.toWord.length ≤ y.toWord.length)
    (c : List (Fin m × Bool))
    (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < min ((τ + 1) * x.toWord.length) (2 * y.toWord.length) := by
  have hnpos : 0 < n := hτ.trans hn
  obtain ⟨hxprim, _, hxcan, _⟩ := (pow_mem_secondRelators_iff hnpos C x).mp hx
  obtain ⟨hyprim, _, hycan, hynest⟩ := (pow_mem_secondRelators_iff hnpos C y).mp hy
  have hxcyc := cyclicallyReduced_of_pow x n hnpos hxcan.1
  apply smallCancellation_of_no_nesting hτ hn x y hxprim hyprim hxcyc
    (cyclicallyReduced_of_pow y n hnpos hycan.1) hxy hlenxy ?_ c hcx hcy
  intro hsub
  apply hynest x hxcyc hxprim.ne_one
  exact ⟨0, by simpa only [List.rotate_zero] using hsub⟩

theorem exists_second_relator_cyclicPowerSubword_fourteen {m n : ℕ}
    (hn : 0 < n) {C : Set (FreeGroup (Fin m))}
    (hext : PeriodicExtension 14 n C (OneHistory n))
    (x : FreeGroup (Fin m)) (hx : IsPrimitive x)
    (hcan : CyclicCanonical 14 n C (OneHistory n) x)
    (hnot : x ^ n ∉ OneRelators n ∪ SecondRelators 14 n C) :
    ∃ a : FreeGroup (Fin m), IsPrimitive a ∧
      FreeGroup.IsCyclicallyReduced a.toWord ∧
      (a ^ n ∈ OneRelators n ∨ a ^ n ∈ SecondRelators 14 n C) ∧
      CyclicPowerSubword 14 a x :=
  exists_second_relator_cyclicPowerSubword (Nat.le_add_right 2 12) hn hext x hx hcan hnot

theorem next_relators_same_rank_smallCancellation_fourteen {m n : ℕ}
    (hn : 14 ≤ n) {C history : Set (FreeGroup (Fin m))}
    (x y : FreeGroup (Fin m))
    (hx : x ^ n ∈ NextRelators 14 n C history)
    (hy : y ^ n ∈ NextRelators 14 n C history)
    (hxy : x ≠ y) (hlenxy : x.toWord.length ≤ y.toWord.length)
    (c : List (Fin m × Bool))
    (hcx : c <+: (x ^ n).toWord) (hcy : c <+: (y ^ n).toWord) :
    c.length < min (15 * x.toWord.length) (2 * y.toWord.length) :=
  next_relators_same_rank_smallCancellation (Nat.le_add_right 1 13) hn x y
    hx hy hxy hlenxy c hcx hcy

end BurnsideX.Proof.Nesting
