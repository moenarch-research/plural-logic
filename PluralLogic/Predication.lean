/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import PluralLogic.Basic

/-!
# Distributive, collective and cumulative predication

A plural predicate is modelled by the pluralities of which it is true, `P : Plurality M → Prop`.

* `Distributive P`: `P` is true of some things iff it is true of each of them. "Are asleep" is such
  a predicate. `Collective P` means that `P` is not distributive.
* `Cumulative P`: if `P` is true of the `xx`, of the `yy` and so on, then of all of them together.
* `each P`: the distributive reading, "each of `xx` is `P`".
* `covered P`: the cover reading, "`xx` consist of `P`s, which may overlap". This is the closure of
  `P` under sums, which linguists write `*P`.

The readings are related as follows.

* `distributive_iff`: a predicate is distributive iff it is cumulative and passes from pluralities
  to those among them.
* `distributive_iff_each_eq`, `cumulative_iff_covered_eq`: the distributive predicates are the fixed
  points of `each`, the cumulative ones those of `covered`.
* `covered_le_iff`: `covered P` is the least cumulative predicate that is true of all `P`s.
* `cumulative_iff_union`: in a finite domain it is enough to put two pluralities together.
  `not_cumulative_finite` shows that this fails for infinitely many things.

For relations, `cumulate R` is the cumulative reading of "three boys invited four girls": each boy
invited a girl, and each girl was invited by a boy. `covered₂` allows groups on both sides.
`covered₂_single` says that the first is the special case where all groups have one member.
`covered₂_le_iff` says that `covered₂ R` is the least relation above `R` that is closed under
putting pairs together, which linguists write `**R`.

## References

* Ø. Linnebo, *Plural Quantification*, Stanford Encyclopedia of Philosophy, § 1.1
* G. Link, *The Logical Analysis of Plurals and Mass Terms* (1983)
* R. Scha, *Distributive, Collective and Cumulative Quantification* (1981)
* R. Schwarzschild, *Pluralities* (1996), on covers
* N. Haslinger, E. Rosina, M. Roszkowski, V. Schmitt and V. Wurm, *Cumulation Cross-Linguistically*,
  § 2, for the operators `*` and `**`
-/

@[expose] public section

namespace PluralLogic

variable {M N : Type*} {P Q : Plurality M → Prop} {X Y : Plurality M}

/-! ### Covers -/

/-- `C` is a *cover* of `X`: together, the pluralities in `C` are `X`. They may overlap. -/
def IsCover (C : Set (Plurality M)) (X : Plurality M) : Prop := ⋃ Y ∈ C, Y.1 = X.1

/-- `C` covers `X` iff its members are among `X` and each one of `X` is in a member. -/
theorem isCover_iff {C : Set (Plurality M)} :
    IsCover C X ↔ (∀ Y ∈ C, Y ≤ X) ∧ ∀ a ∈ X.1, ∃ Y ∈ C, a ∈ Y.1 := by
  rw [IsCover, Set.Subset.antisymm_iff, Set.iUnion₂_subset_iff]
  refine and_congr .rfl (forall₂_congr fun a _ => ?_)
  simp

/-- A cover is not empty. -/
theorem IsCover.nonempty {C : Set (Plurality M)} (h : IsCover C X) : C.Nonempty :=
  let ⟨a, ha⟩ := X.2; let ⟨Y, hY, _⟩ := (isCover_iff.mp h).2 a ha; ⟨Y, hY⟩

/-- Some things are a cover of themselves. -/
theorem isCover_self (X : Plurality M) : IsCover {X} X := by simp [IsCover]

/-- The one-membered pluralities among `X` cover `X`. -/
theorem isCover_single (X : Plurality M) : IsCover (Plurality.single '' X.1) X := by
  rw [IsCover, Set.biUnion_image]
  exact Set.biUnion_of_singleton X.1

/-- Two pluralities cover what they form together. -/
theorem isCover_pair (X Y : Plurality M) : IsCover {X, Y} (X.union Y) := by
  simp [IsCover, Plurality.union]

/-! ### Properties of predicates -/

/-- `P` is *distributive*: it is true of some things iff it is true of each of them. -/
def Distributive (P : Plurality M → Prop) : Prop := ∀ X, P X ↔ ∀ a ∈ X.1, P (.single a)

/-- `P` is *collective*: it is not distributive. -/
def Collective (P : Plurality M → Prop) : Prop := ¬ Distributive P

/-- `P` is *cumulative*: if `P` is true of all parts of a cover, then of the whole. -/
def Cumulative (P : Plurality M → Prop) : Prop :=
  ∀ (C : Set (Plurality M)) (X : Plurality M), IsCover C X → (∀ Y ∈ C, P Y) → P X

/-- `P` passes from some things to any things among them. -/
def Divisive (P : Plurality M → Prop) : Prop := ∀ X Y : Plurality M, Y ≤ X → P X → P Y

/-- **Distributive means cumulative and divisive.** -/
theorem distributive_iff : Distributive P ↔ Cumulative P ∧ Divisive P := by
  constructor
  · refine fun h => ⟨fun C X hC hP => (h X).mpr fun a ha => ?_, fun X Y hYX hX => ?_⟩
    · obtain ⟨Y, hY, haY⟩ := (isCover_iff.mp hC).2 a ha
      exact (h Y).mp (hP Y hY) a haY
    · exact (h Y).mpr fun a ha => (h X).mp hX a (hYX ha)
  · rintro ⟨hc, hd⟩ X
    refine ⟨fun hX a ha => hd X _ (Set.singleton_subset_iff.mpr ha) hX, fun h => ?_⟩
    exact hc _ X (isCover_single X) (Set.forall_mem_image.mpr h)

/-- In a finite domain, `P` is cumulative iff it passes from two pluralities to both together. -/
theorem cumulative_iff_union [Finite M] :
    Cumulative P ↔ ∀ X Y, P X → P Y → P (X.union Y) := by
  refine ⟨fun h X Y hX hY => h _ _ (isCover_pair X Y) (by simp [hX, hY]), fun h C X hC hP => ?_⟩
  have key : ∀ (C : Set (Plurality M)) (_ : C.Finite), (∀ Y ∈ C, P Y) → C.Nonempty →
      ∃ Z, IsCover C Z ∧ P Z := by
    intro C hfin
    induction C, hfin using Set.Finite.induction_on with
    | empty => exact fun _ h => (Set.not_nonempty_empty h).elim
    | @insert Y C _ _ ih =>
      intro hP _
      rcases C.eq_empty_or_nonempty with rfl | hC
      · exact ⟨Y, by simp [IsCover], hP Y (by simp)⟩
      · obtain ⟨Z, hZ, hPZ⟩ := ih (fun Z hZ => hP Z (.inr hZ)) hC
        refine ⟨Y.union Z, ?_, h _ _ (hP Y (.inl rfl)) hPZ⟩
        rw [IsCover, Set.biUnion_insert, hZ]
        rfl
  obtain ⟨Z, hZ, hPZ⟩ := key C C.toFinite hP hC.nonempty
  rwa [Subtype.ext (hZ.symm.trans hC)] at hPZ

/-- "Are finitely many" passes from two pluralities to both together, but in an infinite domain it
is not cumulative. -/
theorem not_cumulative_finite [Infinite M] :
    (∀ X Y : Plurality M, X.1.Finite → Y.1.Finite → (X.union Y).1.Finite) ∧
      ¬ Cumulative fun X : Plurality M => X.1.Finite := by
  refine ⟨fun X Y hX hY => hX.union hY, fun h => ?_⟩
  refine Set.infinite_univ (h _ (.all M) (isCover_single _) ?_)
  exact Set.forall_mem_image.mpr fun a _ => Set.finite_singleton a

/-! ### Readings -/

/-- The *distributive reading*: each of `X` is `P`. -/
def each (P : Plurality M → Prop) (X : Plurality M) : Prop := ∀ a ∈ X.1, P (.single a)

/-- The *cover reading*: some cover of `X` consists of `P`s. -/
def covered (P : Plurality M → Prop) (X : Plurality M) : Prop := ∃ C, IsCover C X ∧ ∀ Y ∈ C, P Y

theorem each_single {a : M} : each P (.single a) ↔ P (.single a) := by simp [each, Plurality.single]

/-- The distributive reading is distributive. -/
theorem distributive_each (P : Plurality M → Prop) : Distributive (each P) := fun X => by
  simp only [each_single]
  rfl

/-- The distributive predicates are those that do not change under the distributive reading. -/
theorem distributive_iff_each_eq : Distributive P ↔ each P = P :=
  ⟨fun h => funext fun X => propext (h X).symm, fun h => h ▸ distributive_each P⟩

/-- The cover reading, without covers: each of `X` belongs to a `P` among `X`. -/
theorem covered_iff : covered P X ↔ ∀ a ∈ X.1, ∃ Y ≤ X, a ∈ Y.1 ∧ P Y := by
  constructor
  · rintro ⟨C, hC, hP⟩ a ha
    obtain ⟨Y, hY, haY⟩ := (isCover_iff.mp hC).2 a ha
    exact ⟨Y, (isCover_iff.mp hC).1 Y hY, haY, hP Y hY⟩
  · refine fun h => ⟨{Y | Y ≤ X ∧ P Y}, isCover_iff.mpr ⟨fun Y hY => hY.1, fun a ha => ?_⟩,
      fun Y hY => hY.2⟩
    obtain ⟨Y, hY, haY, hPY⟩ := h a ha
    exact ⟨Y, ⟨hY, hPY⟩, haY⟩

/-- The collective reading implies the cover reading. -/
theorem le_covered (P : Plurality M → Prop) : P ≤ covered P :=
  fun X hX => ⟨{X}, isCover_self X, by simpa using hX⟩

/-- The distributive reading implies the cover reading. -/
theorem each_le_covered (P : Plurality M → Prop) : each P ≤ covered P :=
  fun X hX => ⟨_, isCover_single X, Set.forall_mem_image.mpr hX⟩

/-- The cover reading preserves implications between predicates. -/
theorem covered_mono (h : P ≤ Q) : covered P ≤ covered Q :=
  fun _ ⟨C, hC, hP⟩ => ⟨C, hC, fun Y hY => h Y (hP Y hY)⟩

/-- The cover reading is cumulative. -/
theorem cumulative_covered (P : Plurality M → Prop) : Cumulative (covered P) := by
  intro C X hC hP
  refine covered_iff.mpr fun a ha => ?_
  obtain ⟨Y, hY, haY⟩ := (isCover_iff.mp hC).2 a ha
  obtain ⟨Z, hZ, haZ, hPZ⟩ := covered_iff.mp (hP Y hY) a haY
  exact ⟨Z, hZ.trans ((isCover_iff.mp hC).1 Y hY), haZ, hPZ⟩

/-- **The cover reading is the least cumulative predicate above `P`.** -/
theorem covered_le_iff (hQ : Cumulative Q) : covered P ≤ Q ↔ P ≤ Q :=
  ⟨(le_covered P).trans, fun h X ⟨C, hC, hP⟩ => hQ C X hC fun Y hY => h Y (hP Y hY)⟩

/-- The cumulative predicates are those that do not change under the cover reading. -/
theorem cumulative_iff_covered_eq : Cumulative P ↔ covered P = P :=
  ⟨fun h => le_antisymm ((covered_le_iff h).mpr le_rfl) (le_covered P),
    fun h => h ▸ cumulative_covered P⟩

/-- For a distributive predicate, all readings agree. -/
theorem Distributive.covered_eq_each (h : Distributive P) : covered P = each P :=
  (cumulative_iff_covered_eq.mp (distributive_iff.mp h).1).trans
    (distributive_iff_each_eq.mp h).symm

/-- If `P` is only true of single things, then the cover reading is the distributive one. -/
theorem covered_eq_each_of_single (h : ∀ X, P X → ∃ a, X = .single a) : covered P = each P := by
  refine le_antisymm (fun X hX a ha => ?_) (each_le_covered P)
  obtain ⟨Y, -, haY, hPY⟩ := covered_iff.mp hX a ha
  obtain ⟨b, rfl⟩ := h Y hPY
  obtain rfl : a = b := haY
  exact hPY

/-! ### Relations between pluralities -/

/-- The *cumulative reading* of a relation between things: each of `X` has `R` to one of `Y`, and to
each of `Y` one of `X` has `R`. -/
def cumulate (R : M → N → Prop) (X : Plurality M) (Y : Plurality N) : Prop :=
  (∀ a ∈ X.1, ∃ b ∈ Y.1, R a b) ∧ ∀ b ∈ Y.1, ∃ a ∈ X.1, R a b

/-- The cover reading of a relation between pluralities: there are pairs of pluralities that stand
in the relation `R`, their left sides are together `X`, and their right sides are together `Y`. -/
def covered₂ (R : Plurality M → Plurality N → Prop) (X : Plurality M) (Y : Plurality N) : Prop :=
  ∃ C : Set (Plurality M × Plurality N),
    IsCover (Prod.fst '' C) X ∧ IsCover (Prod.snd '' C) Y ∧ ∀ c ∈ C, R c.1 c.2

/-- `R` is closed under putting pairs together: if all pairs in `C` stand in the relation `R`, then
so do all left sides together and all right sides together. -/
def Cumulative₂ (R : Plurality M → Plurality N → Prop) : Prop :=
  ∀ (C : Set (Plurality M × Plurality N)) (X : Plurality M) (Y : Plurality N),
    IsCover (Prod.fst '' C) X → IsCover (Prod.snd '' C) Y → (∀ c ∈ C, R c.1 c.2) → R X Y

/-- The relation itself implies its cover reading. -/
theorem le_covered₂ (R : Plurality M → Plurality N → Prop) : R ≤ covered₂ R := fun X Y h =>
  ⟨{(X, Y)}, by simpa using isCover_self X, by simpa using isCover_self Y, by simpa using h⟩

/-- The cover reading is closed under putting pairs together. -/
theorem cumulative₂_covered₂ (R : Plurality M → Plurality N → Prop) :
    Cumulative₂ (covered₂ R) := by
  intro C X Y hX hY hC
  rw [isCover_iff] at hX hY
  refine ⟨{d | R d.1 d.2 ∧ d.1 ≤ X ∧ d.2 ≤ Y}, isCover_iff.mpr ⟨?_, fun a ha => ?_⟩,
    isCover_iff.mpr ⟨?_, fun b hb => ?_⟩, fun d hd => hd.1⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact hd.2.1
  · obtain ⟨_, ⟨c, hc, rfl⟩, hac⟩ := hX.2 a ha
    obtain ⟨E, hE₁, hE₂, hE⟩ := hC c hc
    rw [isCover_iff] at hE₁ hE₂
    obtain ⟨_, ⟨d, hd, rfl⟩, had⟩ := hE₁.2 a hac
    exact ⟨d.1, ⟨d, ⟨hE d hd, (hE₁.1 _ ⟨d, hd, rfl⟩).trans (hX.1 _ ⟨c, hc, rfl⟩),
      (hE₂.1 _ ⟨d, hd, rfl⟩).trans (hY.1 _ ⟨c, hc, rfl⟩)⟩, rfl⟩, had⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact hd.2.2
  · obtain ⟨_, ⟨c, hc, rfl⟩, hbc⟩ := hY.2 b hb
    obtain ⟨E, hE₁, hE₂, hE⟩ := hC c hc
    rw [isCover_iff] at hE₁ hE₂
    obtain ⟨_, ⟨d, hd, rfl⟩, hbd⟩ := hE₂.2 b hbc
    exact ⟨d.2, ⟨d, ⟨hE d hd, (hE₁.1 _ ⟨d, hd, rfl⟩).trans (hX.1 _ ⟨c, hc, rfl⟩),
      (hE₂.1 _ ⟨d, hd, rfl⟩).trans (hY.1 _ ⟨c, hc, rfl⟩)⟩, rfl⟩, hbd⟩

/-- `covered₂ R` is the least relation above `R` that is closed under putting pairs together. -/
theorem covered₂_le_iff {R S : Plurality M → Plurality N → Prop} (hS : Cumulative₂ S) :
    covered₂ R ≤ S ↔ R ≤ S :=
  ⟨(le_covered₂ R).trans, fun h X Y ⟨C, hX, hY, hC⟩ => hS C X Y hX hY fun c hc => h _ _ (hC c hc)⟩

/-- **The cumulative reading is the cover reading with one-membered groups on both sides.** -/
theorem covered₂_single (R : M → N → Prop) (X : Plurality M) (Y : Plurality N) :
    covered₂ (fun X Y => ∃ a b, X = .single a ∧ Y = .single b ∧ R a b) X Y ↔ cumulate R X Y := by
  constructor
  · rintro ⟨C, hX, hY, hR⟩
    rw [isCover_iff] at hX hY
    constructor
    · intro a ha
      obtain ⟨_, ⟨c, hc, rfl⟩, hac⟩ := hX.2 a ha
      obtain ⟨a', b, h₁, h₂, hab⟩ := hR c hc
      obtain rfl : a = a' := by simpa [h₁, Plurality.single] using hac
      exact ⟨b, hY.1 _ ⟨c, hc, rfl⟩ (by simp [h₂, Plurality.single]), hab⟩
    · intro b hb
      obtain ⟨_, ⟨c, hc, rfl⟩, hbc⟩ := hY.2 b hb
      obtain ⟨a, b', h₁, h₂, hab⟩ := hR c hc
      obtain rfl : b = b' := by simpa [h₂, Plurality.single] using hbc
      exact ⟨a, hX.1 _ ⟨c, hc, rfl⟩ (by simp [h₁, Plurality.single]), hab⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨{c | ∃ a ∈ X.1, ∃ b ∈ Y.1, R a b ∧ c = (.single a, .single b)},
      isCover_iff.mpr ⟨?_, fun a ha => ?_⟩, isCover_iff.mpr ⟨?_, fun b hb => ?_⟩, ?_⟩
    · rintro _ ⟨_, ⟨a, ha, b, hb, -, rfl⟩, rfl⟩
      exact Set.singleton_subset_iff.mpr ha
    · obtain ⟨b, hb, hab⟩ := h₁ a ha
      exact ⟨_, ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨a, ha, b, hb, -, rfl⟩, rfl⟩
      exact Set.singleton_subset_iff.mpr hb
    · obtain ⟨a, ha, hab⟩ := h₂ b hb
      exact ⟨_, ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩, rfl⟩
    · rintro _ ⟨a, -, b, -, hab, rfl⟩
      exact ⟨a, b, rfl, rfl, hab⟩

/-- If each of `X` has `R` to each of `Y`, then `X` and `Y` also stand in the cumulative reading. -/
theorem cumulate_of_forall {R : M → N → Prop} {X : Plurality M} {Y : Plurality N}
    (h : ∀ a ∈ X.1, ∀ b ∈ Y.1, R a b) : cumulate R X Y :=
  let ⟨a, ha⟩ := X.2; let ⟨b, hb⟩ := Y.2
  ⟨fun a ha => ⟨b, hb, h a ha b hb⟩, fun b hb => ⟨a, ha, h a ha b hb⟩⟩

/-- The cumulative reading is preserved when pluralities are put together on both sides. -/
theorem cumulate_union {R : M → N → Prop} {X X' : Plurality M} {Y Y' : Plurality N}
    (h : cumulate R X Y) (h' : cumulate R X' Y') : cumulate R (X.union X') (Y.union Y') := by
  constructor
  · rintro a (ha | ha)
    · exact (h.1 a ha).imp fun b hb => ⟨.inl hb.1, hb.2⟩
    · exact (h'.1 a ha).imp fun b hb => ⟨.inr hb.1, hb.2⟩
  · rintro b (hb | hb)
    · exact (h.2 b hb).imp fun a ha => ⟨.inl ha.1, ha.2⟩
    · exact (h'.2 b hb).imp fun a ha => ⟨.inr ha.1, ha.2⟩

end PluralLogic
