/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.WithBot
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Hom.WithTopBot
public import PluralLogic.Basic

/-!
# Pluralities and mereology

The pluralities of things from `M`, ordered by "are among", form a classical mereology in which
everything consists of atoms. Every such mereology is of this form.

* `AtomisticMereology α`: a partial order "is part of" with strong supplementation, a fusion for
  every nonempty family, and an atom in everything.
* `Plurality.atomisticMereology`: pluralities satisfy these axioms. The atoms are the pluralities
  with one member (`Plurality.isMin_iff`).
* `AtomisticMereology.orderIso`: every model of the axioms is isomorphic to the pluralities of its
  atoms: `x` corresponds to the atoms of `x`.
* `atomisticMereology_iff`: so a partial order satisfies the axioms iff it is isomorphic to the
  pluralities of the members of some type.
* `withBotOrderIso`: with an empty plurality added, pluralities form the power set.

The theorem compares structures only. It does not say that a plurality is a whole with parts.

## References

* A. Varzi, *Mereology*, Stanford Encyclopedia of Philosophy
* G. Link, *The Logical Analysis of Plurals and Mass Terms* (1983)
* S. Florio and Ø. Linnebo, *The Many and the One* (2021), on pluralities and mereological sums
-/

@[expose] public section

namespace PluralLogic

universe u

variable {α β M : Type*} [PartialOrder α] [PartialOrder β]

/-- `x` and `y` have a common part. -/
def Overlap (x y : α) : Prop := ∃ z, z ≤ x ∧ z ≤ y

/-- `u` is a *fusion* of `s`: exactly those things overlap `u` that overlap a member of `s`. -/
def IsFusion (s : Set α) (u : α) : Prop := ∀ y, Overlap y u ↔ ∃ x ∈ s, Overlap y x

variable (α) in
/-- Classical mereology in which everything has an atom as a part. The relation "is part of" is `≤`,
and an atom is something without other parts, `IsMin a`. -/
structure AtomisticMereology : Prop where
  /-- *Strong supplementation*: if `x` is not part of `y`, then some part of `x` does not overlap
  `y`. -/
  supplementation : ∀ x y : α, ¬ x ≤ y → ∃ z ≤ x, ¬ Overlap z y
  /-- *Unrestricted fusion*: every nonempty family has a fusion. -/
  fusion : ∀ s : Set α, s.Nonempty → ∃ u, IsFusion s u
  /-- *Atomicity*: everything has an atom as a part. -/
  atomicity : ∀ x : α, ∃ a ≤ x, IsMin a

/-- An atom overlaps exactly the things it is part of. -/
theorem overlap_iff_of_isMin {a x : α} (ha : IsMin a) : Overlap a x ↔ a ≤ x :=
  ⟨fun ⟨_, hz, hzx⟩ => (ha hz).trans hzx, fun h => ⟨a, le_rfl, h⟩⟩

/-! ### Pluralities -/

namespace Plurality

/-- Two pluralities overlap iff they have a common member. -/
theorem overlap_iff {X Y : Plurality M} : Overlap X Y ↔ ∃ a, a ∈ X.1 ∧ a ∈ Y.1 := by
  constructor
  · rintro ⟨Z, hX, hY⟩
    obtain ⟨a, ha⟩ := Z.2
    exact ⟨a, hX ha, hY ha⟩
  · rintro ⟨a, hX, hY⟩
    exact ⟨single a, Set.singleton_subset_iff.mpr hX, Set.singleton_subset_iff.mpr hY⟩

/-- A thing, as a plurality with one member, is among `X` iff it is one of `X`. -/
theorem single_le {a : M} {X : Plurality M} : single a ≤ X ↔ a ∈ X.1 := Set.singleton_subset_iff

/-- The atoms are the pluralities with one member. -/
theorem isMin_iff {X : Plurality M} : IsMin X ↔ ∃ a, X = single a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := X.2
    exact ⟨a, h.eq_of_ge (single_le.mpr ha)⟩
  · rintro ⟨a, rfl⟩ Y hY
    obtain ⟨b, hb⟩ := Y.2
    obtain rfl : b = a := hY hb
    exact single_le.mpr hb

/-- The union of a family of pluralities is a fusion. -/
theorem isFusion_iUnion {s : Set (Plurality M)} (h : (⋃ X ∈ s, X.1).Nonempty) :
    IsFusion s ⟨_, h⟩ := fun Y => by
  simp only [overlap_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ha, X, hX, haX⟩ => ⟨X, hX, a, ha, haX⟩,
    fun ⟨X, hX, a, ha, haX⟩ => ⟨a, ha, X, hX, haX⟩⟩

variable (M) in
/-- **Pluralities form an atomistic mereology.** -/
theorem atomisticMereology : AtomisticMereology (Plurality M) where
  supplementation X Y h := by
    obtain ⟨a, haX, haY⟩ := Set.not_subset.mp h
    refine ⟨single a, single_le.mpr haX, fun h' => ?_⟩
    obtain ⟨b, rfl, hb⟩ := overlap_iff.mp h'
    exact haY hb
  fusion s hs := by
    obtain ⟨X, hX⟩ := hs
    obtain ⟨a, ha⟩ := X.2
    exact ⟨_, isFusion_iUnion ⟨a, Set.mem_iUnion₂.mpr ⟨X, hX, ha⟩⟩⟩
  atomicity X := by
    obtain ⟨a, ha⟩ := X.2
    exact ⟨single a, single_le.mpr ha, isMin_iff.mpr ⟨a, rfl⟩⟩

end Plurality

/-! ### Representation -/

namespace AtomisticMereology

/-- The atoms of `x`. -/
def atoms (h : AtomisticMereology α) (x : α) : Plurality {a : α // IsMin a} :=
  ⟨{a | a.1 ≤ x}, let ⟨a, ha, h'⟩ := h.atomicity x; ⟨⟨a, h'⟩, ha⟩⟩

/-- `x` is part of `y` iff all atoms of `x` are atoms of `y`. -/
theorem atoms_le_iff (h : AtomisticMereology α) {x y : α} : h.atoms x ≤ h.atoms y ↔ x ≤ y := by
  refine ⟨fun hxy => ?_, fun hxy a ha => le_trans (show a.1 ≤ x from ha) hxy⟩
  by_contra hn
  obtain ⟨z, hz, hzy⟩ := h.supplementation x y hn
  obtain ⟨a, ha, ha'⟩ := h.atomicity z
  exact hzy ⟨a, ha, hxy (a := ⟨a, ha'⟩) (ha.trans hz)⟩

/-- Any atoms are the atoms of something. -/
theorem atoms_surjective (h : AtomisticMereology α) : Function.Surjective h.atoms := by
  intro X
  obtain ⟨u, hu⟩ := h.fusion (Subtype.val '' X.1) (X.2.image _)
  refine ⟨u, Plurality.ext_iff.mpr fun a => ?_⟩
  change a.1 ≤ u ↔ _
  rw [← overlap_iff_of_isMin a.2, hu]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hab⟩
    have : a = b := Subtype.ext (b.2.eq_of_le ((overlap_iff_of_isMin a.2).mp hab))
    exact this ▸ hb
  · exact fun ha => ⟨a.1, ⟨a, ha, rfl⟩, a.1, le_rfl, le_rfl⟩

/-- **Representation**: an atomistic mereology is isomorphic to the pluralities of its atoms. -/
noncomputable def orderIso (h : AtomisticMereology α) : α ≃o Plurality {a : α // IsMin a} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff h.atoms fun _ _ => h.atoms_le_iff)
    h.atoms_surjective

/-- The axioms are preserved by isomorphisms. -/
theorem of_orderIso (e : α ≃o β) (h : AtomisticMereology β) : AtomisticMereology α := by
  have ho {x y : α} : Overlap x y ↔ Overlap (e x) (e y) := by
    refine ⟨fun ⟨z, hx, hy⟩ => ⟨e z, e.monotone hx, e.monotone hy⟩, fun ⟨z, hx, hy⟩ => ?_⟩
    exact ⟨e.symm z, e.symm_apply_le.mpr hx, e.symm_apply_le.mpr hy⟩
  refine ⟨fun x y hxy => ?_, fun s hs => ?_, fun x => ?_⟩
  · obtain ⟨z, hz, hzy⟩ := h.supplementation (e x) (e y) (by simpa using hxy)
    exact ⟨e.symm z, e.symm_apply_le.mpr hz, by simpa [ho] using hzy⟩
  · obtain ⟨u, hu⟩ := h.fusion (e '' s) (hs.image _)
    exact ⟨e.symm u, fun y => by simp [ho, hu (e y)]⟩
  · obtain ⟨a, ha, ha'⟩ := h.atomicity (e x)
    refine ⟨e.symm a, e.symm_apply_le.mpr ha, fun b hb => ?_⟩
    exact e.symm_apply_le.mpr (ha' (e.le_symm_apply.mp hb))

end AtomisticMereology

/-- **A partial order is an atomistic mereology iff it is isomorphic to the pluralities of the
members of some type.** -/
theorem atomisticMereology_iff {α : Type u} [PartialOrder α] :
    AtomisticMereology α ↔ ∃ M : Type u, Nonempty (α ≃o Plurality M) :=
  ⟨fun h => ⟨{a : α // IsMin a}, ⟨h.orderIso⟩⟩,
    fun ⟨M, ⟨e⟩⟩ => .of_orderIso e (Plurality.atomisticMereology M)⟩

open Classical in
/-- Pluralities with an empty plurality added are the same as sets. -/
noncomputable def withBotOrderIso (M : Type*) : WithBot (Plurality M) ≃o Set M where
  toFun X := X.recBotCoe ∅ Subtype.val
  invFun s := if h : s.Nonempty then ((⟨s, h⟩ : Plurality M) : WithBot (Plurality M)) else ⊥
  left_inv X := by
    induction X with
    | bot => simp
    | coe X => simp [X.2]
  right_inv s := by
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    · simp [h]
  map_rel_iff' {X Y} := by
    induction X with
    | bot => simp
    | coe X =>
      induction Y with
      | bot => simp [X.2.ne_empty]
      | coe Y => simp

end PluralLogic
