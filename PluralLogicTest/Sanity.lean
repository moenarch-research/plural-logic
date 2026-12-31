/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import PluralLogic
import Mathlib.Data.Fin.VecNotation

/-!
# The definitions have the intended instances, and hypotheses cannot be dropped
-/

namespace PluralLogicTest.Sanity

open PluralLogic FirstOrder Language

/-- The empty language says nothing about the things. -/
local instance (M : Type) : Language.empty.Structure M := ⟨fun f => f.elim, fun R => R.elim⟩

/-! ### Syntax and truth -/

/-- "For any things `xx` there is one of them" is true in every domain. -/
example (M : Type) : Holds M (nonemptiness : Sentence Language.empty Signature.empty.{0}) :=
  realize_nonemptiness _ _

/-- "There are some things" is true iff the domain is not empty. -/
example (M : Type) :
    Holds M (.exP (.not .falsum) : Sentence Language.empty Signature.empty.{0}) ↔ Nonempty M := by
  simp only [Holds, Formula.realize_exP, PluralLogic.Formula.realize_not, Formula.realize_falsum]
  exact ⟨fun ⟨X, _⟩ => X.2.to_type, fun _ => ⟨.all M, trivial, id⟩⟩

/-- "Some things contain everything" is false if the quantifier runs over single things only. -/
example : ¬ (Formula.exP (.all (.oneOf (.var 0) (.var 0))) :
    Sentence Language.empty Signature.empty.{0}).Realize (M := Fin 2) (Set.range Plurality.single)
      Fin.elim0 Fin.elim0 := by
  simp only [Formula.realize_exP, Formula.realize_all, Formula.realize_oneOf]
  rintro ⟨_, ⟨a, rfl⟩, h⟩
  have h0 : (0 : Fin 2) = a := h 0
  have h1 : (1 : Fin 2) = a := h 1
  exact zero_ne_one (h0.trans h1.symm)

/-! ### Henkin models -/

/-- The empty range is not closed under comprehension, since `x = x` is true of something. -/
example : ¬ IsHenkin Language.empty Signature.empty.{0} (∅ : Set (Plurality (Fin 1))) := fun h =>
  (h.single_mem 0).elim

/-- The one-membered pluralities are not closed under comprehension, if there are two things. -/
example : ¬ IsHenkin Language.empty Signature.empty.{0}
    (Set.range (Plurality.single : Fin 2 → _)) := by
  intro h
  obtain ⟨a, ha⟩ := h.pair_mem 0 1
  have h0 := (Plurality.ext_iff.mp ha 0).mpr (by simp)
  have h1 := (Plurality.ext_iff.mp ha 1).mpr (by simp)
  exact zero_ne_one (h0.trans h1.symm)

/-- There is a Henkin model in which the plural quantifiers do not run over all pluralities.
Otherwise the infinite model of `finiteOrder` would be a full one. -/
example : ∃ (M : Type) (_ : Language.order.Structure M) (_ : Interp Signature.empty.{0} M)
    (D : Set (Plurality M)), IsHenkin Language.order Signature.empty D ∧ D ≠ Set.univ := by
  obtain ⟨M, i, j, D, hD, hM, h⟩ := exists_isHenkin_infinite_finiteOrder
  refine ⟨M, i, j, D, hD, ?_⟩
  rintro rfl
  exact not_finite_iff_infinite.mpr hM (finite_of_holds_finiteOrder h)

/-- Falsity has no Henkin model. -/
example : ¬ HenkinSatisfiable ({.falsum} : Set (Sentence Language.empty Signature.empty.{0})) :=
  fun ⟨_, _, _, _, _, _, h⟩ => h _ rfl

/-! ### Monadic second-order logic -/

/-- "There is a set without members" is true in monadic second-order logic, and so is its
translation. The plural sentence of the same shape is false. -/
example (M : Type) :
    let φ : MFormula Language.empty Signature.empty.{0} 0 0 :=
      .imp (.allS (.imp (.all (.imp (.mem (.var 0) (.var 0)) .falsum)) .falsum)) .falsum
    Holds M (ofMonadicSentence φ) := by
  intro φ
  rw [Holds, ofMonadicSentence, realize_ofMonadic]
  intro h
  exact h ∅ (fun h => (Set.not_nonempty_empty h).elim) fun _ h => h

example (M : Type) : ¬ Holds M (.exP (.all (.not (.oneOf (.var 0) (.var 0)))) :
    Sentence Language.empty Signature.empty.{0}) := by
  simp only [Holds, Formula.realize_exP, Formula.realize_all, PluralLogic.Formula.realize_not,
    Formula.realize_oneOf]
  rintro ⟨X, -, h⟩
  exact X.2.elim h

/-- A signature with one collective predicate, "lift the piano". -/
inductive LiftPred : ℕ → ℕ → Type
  /-- The predicate. -/
  | lift : LiftPred 0 1

/-- The signature with this predicate and no plural constants. -/
def liftSignature : Signature.{0} := ⟨PEmpty, LiftPred⟩

/-- Everybody can lift the piano, alone or with others. -/
local instance (M : Type) : Interp liftSignature M where
  const c := c.elim
  pred _ _ _ := True

/-- "Any things lift the piano" is true. -/
example (M : Type) : Holds M
    (.allP (.coll LiftPred.lift ![] ![.var 0]) : Sentence Language.empty liftSignature) :=
  fun _ _ => trivial

/-- "Every set lifts the piano" is false, because the predicate counts as false of the empty set.
The translation back into plural logic gives a false sentence too. -/
example (M : Type) :
    let φ : MFormula Language.empty liftSignature 0 0 :=
      .allS (.coll LiftPred.lift ![] ![.var 0])
    ¬ φ.Realize (M := M) Set.univ Fin.elim0 Fin.elim0 ∧ ¬ Holds M (ofMonadicSentence φ) := by
  intro φ
  have h : ¬ φ.Realize (M := M) Set.univ Fin.elim0 Fin.elim0 := fun h =>
    let ⟨h', _⟩ := h ∅ fun h => (Set.not_nonempty_empty h).elim
    Set.not_nonempty_empty (h' 0)
  exact ⟨h, fun h' => h (realize_ofMonadicSentence φ |>.mp h')⟩

/-! ### Cantor's theorem needs two things -/

/-- With one thing, the pluralities can be coded by things. -/
example : Function.Bijective (Plurality.single : Fin 1 → Plurality (Fin 1)) :=
  single_bijective_iff.mpr inferInstance

/-- With one thing, "`x` is one of `xx`" defines a coding. -/
example : (∀ X : Plurality (Fin 1), ∃ a, a ∈ X.1) ∧
    ∀ (a : Fin 1) (X Y : Plurality (Fin 1)), a ∈ X.1 → a ∈ Y.1 → X = Y :=
  ⟨fun X => X.2, fun _ _ _ hX hY => Plurality.ext_iff.mpr fun b => by
    rw [Subsingleton.elim b _]; exact iff_of_true hX hY⟩

/-! ### Predication -/

/-- Divisive but not cumulative: "are at most one". -/
example : Divisive (fun X : Plurality (Fin 2) => X.1.Subsingleton) ∧
    ¬ Cumulative fun X : Plurality (Fin 2) => X.1.Subsingleton := by
  refine ⟨fun _ _ hYX hX => hX.anti hYX, fun h => ?_⟩
  have := h _ (.all _) (isCover_single _)
    (Set.forall_mem_image.mpr fun a _ => Set.subsingleton_singleton)
  exact zero_ne_one (this (x := (0 : Fin 2)) trivial (y := 1) trivial)

/-- Cumulative but not divisive: "include the number 0". -/
example : Cumulative (fun X : Plurality (Fin 2) => 0 ∈ X.1) ∧
    ¬ Divisive fun X : Plurality (Fin 2) => 0 ∈ X.1 := by
  refine ⟨cumulative_iff_union.mpr fun _ _ h _ => .inl h, fun h => ?_⟩
  exact zero_ne_one (h (.all _) (.single 1) (Set.subset_univ _) trivial)

/-- A plurality together with others does not count as a cover of it. -/
example : ¬ IsCover {Plurality.all (Fin 2)} (.single 0) := by
  intro h
  have : (1 : Fin 2) ∈ (Plurality.single (0 : Fin 2)).1 :=
    (isCover_iff.mp h).1 _ rfl (Set.mem_univ 1)
  exact one_ne_zero this

/-- The cumulative reading fails if somebody is left out. -/
example : ¬ cumulate (fun a b : Fin 2 => a = 0 ∧ b = 0) (.all _) (.all _) := fun h =>
  let ⟨_, _, h1, _⟩ := h.1 1 trivial
  one_ne_zero h1

/-- The cumulative reading does not imply that each of the one side is related to each of the
other. -/
example : cumulate (fun a b : Fin 2 => a = b) (.all _) (.all _) ∧ ¬ ∀ a b : Fin 2, a = b :=
  ⟨⟨fun a _ => ⟨a, trivial, rfl⟩, fun b _ => ⟨b, trivial, rfl⟩⟩, by decide⟩

/-! ### Mereology -/

/-- The natural numbers in their usual order are not an atomistic mereology: 0 is part of
everything, so everything overlaps. -/
example : ¬ AtomisticMereology ℕ := fun h =>
  let ⟨z, _, hz⟩ := h.supplementation 1 0 (by simp)
  hz ⟨0, z.zero_le, le_rfl⟩

/-- Sets do not form a mereology of this kind, because the empty set is part of every set. -/
example : ¬ AtomisticMereology (Set (Fin 2)) := fun h =>
  let ⟨z, _, hz⟩ := h.supplementation Set.univ ∅ (by simp [Set.univ_nonempty.ne_empty])
  hz ⟨∅, z.empty_subset, le_rfl⟩

/-- Two things without a whole satisfy supplementation and atomicity, but not fusion. -/
example : (∀ x y : Bool, ¬ x = y → ∃ z, z = x ∧ ¬ ∃ p, p = z ∧ p = y) ∧
    ¬ ∃ u : Bool, ∀ y : Bool, (∃ z, z = y ∧ z = u) ↔ ∃ x : Bool, ∃ z, z = y ∧ z = x := by
  decide

end PluralLogicTest.Sanity
