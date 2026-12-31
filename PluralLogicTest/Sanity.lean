/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import PluralLogic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card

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

/-- The numbers greater than 1 that divide 30, where "part of" means "divides". -/
def Divisor : Type := {d : Fin 31 // 1 < d.val ∧ d.val ∣ 30}

namespace Divisor

instance : DecidableEq Divisor := inferInstanceAs (DecidableEq {_d : Fin 31 // _})
instance : Fintype Divisor := inferInstanceAs (Fintype {d : Fin 31 // 1 < d.val ∧ d.val ∣ 30})

instance : PartialOrder Divisor where
  le d e := d.1.val ∣ e.1.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Subtype.ext (Fin.ext (Nat.dvd_antisymm h h'))

instance : DecidableRel (α := Divisor) (· ≤ ·) := fun d e =>
  inferInstanceAs (Decidable (d.1.val ∣ e.1.val))

instance (d e : Divisor) : Decidable (Overlap d e) := by unfold Overlap; infer_instance

/-- This is a mereology with the atoms 2, 3 and 5. The fusion of some numbers is their least common
multiple. -/
theorem atomisticMereology : AtomisticMereology Divisor where
  supplementation := by decide +kernel
  fusion s hs := by
    classical
    have key : ∀ s : Finset Divisor, s.Nonempty → ∃ u, ∀ y, Overlap y u ↔ ∃ x ∈ s, Overlap y x := by
      decide +kernel
    obtain ⟨u, hu⟩ := key s.toFinset (by simpa using hs)
    exact ⟨u, by simpa [IsFusion] using hu⟩
  atomicity := by
    simp only [IsMin]
    decide +kernel


/-- The divisor `d`. -/
def mk (d : Fin 31) (h : 1 < d.val ∧ d.val ∣ 30) : Divisor := ⟨d, h⟩

instance (d : Divisor) : Decidable (IsMin d) :=
  decidable_of_iff (∀ e : Divisor, e ≤ d → d ≤ e) Iff.rfl

/-- The number 2 as an atom. -/
def two : {a : Divisor // IsMin a} := ⟨mk 2 (by decide), by decide +kernel⟩

/-- The number 3 as an atom. -/
def three : {a : Divisor // IsMin a} := ⟨mk 3 (by decide), by decide +kernel⟩

/-- The number 6. -/
def six : Divisor := mk 6 (by decide)

/-- The atoms of 6 are 2 and 3. -/
theorem atoms_six : atomisticMereology.atoms six = ⟨{two, three}, by simp⟩ := by
  refine Plurality.ext_iff.mpr fun ⟨a, ha⟩ => ?_
  have key : ∀ a : Divisor, IsMin a → (a ≤ six ↔ a = two.1 ∨ a = three.1) := by decide +kernel
  simpa [AtomisticMereology.atoms, Subtype.ext_iff] using key a ha

/-- The isomorphism leads from 6 to its prime factors, and back from these to 6. -/
example : atomisticMereology.orderIso six = ⟨{two, three}, by simp⟩ ∧
    atomisticMereology.orderIso.symm ⟨{two, three}, by simp⟩ = six :=
  ⟨atoms_six, atomisticMereology.orderIso.symm_apply_eq.mpr atoms_six.symm⟩

end Divisor

/-- The added least element corresponds to the empty set, in both directions. -/
example : withBotOrderIso (Fin 2) ⊥ = ∅ ∧ (withBotOrderIso (Fin 2)).symm ∅ = ⊥ :=
  ⟨rfl, by rw [OrderIso.symm_apply_eq]; rfl⟩

/-- A plurality corresponds to the set of its members, in both directions. -/
example : withBotOrderIso (Fin 2) (Plurality.single (1 : Fin 2)) = {1} ∧
    (withBotOrderIso (Fin 2)).symm {1} = Plurality.single (1 : Fin 2) :=
  ⟨rfl, by rw [OrderIso.symm_apply_eq]; rfl⟩

/-! ### Relations between groups -/

/-- 0 and 1 together own the house 0, and 2 owns the house 1. -/
def own (X : Plurality (Fin 3)) (Y : Plurality (Fin 2)) : Prop :=
  (X.1 = {0, 1} ∧ Y.1 = {0}) ∨ (X.1 = {2} ∧ Y.1 = {1})

/-- So the three people own the two houses, on the cover reading. -/
example : covered₂ own (.all _) (.all _) := by
  refine ⟨{(⟨{0, 1}, by simp⟩, .single 0), (.single 2, .single 1)}, ?_, ?_, ?_⟩
  · simp only [IsCover, Set.image_pair, Set.biUnion_pair]
    exact Set.eq_univ_of_forall (by
      simp only [Plurality.single, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide)
  · simp only [IsCover, Set.image_pair, Set.biUnion_pair]
    exact Set.eq_univ_of_forall (by
      simp only [Plurality.single, Set.mem_union, Set.mem_singleton_iff]
      decide)
  · rintro _ (rfl | rfl)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-- They do not own them as a group of three. So `own` is not closed under putting pairs
together. -/
example : ¬ own (.all _) (.all _) := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact absurd (Set.ext_iff.mp h 1 |>.mp trivial) (by simp)
  · exact absurd (Set.ext_iff.mp h 0 |>.mp trivial) (by simp)

/-- 0 alone owns nothing, also on the cover reading, although 0 belongs to a group that does. -/
example (Y : Plurality (Fin 2)) : ¬ covered₂ own (.single 0) Y := by
  rintro ⟨C, hX, -, hC⟩
  obtain ⟨-, ⟨c, hc, rfl⟩, h0⟩ := (isCover_iff.mp hX).2 0 rfl
  have hle := (isCover_iff.mp hX).1 _ ⟨c, hc, rfl⟩
  rcases hC c hc with ⟨h, -⟩ | ⟨h, -⟩
  · have h1 : (1 : Fin 3) ∈ (Plurality.single (0 : Fin 3)).1 := hle (h ▸ by simp)
    exact one_ne_zero h1
  · rw [h] at h0
    simp at h0

/-- "Are among" is closed under putting pairs together. "Are the same number as" is not: 0 and 1
are two, and 2 is one of a pair. -/
example : Cumulative₂ fun X Y : Plurality (Fin 3) => X ≤ Y := by
  intro C X Y hX hY hC a ha
  obtain ⟨-, ⟨c, hc, rfl⟩, h⟩ := (isCover_iff.mp hX).2 a ha
  exact (isCover_iff.mp hY).1 _ ⟨c, hc, rfl⟩ (hC c hc h)

example : ¬ Cumulative₂ fun X Y : Plurality (Fin 2) => X.1.ncard = Y.1.ncard := by
  intro h
  have := h {(.single 0, .single 0), (.single 1, .single 0)} (.all _) (.single 0)
    (by
      simp only [IsCover, Set.image_pair, Set.biUnion_pair]
      exact Set.eq_univ_of_forall (by
        simp only [Plurality.single, Set.mem_union, Set.mem_singleton_iff]
        decide))
    (by simp [IsCover])
    (by rintro _ (rfl | rfl) <;> simp [Plurality.single])
  simp [Plurality.all, Plurality.single, Set.ncard_univ] at this

/-! ### What the axioms say -/

/-- The variable with the number `i`. -/
local notation "x" i:max => (Term.var (i : Fin _) : Language.empty.Term (Fin _))

/-- The plural variable with the number `i`. -/
local notation "X" i:max => (PTerm.var (i : Fin _) : PTerm _ _)

/-- Indiscernibility for "`xx` lift the piano": if the same things are among `xx` and `yy`, then
`xx` lift the piano iff `yy` do. -/
example : (indiscernibility (.coll LiftPred.lift Fin.elim0 fun _ => X 0) :
      Sentence Language.empty liftSignature) =
    .allP (.allP ((Formula.all ((Formula.oneOf (x 0) (X 0)).iff (.oneOf (x 0) (X 1)))).imp
      ((Formula.coll LiftPred.lift (fun i => i.elim0) fun _ => X 0).iff
        (.coll LiftPred.lift (fun i => i.elim0) fun _ => X 1)))) := by
  simp only [indiscernibility, Formula.rename]
  congr!

/-- The other plural variable, here "`xx` are among `zz`" with `zz` for the variable 0, keeps its
place, and so does a variable under a quantifier. -/
example : (indiscernibility (.all (.imp (.oneOf (x 0) (X 1)) (.oneOf (x 0) (X 0)))) :
      Formula Language.empty Signature.empty.{0} 0 1) =
    .allP (.allP ((Formula.all ((Formula.oneOf (x 0) (X 1)).iff (.oneOf (x 0) (X 2)))).imp
      ((Formula.all (.imp (.oneOf (x 0) (X 1)) (.oneOf (x 0) (X 0)))).iff
        (.all (.imp (.oneOf (x 0) (X 2)) (.oneOf (x 0) (X 0))))))) := rfl

/-- Comprehension for "`x` is one of `zz`": if there is such an `x`, there are the things that are
among `zz`. The new plural variable gets the number 1. -/
example : (comprehension (.oneOf (x 0) (X 0)) : Formula Language.empty Signature.empty.{0} 0 1) =
    (Formula.ex (.oneOf (x 0) (X 0))).imp
      (.exP (.all ((Formula.oneOf (x 0) (X 1)).iff (.oneOf (x 0) (X 0))))) := rfl

/-- Comprehension for `x = x` is true if the plural quantifiers run over all pluralities, and false
if they run over single things and there are two. -/
example :
    let φ : Sentence Language.empty Signature.empty.{0} := comprehension (.equal (x 0) (x 0))
    Holds (Fin 2) φ ∧
      ¬ φ.Realize (M := Fin 2) (Set.range Plurality.single) Fin.elim0 Fin.elim0 := by
  refine ⟨realize_comprehension.mpr fun _ => trivial, fun h => ?_⟩
  obtain ⟨a, ha⟩ := realize_comprehension.mp h ⟨0, rfl⟩
  have h0 := (Plurality.ext_iff.mp ha 0).mpr rfl
  have h1 := (Plurality.ext_iff.mp ha 1).mpr rfl
  exact zero_ne_one (h0.trans h1.symm)

/-- The universal closure binds all variables, the plural ones first. -/
example : close (.imp (.equal (x 0) (x 1)) (.oneOf (x 0) (X 0)) :
      Formula Language.empty Signature.empty.{0} 2 1) =
    .all (.all (.allP (.imp (.equal (x 0) (x 1)) (.oneOf (x 0) (X 0))))) := rfl

/-- A change of variables changes the free variables and leaves the bound ones alone. -/
example : (Formula.imp (.all (.equal (x 0) (x 2))) (.allP (.oneOf (x 1) (X 0))) :
      Formula Language.empty Signature.empty.{0} 2 1).rename ![1, 0] ![3] =
    (Formula.imp (.all (.equal (x 1) (x 2))) (.allP (.oneOf (x 0) (X 3))) :
      Formula Language.empty Signature.empty.{0} 2 4) := rfl

/-- The truth table of "or" and "iff". -/
example (p q : Bool) :
    let φ (b : Bool) : Sentence Language.empty Signature.empty.{0} :=
      if b then .not .falsum else .falsum
    (Holds (Fin 1) ((φ p).or (φ q)) ↔ (p || q)) ∧
      (Holds (Fin 1) ((φ p).iff (φ q)) ↔ (p == q)) := by
  cases p <;> cases q <;> simp [Holds]

/-! ### The translations -/

/-- The translation into monadic second-order logic keeps "some things have no members" false. The
sentence of the same shape, "some set has no members", is true. -/
example (M : Type) :
    let φ : Sentence Language.empty Signature.empty.{0} :=
      .allP (.not (.all (.not (.oneOf (x 0) (X 0)))))
    let ψ : MFormula Language.empty Signature.empty.{0} 0 0 :=
      .allS (.imp (.all (.imp (.mem (x 0) (X 0)) .falsum)) .falsum)
    (toMonadic φ).Realize (M := M) Set.univ Fin.elim0 Fin.elim0 ∧
      ¬ ψ.Realize (M := M) Set.univ Fin.elim0 Fin.elim0 := by
  refine ⟨fun S _ hS h => hS fun a ha => h a ha, fun h => ?_⟩
  exact h ∅ (fun h => (Set.not_nonempty_empty h).elim) fun _ h => h

/-- The restriction of the set quantifier is false of the empty set and true of others. -/
example :
    let φ : MFormula Language.empty Signature.empty.{0} 0 1 := .lastNonempty
    ¬ φ.Realize (M := Fin 2) Set.univ Fin.elim0 ![∅] ∧
      φ.Realize (M := Fin 2) Set.univ Fin.elim0 ![{1}] :=
  ⟨fun h => h fun _ h => h, fun h => h 1 rfl⟩

/-- "For any things there is one of them" in the first-order language with one kind of variable:
for everything that is not a thing there is a thing that is one of it. -/
example : toFirstOrderSentence (nonemptiness : Sentence Language.empty Signature.empty.{0}) =
    .all (.imp (.not (isThing (&0)))
      (.not (.all (.imp (isThing (&1)) (.not (isMem (&1) (&0))))))) := rfl

/-- The structure for this language that belongs to a model. The members are things, the pluralities
are not, and 0 is one of the plurality of 0, but not one of 0. -/
example :
    let _ := henkinStructure (L := Language.empty) (σ := Signature.empty.{0})
      (Set.univ : Set (Plurality (Fin 2))) (fun _ => trivial)
    let N := Fin 2 ⊕ (Set.univ : Set (Plurality (Fin 2)))
    let G : N := .inr ⟨.single 0, trivial⟩
    Thing Language.empty Signature.empty.{0} (.inl 0 : N) ∧
      ¬ Thing Language.empty Signature.empty.{0} G ∧
      Mem Language.empty Signature.empty.{0} (.inl 0) G ∧
      ¬ Mem Language.empty Signature.empty.{0} (.inl 1) G ∧
      ¬ Mem Language.empty Signature.empty.{0} (.inl 0 : N) (.inl 0) := by
  intro _ N G
  refine ⟨rfl, fun h => Bool.false_ne_true h, ⟨0, _, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨a, Y, h, h', ha⟩
    cases h
    cases h'
    exact one_ne_zero ha
  · rintro ⟨a, Y, h, h', ha⟩
    cases h'

/-! ### The sentences that no structure satisfies together -/

/-- Three things in a row satisfy `finiteOrder` and "there are at least `n` things" for `n ≤ 3`
only. -/
example :
    let _ : Language.order.Structure (Fin 3) := Language.orderStructure _
    Holds (Fin 3) (finiteOrder : Sentence Language.order Signature.empty.{0}) ∧
    ∀ n, ofFirstOrder (Sentence.cardGe Language.order n) ∈ unboundedFiniteOrder ∧
      (Holds (Fin 3) (ofFirstOrder (Sentence.cardGe Language.order n) :
        Sentence Language.order Signature.empty.{0}) ↔ n ≤ 3) := by
  intro _
  have : Language.order.OrderedStructure (Fin 3) := ⟨fun _ => .rfl⟩
  refine ⟨holds_finiteOrder, fun n => ⟨.inr ⟨n, rfl⟩, ?_⟩⟩
  rw [holds_ofFirstOrder, Sentence.realize_cardGe]
  simp

end PluralLogicTest.Sanity
