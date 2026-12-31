/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import PluralLogic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card

/-!
# Worked examples
-/

namespace PluralLogicTest.Examples

open PluralLogic FirstOrder Language

/-! ### "There are some cheerios in the bowl": comprehension -/

/-- If something is in the bowl, there are the things in the bowl. -/
example {M : Type} (bowl : M → Prop) (h : ∃ a, bowl a) :
    ∃ X : Plurality M, ∀ a, a ∈ X.1 ↔ bowl a :=
  ⟨⟨{a | bowl a}, h⟩, fun _ => .rfl⟩

/-- The instance of comprehension for `x = x`: there are the things that there are. -/
example {M : Type} [Nonempty M] : ∃ X : Plurality M, ∀ a, a ∈ X.1 := ⟨.all M, fun _ => trivial⟩

/-- In plural logic nothing consists of nothing: no plurality has no members. -/
example {M : Type} : ¬ ∃ X : Plurality M, ∀ a, a ∉ X.1 := fun ⟨X, h⟩ => X.2.elim h

/-! ### Russell's plurality: the sets that are not members of themselves -/

/-- There are the things that do not stand in `R` to themselves, if there are any. No contradiction
arises, because pluralities are not things. -/
example {M : Type} (R : M → M → Prop) (h : ∃ a, ¬ R a a) :
    ∃ X : Plurality M, ∀ a, a ∈ X.1 ↔ ¬ R a a := ⟨⟨{a | ¬ R a a}, h⟩, fun _ => .rfl⟩

/-- But no thing has exactly them as its members. -/
example {M : Type} (R : M → M → Prop) : ¬ ∃ r, ∀ a, R a r ↔ ¬ R a a :=
  fun ⟨r, h⟩ => iff_not_self (h r)

/-! ### Some critics admire only one another -/

/-- Four people: 0 and 1 are critics and admire each other, 2 is a critic who admires 3, and 3 is
not a critic. -/
abbrev fourPeople : critics.Structure (Fin 4) :=
  criticsStructure (fun a => a ≠ 3) fun a b => (a, b) ∈ ({(0, 1), (1, 0), (2, 3)} : Finset _)

/-- 0 and 1 are some critics who admire only one another. -/
example : @Holds _ _ (Fin 4) fourPeople _ (geachKaplan : Sentence critics Signature.empty.{0}) := by
  let _ := fourPeople
  rw [holds_geachKaplan_iff]
  refine ⟨{0, 1}, ⟨0, by simp⟩, ?_, ?_⟩
  · change ∀ a : Fin 4, a ∈ ({0, 1} : Set _) → a ≠ 3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · change ∀ a b : Fin 4, a ∈ ({0, 1} : Set _) →
      (a, b) ∈ ({(0, 1), (1, 0), (2, 3)} : Finset _) → b ∈ ({0, 1} : Set _) ∧ a ≠ b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-- If every critic admires only himself or herself, the sentence is false. -/
example : ¬ @Holds _ _ (Fin 4) (criticsStructure (fun _ => True) fun a b => a = b) _
    (geachKaplan : Sentence critics Signature.empty.{0}) := by
  let _ : critics.Structure (Fin 4) := criticsStructure (fun _ => True) fun a b => a = b
  rw [holds_geachKaplan_iff]
  rintro ⟨X, ⟨a, ha⟩, -, h⟩
  exact (h a a ha rfl).2 rfl

/-- One critic who admires nobody is enough. -/
example : @Holds _ _ (Fin 1) (criticsStructure (fun _ => True) fun _ _ => False) _
    (geachKaplan : Sentence critics Signature.empty.{0}) := by
  let _ : critics.Structure (Fin 1) := criticsStructure (fun _ => True) fun _ _ => False
  rw [holds_geachKaplan_iff]
  exact ⟨{0}, ⟨0, rfl⟩, fun _ _ => trivial, fun _ _ _ h => h.elim⟩

/-- Without critics the sentence is false. -/
example : ¬ @Holds _ _ (Fin 1) (criticsStructure (fun _ => False) fun _ _ => False) _
    (geachKaplan : Sentence critics Signature.empty.{0}) := by
  let _ : critics.Structure (Fin 1) := criticsStructure (fun _ => False) fun _ _ => False
  rw [holds_geachKaplan_iff]
  rintro ⟨X, ⟨a, ha⟩, h, -⟩
  exact h a ha

/-! ### Finite and infinite orders -/

/-- The days of the week satisfy the sentence `finiteOrder`. -/
example : @Holds _ _ (Fin 7) (Language.orderStructure _) _
    (finiteOrder : Sentence Language.order Signature.empty.{0}) :=
  let _ : Language.order.Structure (Fin 7) := Language.orderStructure _
  have : Language.order.OrderedStructure (Fin 7) := ⟨fun _ => .rfl⟩
  holds_finiteOrder

/-- The natural numbers do not: they have no greatest member. -/
example : ¬ @Holds _ _ ℕ (Language.orderStructure _) _
    (finiteOrder : Sentence Language.order Signature.empty.{0}) := fun h =>
  let _ : Language.order.Structure ℕ := Language.orderStructure _
  not_finite_iff_infinite.mpr inferInstance (finite_of_holds_finiteOrder h)

/-! ### Forming a circle, being on the table -/

/-- "Are on the table" is distributive, whatever is on the table. -/
example {M : Type} (table : M → Prop) : Distributive fun X : Plurality M => ∀ a ∈ X.1, table a :=
  distributive_each (P := fun X => ∀ a ∈ X.1, table a) |> fun h => by
    convert h using 2 with X
    simp [each, Plurality.single]

/-- "Are at least three", which one needs to form a circle, is collective. -/
example : Collective fun X : Plurality (Fin 3) => 3 ≤ X.1.ncard := by
  intro h
  have := (h (.all _)).mp (by simp [Plurality.all, Set.ncard_univ]) 0 trivial
  simp [Plurality.single] at this

/-- "Are at least three" is cumulative all the same: three together with others are at least
three. -/
example : Cumulative fun X : Plurality (Fin 5) => 3 ≤ X.1.ncard :=
  cumulative_iff_union.mpr fun _ _ hX _ =>
    hX.trans (Set.ncard_le_ncard Set.subset_union_left)

/-- `≺` is not distributive in its plural place: 0 is one of 0 and 1, but not one of 1. -/
example : Collective fun X : Plurality (Fin 2) => 0 ∈ X.1 := by
  intro h
  exact zero_ne_one ((h (.all _)).mp trivial 1 trivial)

/-! ### Songwriters: Rodgers, Hammerstein and Hart wrote musicals -/

/-- Rodgers (0) wrote musicals with Hammerstein (1), and also with Hart (2). Nobody else wrote
musicals together, and nobody wrote one alone. -/
def wrote (X : Plurality (Fin 3)) : Prop := X.1 = {0, 1} ∨ X.1 = {0, 2}

/-- They did not write musicals as a group of three. -/
example : ¬ wrote (.all _) := by
  rintro (h | h)
  · have : (2 : Fin 3) ∈ ({0, 1} : Set _) := h ▸ trivial
    simp at this
  · have : (1 : Fin 3) ∈ ({0, 2} : Set _) := h ▸ trivial
    simp at this

/-- They did not write musicals each. -/
example : ¬ each wrote (.all _) := by
  intro h
  rcases h 0 trivial with h | h
  · have : (1 : Fin 3) ∈ (Plurality.single (0 : Fin 3)).1 := h ▸ by simp
    simp [Plurality.single] at this
  · have : (2 : Fin 3) ∈ (Plurality.single (0 : Fin 3)).1 := h ▸ by simp
    simp [Plurality.single] at this

/-- But the sentence "Rodgers, Hammerstein and Hart wrote musicals" is true on the cover reading. -/
example : covered wrote (.all _) := by
  refine covered_iff.mpr fun a _ => ?_
  by_cases ha : a = 1
  · exact ⟨⟨{0, 1}, by simp⟩, Set.subset_univ _, by simp [ha], .inl rfl⟩
  · refine ⟨⟨{0, 2}, by simp⟩, Set.subset_univ _, ?_, .inr rfl⟩
    change a ∈ ({0, 2} : Set _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-! ### Two farmers fed three cats -/

/-- Abe (0) fed one cat, Bert (1) fed two others. -/
def fed (a : Fin 2) (b : Fin 3) : Prop := (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b ≠ 0)

/-- Cumulative reading: Abe and Bert fed the three cats. -/
example : cumulate fed (.all _) (.all _) := by
  simp only [cumulate, Plurality.all, Set.mem_univ, true_and, true_implies, fed]
  decide

/-- It is not true that each of them fed all three. -/
example : ¬ ∀ a b, fed a b := by
  unfold fed
  decide

/-! ### More pluralities than things -/

/-- Three things form seven pluralities. -/
example : Nat.card (Plurality (Fin 3)) = 7 := by simp [card_plurality]

/-- There is no way to give every plurality of natural numbers a number of its own. -/
example (f : Plurality ℕ → ℕ) : ∃ X Y, X ≠ Y ∧ f X = f Y := by
  have := not_injective f
  simpa [Function.Injective, and_comm] using this

/-! ### Overlap and fusion -/

/-- "0 and 1" and "1 and 2" overlap in 1. -/
example : Overlap (⟨{0, 1}, by simp⟩ : Plurality (Fin 3)) ⟨{1, 2}, by simp⟩ :=
  Plurality.overlap_iff.mpr ⟨1, by simp, by simp⟩

/-- The fusion of all one-membered pluralities is the plurality of everything. -/
example : IsFusion (Set.range Plurality.single) (Plurality.all (Fin 3)) := fun X => by
  obtain ⟨a, ha⟩ := X.2
  exact iff_of_true (Plurality.overlap_iff.mpr ⟨a, ha, trivial⟩)
    ⟨_, ⟨a, rfl⟩, Plurality.overlap_iff.mpr ⟨a, ha, rfl⟩⟩

end PluralLogicTest.Examples
