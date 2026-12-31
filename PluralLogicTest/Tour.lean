/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import PluralLogic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-!
# They lifted the piano

Ann, Ben and Cleo move into a new flat. They wear gloves, and they lift a piano. From the first it
follows that Ann wears gloves. From the second it does not follow that Ann lifted a piano. The
three did it together, and nobody did it alone.

The logic of the textbooks, **first-order logic**, speaks about one thing at a time: “for every
person `x`”, “there is a person `x`”. **Plural logic** adds a way to speak about several things at
once: “there are some people `X`”, “`x` is one of `X`”, “`X` lifted the piano”. This page shows what
one can do with that, and what it costs.
-/

namespace PluralLogicTest.Tour

open PluralLogic FirstOrder Language

/-!
# Each of them, or all together

What can a sentence such as “they lifted the piano” be true of? Not of nobody. We take *some things*
to be a set with at least one member and call this a **plurality**. A plural predicate is true of
some pluralities and false of others.
-/

/-- Ann is 0, Ben is 1 and Cleo is 2. -/
abbrev Mover := Fin 3

/-- They wear gloves: each of them does. Say who wears gloves by `g`. -/
def wearGloves (g : Mover → Prop) (X : Plurality Mover) : Prop := ∀ a ∈ X.1, g a

/-- They lifted the piano: this is true of the three together and of no others. -/
def lifted (X : Plurality Mover) : Prop := X = .all Mover

/-!
A predicate is **distributive** if it is true of some things exactly when it is true of each of
them. Otherwise we call it **collective**.
-/

example (g : Mover → Prop) : Distributive (wearGloves g) := fun X => by
  simp [wearGloves, Plurality.single]

example : Collective lifted := fun h => by
  have h₀ : Plurality.single 0 = .all Mover := (h (.all _)).mp rfl 0 trivial
  have h₁ : (1 : Mover) = 0 := (Plurality.ext_iff.mp h₀ 1).mpr trivial
  exact absurd h₁ (by decide)

/-!
There is something in between. Ann and Ben carry the sofa, and Ben and Cleo carry the table.

```figure
ann (0,0) "Ann" ""
ben (1.3,0) "Ben" ""
cleo (2.6,0) "Cleo" ""
ann -- ben "sofa" .accent
ben -- cleo "table" .accent
caption: Two groups that share Ben. Together they are all three.
```

“Ann, Ben and Cleo carried furniture.” They did not carry anything as a group of three, and nobody
carried anything alone. Still the sentence seems true. In this reading the three divide into
groups that did it, and the groups may overlap. The groups are called a **cover**, and the library
writes `covered P` for “some cover consists of groups that are `P`”.
-/

/-- Ann and Ben carried something, and so did Ben and Cleo. -/
def carried (X : Plurality Mover) : Prop := X.1 = {0, 1} ∨ X.1 = {1, 2}

example : covered carried (.all Mover) := by
  refine covered_iff.mpr fun a _ => ?_
  by_cases ha : a = 2
  · exact ⟨⟨{1, 2}, by simp⟩, Set.subset_univ _, by simp [ha], .inr rfl⟩
  · have h : ∀ b : Mover, b ≠ 2 → b = 0 ∨ b = 1 := by decide
    exact ⟨⟨{0, 1}, by simp⟩, Set.subset_univ _, h a ha, .inl rfl⟩

/-- They did not do it as three, and not one by one. -/
example : ¬ carried (.all Mover) ∧ ¬ each carried (.all Mover) := by
  have h₁ : ¬ carried (.all Mover) := by
    rintro (h | h)
    · exact absurd (Set.ext_iff.mp h 2 |>.mp trivial) (by simp)
    · exact absurd (Set.ext_iff.mp h 0 |>.mp trivial) (by simp)
  refine ⟨h₁, fun h => ?_⟩
  rcases h 0 trivial with h | h
  · exact absurd (Set.ext_iff.mp h 1 |>.mpr (by simp)) (by simp [Plurality.single])
  · exact absurd (Set.ext_iff.mp h 1 |>.mpr (by simp)) (by simp [Plurality.single])

/-!
A predicate is **cumulative** if it passes from the groups of a cover to all of them together, and
**divisive** if it passes from some things to any things among them. A predicate is distributive
exactly if it is both.
-/

example {M : Type} (P : Plurality M → Prop) :
    Distributive P ↔ Cumulative P ∧ Divisive P := distributive_iff

/-!
# There are more groups than people

Three people form seven pluralities.

```figure
abc (1.1,0) "A B C" ""
ab (0,1) "A B" ""
ac (1.1,1) "A C" ""
bc (2.2,1) "B C" ""
a (0,2) "A" ""
b (1.1,2) "B" ""
c (2.2,2) "C" ""
abc -- ab
abc -- ac
abc -- bc
ab -- a
ab -- b
ac -- a
ac -- c
bc -- b
bc -- c
caption: A line leads down to a part of the group. Ann alone counts as a plurality too.
```
-/

example : Nat.card (Plurality Mover) = 7 := by simp [card_plurality]

/-!
So one cannot appoint a different speaker for every group: there are not enough people. This is so
for any number of things from two on, also for infinitely many. It is **Cantor’s theorem** for
pluralities. With a single thing there is exactly one plurality, and the theorem fails.
-/

example {M : Type} [Nontrivial M] (speaker : Plurality M → M) :
    ¬ Function.Injective speaker := not_injective speaker

/-!
# Some critics admire only one another

In the evening they read reviews. Four people are mentioned, and three of them are critics.

```figure
p0 (0,0) "0" "critic" .accent
p1 (1.2,0) "1" "critic" .accent
p2 (0,1.2) "2" "critic"
p3 (1.2,1.2) "3" "no critic"
p0 <-> p1 "admire"
p2 -> p3 "admires"
caption: The critics 0 and 1 admire only one another.
```

“Some critics admire only one another” means: there are some critics such that whoever is
admired by one of them is another one of them. In the language of the library `geachKaplan` is this
sentence, after Peter Geach and David Kaplan, who made it famous. `Holds M φ` says that `φ` is true
in the structure `M`.
-/

/-- No predicates for pluralities, except “is one of”. -/
abbrev Plain : Signature := Signature.empty.{0}

/-- What the sentence says. It is also true if a critic admires nobody at all. -/
example {M : Type} [critics.Structure M] :
    Holds M (geachKaplan : Sentence critics Plain) ↔
      ∃ X : Set M, X.Nonempty ∧ (∀ a ∈ X, IsCritic a) ∧
        ∀ a b, a ∈ X → Admires a b → b ∈ X ∧ a ≠ b := holds_geachKaplan_iff

/-!
How does one find such critics? Strike out everybody who is no critic or admires themselves. Then
strike out everybody who admires somebody who was struck out, and repeat this. If some critic is
never struck out, the sentence is true (`holds_geachKaplan_iff_exists`). In the picture 3 goes
first, then 2, and 0 and 1 stay. Here is the procedure for a row of five critics in which each
admires the next and the last admires themselves.
-/

/-- One round. `a` may stay if `a` is a critic, does not admire `a`, and admires only
people who are still there. -/
def strike {n : ℕ} (critic : Fin n → Bool) (admires : Fin n → Fin n → Bool)
    (s : Finset (Fin n)) : Finset (Fin n) :=
  {a ∈ s | critic a ∧ ∀ b, admires a b → b ∈ s ∧ a ≠ b}

def row : Finset (Fin 5) → Finset (Fin 5) :=
  strike (fun _ => true) fun a b => b.val = a.val + 1 ∨ a = 4 ∧ b = 4

/-- info: [{0, 1, 2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}, ∅] -/
#guard_msgs in
#eval (List.range 6).map fun k => row^[k] Finset.univ

/-!
In a longer row the first critic survives longer, and it takes more rounds to see that nobody
is left. First-order logic can describe any fixed number of rounds, but not all of them at once.
That is the idea of the proof that no first-order sentence about “critic” and “admires” says the
same as the plural sentence.
-/

example : ¬ ∃ ψ : critics.Sentence, ∀ (M : Type) [Nonempty M] [critics.Structure M],
    M ⊨ ψ ↔ Holds M (geachKaplan : Sentence critics Plain) :=
  not_exists_firstOrder_geachKaplan

/-!
# Saying “finitely many”, and what it costs

The movers stand in a row. Whichever of them you pick, one of those is the first and one is the
last. In an infinite row this fails: of all the numbers 0, 1, 2, … none is the last. The sentence
`finiteOrder` says of a relation `≤` that it is a linear order in which any things have a first
and a last one among them. It is true in the finite linear orders and in no others.
-/

example {M : Type} [LinearOrder M] [Finite M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] :
    Holds M (finiteOrder : Sentence Language.order Plain) := holds_finiteOrder

example {M : Type} [Language.order.Structure M]
    (h : Holds M (finiteOrder : Sentence Language.order Plain)) : Finite M :=
  finite_of_holds_finiteOrder h

/-!
First-order logic cannot do this, even with infinitely many sentences
(`not_exists_firstOrder_finiteOrder`). But the gain has a price. Take `finiteOrder` together with
the sentences “there are at least 1”, “at least 2”, “at least 3” and so on. Any finitely many of
these can be true together, in a large finite row. All of them cannot. In first-order logic this
never happens: if every finite part of a list of demands can be met, so can the whole list. This is
called **compactness**, and plural logic does not have it.
-/

example : ∃ T : Set (Sentence Language.order Plain),
    (∀ T₀ ⊆ T, T₀.Finite → FullSatisfiable T₀) ∧ ¬ FullSatisfiable T := not_compact

/-!
One can buy compactness back. So far “some things” could be any things whatever. In a **Henkin
model** the plural quantifiers run over a chosen range of pluralities. The range only has to contain
the things that satisfy a formula, whenever there are any. With these models plural logic is
compact again (`henkinSatisfiable_of_finite`). But then `finiteOrder` no longer means what it
should: it is true in a Henkin model with infinitely many things.
-/

example : ∃ (M : Type) (_ : Language.order.Structure M) (_ : Interp Plain M)
    (D : Set (Plurality M)), IsHenkin Language.order Plain D ∧ Infinite M ∧
      (finiteOrder : Sentence Language.order Plain).Realize D Fin.elim0 Fin.elim0 :=
  exists_isHenkin_infinite_finiteOrder

/-!
# Is this only talk about sets?

There is an older language with the same strength. **Monadic second-order logic** has variables for
sets of things, and a set may be empty. “Some things” are never no things at all. George Boolos
showed how to get around this difference: say what holds for any things, and add the case of
the empty set separately. In the library the two languages can express the same properties of
structures.
-/

example {L : Language} {σ : Signature}
    (P : ∀ (M : Type) [L.Structure M] [Interp σ M], Prop) :
    (∃ φ : Sentence L σ, ∀ (M : Type) [L.Structure M] [Interp σ M], Holds M φ ↔ P M) ↔
      ∃ φ : MFormula L σ 0 0, ∀ (M : Type) [L.Structure M] [Interp σ M],
        φ.Realize (M := M) Set.univ Fin.elim0 Fin.elim0 ↔ P M := exists_monadic_iff P

/-!
Philosophers disagree about what follows. Boolos held that whoever says “they lifted the
piano” speaks about people and not about a set of people. The library cannot settle this. It uses
sets to say when a plural sentence is true, and leaves open whether the sentence is about them.
-/

end PluralLogicTest.Tour
