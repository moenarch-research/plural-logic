/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import PluralLogic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Checks by enumeration over small domains

Pluralities are represented by nonempty finite sets here, so that the statements can be decided.
-/

namespace PluralLogicTest.Exhaustive

open Finset

/-- The pluralities of `n` things. -/
abbrev pluralities (n : ℕ) : Finset (Finset (Fin n)) := {s | s.Nonempty}

/-! ### Cantor's theorem -/

/-- Two things form three pluralities, and no function maps them to two things injectively. -/
example : #{s : Finset (Fin 2) | s.Nonempty} = 3 ∧
    ¬ ∃ f : {s : Finset (Fin 2) // s.Nonempty} → Fin 2, ∀ s t, f s = f t → s = t := by
  decide

/-- The numbers of pluralities of at most four things. -/
example : ∀ n ≤ 4, #{s ∈ (range n).powerset | s.Nonempty} = 2 ^ n - 1 := by decide

/-! ### Predicates of two things -/

/-- `P` is distributive. -/
abbrev Distributive (P : Finset (Finset (Fin 2))) : Prop :=
  ∀ s ∈ pluralities 2, (s ∈ P ↔ ∀ a ∈ s, {a} ∈ P)

/-- `P` is closed under union. -/
abbrev Cumulative (P : Finset (Finset (Fin 2))) : Prop :=
  ∀ s ∈ pluralities 2, ∀ t ∈ pluralities 2, s ∈ P → t ∈ P → s ∪ t ∈ P

/-- `P` passes to what is among some things. -/
abbrev Divisive (P : Finset (Finset (Fin 2))) : Prop :=
  ∀ s ∈ pluralities 2, ∀ t ∈ pluralities 2, t ⊆ s → s ∈ P → t ∈ P

instance : DecidablePred Distributive := fun _ => Finset.decidableDforallFinset
instance : DecidablePred Cumulative := fun _ => Finset.decidableDforallFinset
instance : DecidablePred Divisive := fun _ => Finset.decidableDforallFinset

/-- All sets of sets of two things: such a set is a distributive predicate of pluralities iff it is
divisive and closed under union. -/
example : ∀ P, Distributive P ↔ Cumulative P ∧ Divisive P := by
  decide +kernel

/-- There are four distributive predicates of pluralities of two things, one for each set of
things. -/
example : #{P ∈ (pluralities 2).powerset | Distributive P} = 4 := by
  decide +kernel

/-! ### The Geach–Kaplan sentence -/

/-- The members of `s` are in `C`, and admire only one another. -/
abbrev OneAnother (C : Finset (Fin 2)) (A : Finset (Fin 2 × Fin 2)) (s : Finset (Fin 2)) : Prop :=
  s ⊆ C ∧ ∀ a ∈ s, ∀ b, (a, b) ∈ A → b ∈ s ∧ a ≠ b

/-- `a` is a critic and does not admire himself or herself. -/
abbrev Good (C : Finset (Fin 2)) (A : Finset (Fin 2 × Fin 2)) (a : Fin 2) : Prop :=
  a ∈ C ∧ (a, a) ∉ A

/-- For two people, all relations of admiration and all sets of critics: there are some critics who
admire only one another iff some critic does not admire himself or herself, and neither does
anybody admired by that critic, who is a critic too. For more people, longer chains count. -/
example : ∀ (C : Finset (Fin 2)) (A : Finset (Fin 2 × Fin 2)),
    (∃ s ∈ pluralities 2, OneAnother C A s) ↔
      ∃ a, Good C A a ∧ ∀ b, (a, b) ∈ A → Good C A b := by
  decide +kernel

/-! ### The cumulative reading -/

/-- For relations between two and two things: the cumulative reading for everything on both sides
holds iff the relation can be divided into pairs that use up both sides. -/
example : ∀ R : Finset (Fin 2 × Fin 2),
    ((∀ a, ∃ b, (a, b) ∈ R) ∧ ∀ b, ∃ a, (a, b) ∈ R) ↔
      ∃ C ⊆ R, C.image Prod.fst = univ ∧ C.image Prod.snd = univ := by
  decide +kernel

/-! ### Mereology -/

/-- The nonempty subsets of three things satisfy strong supplementation. -/
example : ∀ s t : Finset (Fin 3), s.Nonempty → t.Nonempty → ¬ s ⊆ t →
    ∃ z ⊆ s, z.Nonempty ∧ ¬ ∃ p : Finset (Fin 3), p.Nonempty ∧ p ⊆ z ∧ p ⊆ t := by
  decide +kernel

/-- No partial order with exactly two elements satisfies the axioms, since `2 ^ n - 1 ≠ 2`. On two
elements a partial order is trivial, or one element is below the other. -/
example : ∀ n, 2 ^ n - 1 ≠ 2 := by
  intro n
  match n with
  | 0 | 1 => decide
  | n + 2 => have := Nat.one_le_two_pow (n := n); rw [pow_add]; omega

end PluralLogicTest.Exhaustive
