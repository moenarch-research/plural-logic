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
The sections "The definitions of the library" and "Relations between groups" prove that the versions
for finite sets say the same as the definitions of the library.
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

/-! ### The definitions of the library -/

section Library

open PluralLogic (Plurality covered₂ Cumulative₂)

variable {n : ℕ}

/-- A nonempty finite set as a plurality of the library. -/
def plu (s : Finset (Fin n)) (h : s.Nonempty) : Plurality (Fin n) := ⟨s, h⟩

@[simp]
theorem mem_plu {s : Finset (Fin n)} {h : s.Nonempty} {a : Fin n} : a ∈ (plu s h).1 ↔ a ∈ s := .rfl

theorem exists_plu (X : Plurality (Fin n)) : ∃ s h, X = plu s h := by
  classical
  exact ⟨X.1.toFinset, by simpa using X.2, Plurality.ext_iff.mpr fun a => by simp [plu]⟩

/-- A set of finite sets as a predicate of pluralities. -/
def pred (P : Finset (Finset (Fin n))) (X : Plurality (Fin n)) : Prop := ∃ s ∈ P, (s : Set _) = X.1

@[simp]
theorem pred_plu {P : Finset (Finset (Fin n))} {s : Finset (Fin n)} {h : s.Nonempty} :
    pred P (plu s h) ↔ s ∈ P := by simp [pred, plu]

theorem distributive_iff (P : Finset (Finset (Fin 2))) :
    PluralLogic.Distributive (pred P) ↔ Distributive P := by
  have h1 (a : Fin 2) : Plurality.single a = plu {a} (singleton_nonempty a) :=
    Plurality.ext_iff.mpr fun b => by simp [Plurality.single, plu]
  simp only [PluralLogic.Distributive, Distributive, h1, pred_plu, mem_filter, mem_univ, true_and]
  refine ⟨fun h s hs => by simpa using h (plu s hs), fun h X => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_plu X
  simpa using h s hs

theorem cumulative_iff (P : Finset (Finset (Fin 2))) :
    PluralLogic.Cumulative (pred P) ↔ Cumulative P := by
  have h1 {s t : Finset (Fin 2)} (hs : s.Nonempty) (ht : t.Nonempty) :
      (plu s hs).union (plu t ht) = plu (s ∪ t) (hs.mono subset_union_left) :=
    Plurality.ext_iff.mpr fun b => by simp [Plurality.union, plu]
  rw [PluralLogic.cumulative_iff_union]
  simp only [Cumulative, mem_filter, mem_univ, true_and]
  refine ⟨fun h s hs t ht => by simpa [h1] using h (plu s hs) (plu t ht), fun h X Y => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_plu X
  obtain ⟨t, ht, rfl⟩ := exists_plu Y
  simpa [h1] using h s hs t ht

theorem divisive_iff (P : Finset (Finset (Fin 2))) :
    PluralLogic.Divisive (pred P) ↔ Divisive P := by
  have h1 {s t : Finset (Fin 2)} (hs : s.Nonempty) (ht : t.Nonempty) :
      plu t ht ≤ plu s hs ↔ t ⊆ s := Finset.coe_subset
  simp only [PluralLogic.Divisive, Divisive, mem_filter, mem_univ, true_and]
  refine ⟨fun h s hs t ht => by simpa [h1] using h (plu s hs) (plu t ht), fun h X Y => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_plu X
  obtain ⟨t, ht, rfl⟩ := exists_plu Y
  simpa [h1] using h s hs t ht

-- Of the 8 predicates of pluralities of two things, 4 are distributive, 7 are cumulative and 5 are
-- divisive. The one that is not cumulative holds of each of the two, but not of both together.
#guard #{P ∈ (pluralities 2).powerset | Distributive P} = 4 &&
  #{P ∈ (pluralities 2).powerset | Cumulative P} = 7 &&
  #{P ∈ (pluralities 2).powerset | Divisive P} = 5

/-! ### Relations between groups -/

/-- A set of pairs of finite sets as a relation between pluralities. -/
def rel (R : Finset (Finset (Fin 2) × Finset (Fin 2))) (X Y : Plurality (Fin 2)) : Prop :=
  ∃ p ∈ R, (p.1 : Set _) = X.1 ∧ (p.2 : Set _) = Y.1

@[simp]
theorem rel_plu {R : Finset (Finset (Fin 2) × Finset (Fin 2))} {s t : Finset (Fin 2)}
    {hs : s.Nonempty} {ht : t.Nonempty} : rel R (plu s hs) (plu t ht) ↔ (s, t) ∈ R := by
  simp [rel, plu]

/-- The cover reading, checked one by one: everybody on either side belongs to a pair in `R` that
stays within the two sides. -/
abbrev Cover (R : Finset (Finset (Fin 2) × Finset (Fin 2))) (s t : Finset (Fin 2)) : Prop :=
  (∀ a ∈ s, ∃ p ∈ R, p.1 ⊆ s ∧ p.2 ⊆ t ∧ a ∈ p.1) ∧
    ∀ b ∈ t, ∃ p ∈ R, p.1 ⊆ s ∧ p.2 ⊆ t ∧ b ∈ p.2

theorem covered₂_iff {R : Finset (Finset (Fin 2) × Finset (Fin 2))}
    (hR : ∀ p ∈ R, p.1.Nonempty ∧ p.2.Nonempty) {s t : Finset (Fin 2)} {hs : s.Nonempty}
    {ht : t.Nonempty} : covered₂ (rel R) (plu s hs) (plu t ht) ↔ Cover R s t := by
  constructor
  · rintro ⟨C, hX, hY, hC⟩
    rw [PluralLogic.isCover_iff] at hX hY
    have key (c) (hc : c ∈ C) : ∃ p ∈ R, p.1 ⊆ s ∧ p.2 ⊆ t ∧ (p.1 : Set _) = c.1.1 ∧
        (p.2 : Set _) = c.2.1 := by
      obtain ⟨p, hp, h1, h2⟩ := hC c hc
      refine ⟨p, hp, ?_, ?_, h1, h2⟩
      · exact Finset.coe_subset.mp (h1 ▸ hX.1 _ ⟨c, hc, rfl⟩)
      · exact Finset.coe_subset.mp (h2 ▸ hY.1 _ ⟨c, hc, rfl⟩)
    constructor
    · intro a ha
      obtain ⟨_, ⟨c, hc, rfl⟩, hac⟩ := hX.2 a ha
      obtain ⟨p, hp, h1, h2, h3, -⟩ := key c hc
      exact ⟨p, hp, h1, h2, Finset.mem_coe.mp (h3 ▸ hac)⟩
    · intro b hb
      obtain ⟨_, ⟨c, hc, rfl⟩, hbc⟩ := hY.2 b hb
      obtain ⟨p, hp, h1, h2, -, h4⟩ := key c hc
      exact ⟨p, hp, h1, h2, Finset.mem_coe.mp (h4 ▸ hbc)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨{c | rel R c.1 c.2 ∧ c.1 ≤ plu s hs ∧ c.2 ≤ plu t ht},
      PluralLogic.isCover_iff.mpr ⟨?_, fun a ha => ?_⟩,
      PluralLogic.isCover_iff.mpr ⟨?_, fun b hb => ?_⟩, fun c hc => hc.1⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact hc.2.1
    · obtain ⟨p, hp, hps, hpt, hap⟩ := h1 a ha
      exact ⟨_, ⟨(plu p.1 (hR p hp).1, plu p.2 (hR p hp).2),
        ⟨rel_plu.mpr hp, Finset.coe_subset.mpr hps, Finset.coe_subset.mpr hpt⟩, rfl⟩, hap⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact hc.2.2
    · obtain ⟨p, hp, hps, hpt, hbp⟩ := h2 b hb
      exact ⟨_, ⟨(plu p.1 (hR p hp).1, plu p.2 (hR p hp).2),
        ⟨rel_plu.mpr hp, Finset.coe_subset.mpr hps, Finset.coe_subset.mpr hpt⟩, rfl⟩, hbp⟩

/-- All relations between pluralities of two things and pluralities of two things. -/
def relations : Finset (Finset (Finset (Fin 2) × Finset (Fin 2))) :=
  (pluralities 2 ×ˢ pluralities 2).powerset

/-- `R` contains all pairs that the cover reading allows. -/
abbrev Closed (R : Finset (Finset (Fin 2) × Finset (Fin 2))) : Prop :=
  ∀ p ∈ pluralities 2 ×ˢ pluralities 2, Cover R p.1 p.2 → p ∈ R

instance : DecidablePred Closed := fun _ => Finset.decidableDforallFinset

theorem cumulative₂_iff {R : Finset (Finset (Fin 2) × Finset (Fin 2))} (hR : R ∈ relations) :
    Cumulative₂ (rel R) ↔ Closed R := by
  have hR' : ∀ p ∈ R, p.1.Nonempty ∧ p.2.Nonempty := fun p hp => by
    simpa using mem_powerset.mp hR hp
  constructor
  · rintro h ⟨s, t⟩ hp hC
    obtain ⟨hs, ht⟩ : s.Nonempty ∧ t.Nonempty := by simpa using hp
    exact rel_plu.mp ((PluralLogic.covered₂_le_iff h).mpr le_rfl (plu s hs) (plu t ht)
      ((covered₂_iff hR').mpr hC))
  · intro h C X Y hX hY hC
    obtain ⟨s, hs, rfl⟩ := exists_plu X
    obtain ⟨t, ht, rfl⟩ := exists_plu Y
    exact rel_plu.mpr (h (s, t) (by simp [hs, ht]) ((covered₂_iff hR').mp ⟨C, hX, hY, hC⟩))

-- For all 512 relations: the cover reading allows what one gets by putting two pairs together. More
-- than two are not needed here. So a relation is closed iff it is closed under this step.
#guard #relations = 512
#guard decide <| ∀ R ∈ relations, ∀ p ∈ pluralities 2 ×ˢ pluralities 2,
  (Cover R p.1 p.2 ↔ ∃ q ∈ R, ∃ r ∈ R, q.1 ∪ r.1 = p.1 ∧ q.2 ∪ r.2 = p.2)
#guard decide <| ∀ R ∈ relations, (Closed R ↔ ∀ q ∈ R, ∀ r ∈ R, (q.1 ∪ r.1, q.2 ∪ r.2) ∈ R)

end Library

/-! ### Critics who admire only one another -/

section Critics

open PluralLogic (Selfless critics criticsStructure Holds geachKaplan IsCritic Admires)

/-- The three people whose numbers are digits 1 of `c` are critics, and `a` admires `b` if `m` has
the digit `3 a + b`. -/
abbrev people (c m : ℕ) : critics.Structure (Fin 3) :=
  criticsStructure (fun a => c.testBit a = true) fun a b => m.testBit (3 * a + b) = true

instance decSelfless (c m : ℕ) : ∀ n a, Decidable (@Selfless _ (people c m) n a)
  | 0, a => inferInstanceAs (Decidable (c.testBit a = true ∧ ¬ m.testBit (3 * a + a) = true))
  | n + 1, a =>
    have := decSelfless c m n
    inferInstanceAs (Decidable ((c.testBit a = true ∧ ¬ m.testBit (3 * a + a) = true) ∧
      ∀ b : Fin 3, m.testBit (3 * a + b) = true → @Selfless _ (people c m) n b))

/-- There are some critics among the three who admire only one another. -/
abbrev Some (c m : ℕ) : Prop := ∃ s : Finset (Fin 3), s.Nonempty ∧ (∀ a ∈ s, c.testBit a = true) ∧
  ∀ a ∈ s, ∀ b : Fin 3, m.testBit (3 * a + b) = true → b ∈ s ∧ a ≠ b

theorem holds_iff (c m : ℕ) : @Holds _ _ (Fin 3) (people c m) _
    (geachKaplan : PluralLogic.Sentence critics PluralLogic.Signature.empty.{0}) ↔ Some c m := by
  classical
  let _ := people c m
  rw [PluralLogic.holds_geachKaplan_iff]
  constructor
  · rintro ⟨X, hX, hC, h⟩
    exact ⟨X.toFinset, by simpa using hX, fun a ha => hC a (by simpa using ha), fun a ha b hab => by
      simpa using h a b (by simpa using ha) hab⟩
  · rintro ⟨s, hs, hC, h⟩
    exact ⟨s, hs, fun a ha => hC a ha, fun a b ha hab => h a ha b hab⟩

-- All sets of critics among three people and all relations of admiration: the sentence is true iff
-- some critic satisfies `Selfless 2`. The condition `Selfless 1` is not enough.
#guard (List.range 8).all fun c => (List.range 512).all fun m =>
  decide (Some c m ↔ ∃ a, @Selfless _ (people c m) 2 a)
#guard (List.range 8).any fun c => (List.range 512).any fun m =>
  decide (¬ Some c m ∧ ∃ a, @Selfless _ (people c m) 1 a)

end Critics

end PluralLogicTest.Exhaustive
