/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Powerset
public import PluralLogic.Axioms

/-!
# Cantor's theorem for pluralities

If there are at least two things, then there are more pluralities than things. So the things cannot
stand proxy for the pluralities.

* `not_coding`: no relation gives every plurality in `D` a code of its own, if `D` contains the
  one- and two-membered pluralities and the diagonal plurality.
* `not_injective`, `not_surjective`: the usual form, for functions from pluralities to things and
  from things to pluralities. `mk_lt_mk_plurality` is the statement about cardinal numbers.
* `IsHenkin.not_definable_coding`: in a Henkin model with at least two things, no formula of plural
  logic defines such a coding. This also holds where the plural quantifiers have a small range.
* `single_bijective_iff`: with a single thing there is no such theorem, since then there is exactly
  one plurality. The empty plurality, which would be the second one, does not exist.
* `card_plurality`: `n` things form `2 ^ n - 1` pluralities.

## References

* S. Florio and Ø. Linnebo, *The Many and the One* (2021), on the plural version of Cantor's theorem
-/

@[expose] public section

namespace PluralLogic

open FirstOrder Language Function Cardinal

universe u v w x

variable {M : Type x}

/-! ### The diagonal argument -/

/-- The things that code a plurality in `D` to which they do not belong. -/
def diagonal (D : Set (Plurality M)) (R : M → Plurality M → Prop) : Set M :=
  {a | ∃ X ∈ D, R a X ∧ a ∉ X.1}

/-- **No coding of pluralities by things.** Let there be at least two things. Let `D` contain all
pluralities with one or two members, and also the diagonal plurality if there is one. Then it is
impossible that every plurality in `D` has a code and no thing codes two pluralities in `D`. -/
theorem not_coding [Nontrivial M] {D : Set (Plurality M)} {R : M → Plurality M → Prop}
    (hpair : ∀ a b : M, (⟨{a, b}, Set.insert_nonempty _ _⟩ : Plurality M) ∈ D)
    (hdiag : ∀ h : (diagonal D R).Nonempty, (⟨_, h⟩ : Plurality M) ∈ D)
    (hcode : ∀ X ∈ D, ∃ a, R a X) (huniq : ∀ a, ∀ X ∈ D, ∀ Y ∈ D, R a X → R a Y → X = Y) :
    False := by
  rcases (diagonal D R).eq_empty_or_nonempty with h | h
  · have hself {a : M} {X : Plurality M} (hX : X ∈ D) (ha : R a X) : a ∈ X.1 := by
      by_contra hn
      exact (h ▸ ⟨X, hX, ha, hn⟩ : a ∈ (∅ : Set M))
    have hone (a : M) : R a ⟨{a, a}, Set.insert_nonempty _ _⟩ := by
      obtain ⟨b, hb⟩ := hcode _ (hpair a a)
      have : b = a := by simpa using hself (hpair a a) hb
      exact this ▸ hb
    obtain ⟨a, b, hab⟩ := exists_pair_ne M
    obtain ⟨c, hc⟩ := hcode _ (hpair a b)
    have hc' := huniq c _ (hpair a b) _ (hpair c c) hc (hone c)
    have h₁ : a = c := by simpa using (Plurality.ext_iff.mp hc' a).mp (by simp)
    have h₂ : b = c := by simpa using (Plurality.ext_iff.mp hc' b).mp (by simp)
    exact hab (h₁.trans h₂.symm)
  · obtain ⟨d, hd⟩ := hcode _ (hdiag h)
    by_cases hd' : d ∈ diagonal D R
    · obtain ⟨X, hX, hdX, hn⟩ := id hd'
      rw [huniq d X hX _ (hdiag h) hdX hd] at hn
      exact hn hd'
    · exact hd' ⟨_, hdiag h, hd, hd'⟩

/-- **Cantor's theorem for pluralities**: with at least two things, two pluralities always share
their value under a function from pluralities to things. -/
theorem not_injective [Nontrivial M] (f : Plurality M → M) : ¬ Injective f := fun hf =>
  not_coding (D := Set.univ) (R := fun a X => f X = a) (fun _ _ => trivial) (fun _ => trivial)
    (fun X _ => ⟨f X, rfl⟩) fun _ _ _ _ _ h h' => hf (h.trans h'.symm)

/-- With at least two things, no function from things to pluralities reaches every plurality. -/
theorem not_surjective [Nontrivial M] (f : M → Plurality M) : ¬ Surjective f := fun hf =>
  not_coding (D := Set.univ) (R := fun a X => f a = X) (fun _ _ => trivial) (fun _ => trivial)
    (fun X _ => hf X) fun _ _ _ _ _ h h' => h.symm.trans h'

/-- Different things form different pluralities with one member. -/
theorem Plurality.single_injective : Injective (Plurality.single : M → Plurality M) :=
  fun _ _ h => Set.singleton_injective (congrArg Subtype.val h)

/-- **There are more pluralities than things**, if there are at least two things. -/
theorem mk_lt_mk_plurality [Nontrivial M] : #M < #(Plurality M) := by
  refine lt_of_le_of_ne (mk_le_of_injective Plurality.single_injective) fun h => ?_
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact not_surjective e e.surjective

/-- Every plurality consists of a single thing iff there is at most one thing. -/
theorem single_bijective_iff :
    Bijective (Plurality.single : M → Plurality M) ↔ Subsingleton M := by
  constructor
  · intro h
    by_contra hM
    have := not_subsingleton_iff_nontrivial.mp hM
    exact not_surjective _ h.surjective
  · refine fun hM => ⟨Plurality.single_injective, fun X => ?_⟩
    obtain ⟨a, ha⟩ := X.2
    refine ⟨a, Plurality.ext_iff.mpr fun b => ?_⟩
    rw [Subsingleton.elim b a]
    exact iff_of_true rfl ha

/-- `n` things form `2 ^ n - 1` pluralities. -/
theorem card_plurality [Finite M] : Nat.card (Plurality M) = 2 ^ Nat.card M - 1 := by
  classical
  have := Fintype.ofFinite M
  have h : {s : Set M | s.Nonempty} = {∅}ᶜ := Set.ext fun _ => Set.ne_empty_iff_nonempty.symm
  rw [show Nat.card (Plurality M) = Nat.card ({∅}ᶜ : Set (Set M)) from
    congrArg (fun S : Set (Set M) => Nat.card S) h]
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
  simp

/-! ### Definable codings -/

section Definable

variable {L : Language.{u, v}} {σ : Signature.{w}} {m n : ℕ} [L.Structure M] [Interp σ M]
  {D : Set (Plurality M)}

/-- A Henkin model has all pluralities with one or two members. -/
theorem IsHenkin.pair_mem (hD : IsHenkin L σ D) (a b : M) :
    (⟨{a, b}, Set.insert_nonempty _ _⟩ : Plurality M) ∈ D := by
  have h := hD.comprehension_mem (m := 2) (n := 0)
    (Formula.or (.equal lastVar (.var 0)) (.equal lastVar (.var 1))) ![a, b] Fin.elim0
    (fun i => i.elim0)
  have hs : {c | ((Formula.or (.equal lastVar (.var 0)) (.equal lastVar (.var 1)) :
      Formula L σ 3 0)).Realize D (push ![a, b] c) Fin.elim0} = {a, b} := by
    ext c
    have h0 : push ![a, b] c 0 = a := rfl
    have h1 : push ![a, b] c 1 = b := rfl
    simp only [Set.mem_ofPred_eq, Formula.realize_or, Formula.realize_equal, Term.realize_var,
      push_last, h0, h1]
    rfl
  simp only [hs] at h
  exact h ⟨a, .inl rfl⟩

/-- A Henkin model has all pluralities with one member. -/
theorem IsHenkin.single_mem (hD : IsHenkin L σ D) (a : M) : Plurality.single a ∈ D := by
  have : Plurality.single a = ⟨{a, a}, Set.insert_nonempty _ _⟩ :=
    Subtype.ext (Set.pair_eq_singleton a).symm
  exact this ▸ hD.pair_mem a a

/-- **No formula codes pluralities by things.** Take a Henkin model with at least two things, and a
formula `φ` that may contain further variables with the values `v` and `V`. Then it is impossible
that for any `xx` there is an `x` with `φ x xx`, and that `φ x xx` and `φ x yy` always imply that
`xx` are `yy`. -/
theorem IsHenkin.not_definable_coding [Nontrivial M] (hD : IsHenkin L σ D)
    (φ : Formula L σ (m + 1) (n + 1)) (v : Fin m → M) (V : Fin n → Plurality M)
    (hV : ∀ i, V i ∈ D) :
    ¬ ((∀ X ∈ D, ∃ a, φ.Realize D (push v a) (push V X)) ∧
      ∀ a, ∀ X ∈ D, ∀ Y ∈ D, φ.Realize D (push v a) (push V X) →
        φ.Realize D (push v a) (push V Y) → X = Y) := by
  rintro ⟨hcode, huniq⟩
  refine not_coding (R := fun a X => φ.Realize D (push v a) (push V X)) hD.pair_mem ?_ hcode huniq
  have := hD.comprehension_mem (Formula.exP (φ.and (.not (.oneOf lastVar (.var (Fin.last n))))))
    v V hV
  simp only [Formula.realize_exP, Formula.realize_and, Formula.realize_not, Formula.realize_oneOf,
    Term.realize_var, push_last, PTerm.realize] at this
  exact this

end Definable

end PluralLogic
