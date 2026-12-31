/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import PluralLogic.Basic

/-!
# The axioms of plural logic

The theory `PFO+` has, besides the logic of its quantifiers, these axioms (Linnebo, § 1.2):

* `comprehension φ`: if something is `φ`, then there are some things such that a thing is one of
  them iff it is `φ`. There is an instance for every formula, which may have further variables.
* `nonemptiness`: for any things, something is one of them.
* `indiscernibility φ`: things with the same members satisfy the same formulas.

In the *Henkin semantics* the plural quantifiers run over a set `D` of pluralities that is closed
under comprehension: `IsHenkin D`.

* `isHenkin_iff`: `D` is such a set iff it contains the values of the plural constants and all
  instances of comprehension are true.
* `isHenkin_univ`: the full semantics is a special case, so it satisfies comprehension.
* `realize_nonemptiness`, `realize_indiscernibility`: the other axioms are true for every `D`.

The library has no proof system. The statements here say that the axioms are true, not that
something can be proved from them.

## References

* Ø. Linnebo, *Plural Quantification*, Stanford Encyclopedia of Philosophy, § 1.2
* S. Florio and Ø. Linnebo, *The Many and the One* (2021), chapter 8, *On the Innocence
  and Determinacy of Plural Quantification*
-/

@[expose] public section

namespace PluralLogic

open FirstOrder Formula

universe u v w x

variable {L : Language.{u, v}} {σ : Signature.{w}} {m n : ℕ}

/-- The last singular variable, the one that the innermost singular quantifier binds. -/
abbrev lastVar : L.Term (Fin (m + 1)) := .var (Fin.last m)

/-- **Plural comprehension**: if something is `φ`, there are the things that are `φ`. -/
def comprehension (φ : Formula L σ (m + 1) n) : Formula L σ m n :=
  φ.ex.imp (exP (all ((oneOf lastVar (.var (Fin.last n))).iff (φ.rename id Fin.castSucc))))

/-- For any things, something is one of them. -/
def nonemptiness : Formula L σ m n := allP (ex (oneOf lastVar (.var (Fin.last n))))

/-- **Indiscernibility**: if the same things are among `xx` and among `yy`, then `xx` are `φ` iff
`yy` are `φ`. Here `φ` says something about its last plural variable. -/
def indiscernibility (φ : Formula L σ m (n + 1)) : Formula L σ m n :=
  allP (allP ((all ((oneOf lastVar (.var (Fin.last n).castSucc)).iff
      (oneOf lastVar (.var (Fin.last (n + 1)))))).imp
    ((φ.rename id (push (Fin.castSucc ∘ Fin.castSucc) (Fin.last n).castSucc)).iff
      (φ.rename id (push (Fin.castSucc ∘ Fin.castSucc) (Fin.last (n + 1)))))))

/-! ### Universal closure -/

/-- Bind all free singular variables by universal quantifiers. -/
def closeS : ∀ {m n : ℕ}, Formula L σ m n → Formula L σ 0 n
  | 0, _, φ => φ
  | _ + 1, _, φ => closeS φ.all

/-- Bind all free variables by universal quantifiers. -/
def close : ∀ {m n : ℕ}, Formula L σ m n → Sentence L σ
  | _, 0, φ => closeS φ
  | _, _ + 1, φ => close φ.allP

variable {M : Type x} [L.Structure M] [Interp σ M] {D : Set (Plurality M)}

/-- `closeS φ` is true iff `φ` is true for all values of the singular variables. -/
theorem realize_closeS {φ : Formula L σ m n} {V : Fin n → Plurality M} :
    (closeS φ).Realize D Fin.elim0 V ↔ ∀ v, φ.Realize D v V := by
  induction m with
  | zero =>
    refine ⟨fun h v => ?_, fun h => h _⟩
    rwa [Subsingleton.elim v Fin.elim0]
  | succ m ih =>
    rw [closeS, ih]
    refine ⟨fun h v => ?_, fun h v a => h _⟩
    have := h (Fin.init v) (v (Fin.last m))
    rwa [push, Fin.snoc_init_self] at this

/-- The universal closure is true iff the formula is true for all values from the domain. -/
theorem realize_close {φ : Formula L σ m n} : (close φ).Realize D Fin.elim0 Fin.elim0 ↔
    ∀ v V, (∀ i, V i ∈ D) → φ.Realize D v V := by
  induction n with
  | zero =>
    rw [close, realize_closeS]
    refine ⟨fun h v V _ => ?_, fun h v => h v _ fun i => i.elim0⟩
    rw [Subsingleton.elim V Fin.elim0]
    exact h v
  | succ n ih =>
    rw [close, ih]
    refine ⟨fun h v V hV => ?_, fun h v V hV X hX => h v _ fun i => ?_⟩
    · have := h v (Fin.init V) (fun i => hV _) (V (Fin.last n)) (hV _)
      rwa [push, Fin.snoc_init_self] at this
    · induction i using Fin.lastCases with
      | last => simpa using hX
      | cast i => simpa using hV i

/-! ### Truth of the axioms -/

variable (L σ) in
/-- `D` is the range of the plural quantifiers of a *Henkin model*: it contains the values of the
plural constants, and for every formula `φ` that is true of something, with values from `D` for the
other plural variables, it contains the plurality of the things that are `φ`. -/
structure IsHenkin (D : Set (Plurality M)) : Prop where
  /-- The plural constants stand for pluralities in `D`. -/
  const_mem : ∀ c : σ.Const, Interp.const c ∈ D
  /-- `D` is closed under comprehension. -/
  comprehension_mem : ∀ {m n : ℕ} (φ : Formula L σ (m + 1) n) (v : Fin m → M)
    (V : Fin n → Plurality M), (∀ i, V i ∈ D) → ∀ h : {a | φ.Realize D (push v a) V}.Nonempty,
      (⟨_, h⟩ : Plurality M) ∈ D

/-- An instance of comprehension is true iff the plurality of the things that are `φ` is in `D`, if
there are such things. -/
theorem realize_comprehension {φ : Formula L σ (m + 1) n} {v : Fin m → M}
    {V : Fin n → Plurality M} : (comprehension φ).Realize D v V ↔
      ∀ h : {a | φ.Realize D (push v a) V}.Nonempty, (⟨_, h⟩ : Plurality M) ∈ D := by
  simp only [comprehension, realize_imp, realize_ex, realize_exP, realize_all, realize_iff,
    realize_oneOf, Language.Term.realize_var, push_last, PTerm.realize, realize_rename,
    Function.comp_id, push_comp_castSucc]
  constructor
  · intro h h'
    obtain ⟨X, hX, hX'⟩ := h h'
    have : (⟨_, h'⟩ : Plurality M) = X := Plurality.ext_iff.mpr fun a => (hX' a).symm
    exact this ▸ hX
  · exact fun h h' => ⟨_, h h', fun a => .rfl⟩

/-- **Henkin models are the models of comprehension.** -/
theorem isHenkin_iff : IsHenkin L σ D ↔ (∀ c : σ.Const, Interp.const c ∈ D) ∧
    ∀ (m n : ℕ) (φ : Formula L σ (m + 1) n),
      (close (comprehension φ)).Realize D Fin.elim0 Fin.elim0 := by
  simp only [realize_close, realize_comprehension]
  exact ⟨fun h => ⟨h.1, fun m n φ v V hV => h.2 φ v V hV⟩,
    fun h => ⟨h.1, fun φ v V hV => h.2 _ _ φ v V hV⟩⟩

/-- The full semantics is a special case of the Henkin semantics. -/
theorem isHenkin_univ : IsHenkin L σ (Set.univ : Set (Plurality M)) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- Every instance of comprehension is true in the full semantics. -/
theorem holds_comprehension (φ : Formula L σ (m + 1) n) : Holds M (close (comprehension φ)) :=
  (isHenkin_iff.mp isHenkin_univ).2 m n φ

/-- Pluralities are not empty, whatever the range of the plural quantifiers. -/
theorem realize_nonemptiness (v : Fin m → M) (V : Fin n → Plurality M) :
    (nonemptiness : Formula L σ m n).Realize D v V := by
  simp only [nonemptiness, realize_allP, realize_ex, realize_oneOf, Language.Term.realize_var,
    push_last, PTerm.realize]
  exact fun X _ => X.2

/-- Pluralities with the same members satisfy the same formulas. -/
theorem realize_indiscernibility (φ : Formula L σ m (n + 1)) (v : Fin m → M)
    (V : Fin n → Plurality M) : (indiscernibility φ).Realize D v V := by
  simp only [indiscernibility, realize_allP, realize_imp, realize_all, realize_iff, realize_oneOf,
    Language.Term.realize_var, push_last, PTerm.realize, push_castSucc, realize_rename, comp_push,
    ← Function.comp_assoc, push_comp_castSucc]
  intro X _ Y _ h
  rw [Plurality.ext_iff.mpr h]

end PluralLogic
