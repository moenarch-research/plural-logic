/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.ModelTheory.Semantics

/-!
# The language of plural logic and its semantics

Plural logic adds to first-order logic variables for *some things*, `xx`, `yy`, …, and the relation
`x ≺ xx`: `x` *is one of* `xx`. The language `PFO+` also has collective predicates, which are true
of some things together, such as "`xx` surround the building".

The first-order part is Mathlib's: function and relation symbols come from a
`FirstOrder.Language`, and singular terms are Mathlib's `Term`. A `Signature` adds plural constants
and predicates with `j` singular and `k` plural places. In a formula of type `Formula L σ m n` there
are `m` singular and `n` plural variables in scope. They are numbered; a quantifier binds the last
one, as in Mathlib's `BoundedFormula`.

* `Plurality M`: the values of plural variables, the nonempty subsets of `M`. This is the set-based
  semantics. Whether plurals *are* sets, or commit us to sets, is a question that it leaves open.
* `Formula.Realize D φ v V`: truth in `M`, where the plural quantifiers run over the pluralities in
  `D`. With `D = Set.univ` this is the *full* semantics. Other choices give the Henkin semantics;
  see `PluralLogic.Axioms`.
* `Holds M φ`: truth of a sentence in the full semantics.
* `Formula.rename`: change of variables, with `realize_rename`.
* `ofFirstOrder`: Mathlib's first-order formulas are plural formulas with the same truth
  conditions (`realize_ofFirstOrder`).

A plurality may consist of one thing. There is no empty plurality.

## References

* G. Boolos, *To Be Is to Be a Value of a Variable (or to Be Some Values of Some Variables)*,
  Journal of Philosophy 81 (1984)
* Ø. Linnebo, *Plural Quantification*, Stanford Encyclopedia of Philosophy, § 1
* A. Oliver and T. Smiley, *Plural Logic* (2013)
* S. Florio and Ø. Linnebo, *The Many and the One* (2021)
-/

@[expose] public section

namespace PluralLogic

open FirstOrder

universe u v w x

/-- A plurality of things from `M`: a nonempty set. -/
abbrev Plurality (M : Type*) := {s : Set M // s.Nonempty}

namespace Plurality

variable {M : Type*}

/-- The plurality that consists of one thing. -/
def single (a : M) : Plurality M := ⟨{a}, Set.singleton_nonempty a⟩

/-- `xx` and `yy` together. -/
def union (X Y : Plurality M) : Plurality M := ⟨X.1 ∪ Y.1, X.2.mono Set.subset_union_left⟩

/-- All things together. -/
def all (M : Type*) [Nonempty M] : Plurality M := ⟨Set.univ, Set.univ_nonempty⟩

/-- Pluralities with the same members are the same. -/
theorem ext_iff {X Y : Plurality M} : X = Y ↔ ∀ a, a ∈ X.1 ↔ a ∈ Y.1 := by
  rw [Subtype.ext_iff, Set.ext_iff]

end Plurality

/-- The plural part of a signature: plural constants, and predicates with `j` singular and `k`
plural places. -/
structure Signature where
  /-- Plural constants, such as "the Hebrides". -/
  Const : Type w
  /-- Predicates with `j` singular and `k` plural places. -/
  Pred : ℕ → ℕ → Type w

/-- The signature of `PFO`: no plural constants, and no plural predicates besides `≺`. -/
def Signature.empty : Signature.{w} := ⟨PEmpty, fun _ _ => PEmpty⟩

/-- An interpretation of the plural part of a signature. -/
class Interp (σ : Signature.{w}) (M : Type x) where
  /-- The things that a plural constant stands for. -/
  const : σ.Const → Plurality M
  /-- When a predicate is true of some things and pluralities of things. -/
  pred : ∀ {j k : ℕ}, σ.Pred j k → (Fin j → M) → (Fin k → Plurality M) → Prop

instance (M : Type x) : Interp Signature.empty.{w} M := ⟨PEmpty.elim, fun C => C.elim⟩

/-- Plural terms: variables and constants. -/
inductive PTerm (σ : Signature.{w}) (n : ℕ) : Type w
  /-- A plural variable. -/
  | var (X : Fin n)
  /-- A plural constant. -/
  | const (c : σ.Const)

/-- The formulas of plural logic with `m` singular and `n` plural variables in scope. -/
inductive Formula (L : Language.{u, v}) (σ : Signature.{w}) : ℕ → ℕ → Type max u v w
  /-- Falsity. -/
  | falsum {m n} : Formula L σ m n
  /-- Identity of things. -/
  | equal {m n} (t₁ t₂ : L.Term (Fin m)) : Formula L σ m n
  /-- A relation between things. -/
  | rel {m n l} (R : L.Relations l) (ts : Fin l → L.Term (Fin m)) : Formula L σ m n
  /-- `t ≺ T`: `t` is one of `T`. -/
  | oneOf {m n} (t : L.Term (Fin m)) (T : PTerm σ n) : Formula L σ m n
  /-- A predicate with singular and plural places. -/
  | coll {m n j k} (C : σ.Pred j k) (ts : Fin j → L.Term (Fin m)) (Ts : Fin k → PTerm σ n) :
      Formula L σ m n
  /-- The conditional. -/
  | imp {m n} (φ ψ : Formula L σ m n) : Formula L σ m n
  /-- For every thing. -/
  | all {m n} (φ : Formula L σ (m + 1) n) : Formula L σ m n
  /-- For any things. -/
  | allP {m n} (φ : Formula L σ m (n + 1)) : Formula L σ m n

/-- A sentence has no free variables. -/
abbrev Sentence (L : Language.{u, v}) (σ : Signature.{w}) := Formula L σ 0 0

variable {L : Language.{u, v}} {σ : Signature.{w}} {m n m' n' : ℕ}

namespace Formula

/-- Negation. -/
def not (φ : Formula L σ m n) : Formula L σ m n := φ.imp falsum

/-- Conjunction. -/
def and (φ ψ : Formula L σ m n) : Formula L σ m n := (φ.imp ψ.not).not

/-- Disjunction. -/
def or (φ ψ : Formula L σ m n) : Formula L σ m n := φ.not.imp ψ

/-- The biconditional. -/
def iff (φ ψ : Formula L σ m n) : Formula L σ m n := (φ.imp ψ).and (ψ.imp φ)

/-- For some thing. -/
def ex (φ : Formula L σ (m + 1) n) : Formula L σ m n := φ.not.all.not

/-- For some things. -/
def exP (φ : Formula L σ m (n + 1)) : Formula L σ m n := φ.not.allP.not

end Formula

/-! ### Semantics -/

section Semantics

variable {M : Type x}

/-- The things that a plural term stands for. -/
def PTerm.realize [Interp σ M] (V : Fin n → Plurality M) : PTerm σ n → Plurality M
  | .var X => V X
  | .const c => Interp.const c

/-- Add one value to an assignment. -/
def push {α : Type*} (v : Fin m → α) (a : α) : Fin (m + 1) → α := Fin.snoc (α := fun _ => α) v a

@[simp]
theorem push_last {α : Type*} (v : Fin m → α) (a : α) : push v a (Fin.last m) = a :=
  Fin.snoc_last (α := fun _ => α) a v

@[simp]
theorem push_castSucc {α : Type*} (v : Fin m → α) (a : α) (i : Fin m) : push v a i.castSucc = v i :=
  Fin.snoc_castSucc (α := fun _ => α) a v i

theorem push_comp_castSucc {α : Type*} (v : Fin m → α) (a : α) : push v a ∘ Fin.castSucc = v :=
  funext fun i => push_castSucc v a i

theorem comp_push {α β : Type*} (f : α → β) (v : Fin m → α) (a : α) :
    f ∘ push v a = push (f ∘ v) (f a) := by
  ext1 i
  induction i using Fin.lastCases <;> simp

variable [L.Structure M] [Interp σ M]

/-- Truth of a formula, where the plural quantifiers run over the pluralities in `D`. -/
def Formula.Realize (D : Set (Plurality M)) :
    ∀ {m n : ℕ}, Formula L σ m n → (Fin m → M) → (Fin n → Plurality M) → Prop
  | _, _, falsum, _, _ => False
  | _, _, equal t₁ t₂, v, _ => t₁.realize v = t₂.realize v
  | _, _, rel R ts, v, _ => Language.Structure.RelMap R fun i => (ts i).realize v
  | _, _, oneOf t T, v, V => t.realize v ∈ (T.realize V).1
  | _, _, coll C ts Ts, v, V => Interp.pred C (fun i => (ts i).realize v) fun i => (Ts i).realize V
  | _, _, imp φ ψ, v, V => φ.Realize D v V → ψ.Realize D v V
  | _, _, all φ, v, V => ∀ a, φ.Realize D (push v a) V
  | _, _, allP φ, v, V => ∀ X ∈ D, φ.Realize D v (push V X)

variable (M) in
/-- Truth of a sentence in the full semantics: plural quantifiers run over all pluralities. -/
def Holds (φ : Sentence L σ) : Prop := φ.Realize (M := M) Set.univ Fin.elim0 Fin.elim0

namespace Formula

variable {D : Set (Plurality M)} {v : Fin m → M} {V : Fin n → Plurality M}

@[simp] theorem realize_falsum : (falsum : Formula L σ m n).Realize D v V ↔ False := .rfl

@[simp] theorem realize_equal {t₁ t₂ : L.Term (Fin m)} :
    (equal t₁ t₂ : Formula L σ m n).Realize D v V ↔ t₁.realize v = t₂.realize v := .rfl

@[simp] theorem realize_rel {l : ℕ} {R : L.Relations l} {ts : Fin l → L.Term (Fin m)} :
    (rel R ts : Formula L σ m n).Realize D v V ↔
      Language.Structure.RelMap R fun i => (ts i).realize v := .rfl

@[simp] theorem realize_oneOf {t : L.Term (Fin m)} {T : PTerm σ n} :
    (oneOf t T).Realize D v V ↔ t.realize v ∈ (T.realize V).1 := .rfl

@[simp] theorem realize_coll {j k : ℕ} {C : σ.Pred j k} {ts : Fin j → L.Term (Fin m)}
    {Ts : Fin k → PTerm σ n} : (coll C ts Ts).Realize D v V ↔
      Interp.pred C (fun i => (ts i).realize v) fun i => (Ts i).realize V := .rfl

@[simp] theorem realize_imp {φ ψ : Formula L σ m n} :
    (φ.imp ψ).Realize D v V ↔ (φ.Realize D v V → ψ.Realize D v V) := .rfl

@[simp] theorem realize_all {φ : Formula L σ (m + 1) n} :
    φ.all.Realize D v V ↔ ∀ a, φ.Realize D (push v a) V := .rfl

@[simp] theorem realize_allP {φ : Formula L σ m (n + 1)} :
    φ.allP.Realize D v V ↔ ∀ X ∈ D, φ.Realize D v (push V X) := .rfl

@[simp] theorem realize_not {φ : Formula L σ m n} : φ.not.Realize D v V ↔ ¬ φ.Realize D v V := .rfl

@[simp] theorem realize_and {φ ψ : Formula L σ m n} :
    (φ.and ψ).Realize D v V ↔ φ.Realize D v V ∧ ψ.Realize D v V := by simp [and]

@[simp] theorem realize_or {φ ψ : Formula L σ m n} :
    (φ.or ψ).Realize D v V ↔ φ.Realize D v V ∨ ψ.Realize D v V := by simp [or, or_iff_not_imp_left]

@[simp] theorem realize_iff {φ ψ : Formula L σ m n} :
    (φ.iff ψ).Realize D v V ↔ (φ.Realize D v V ↔ ψ.Realize D v V) := by simp [iff, iff_def]

@[simp] theorem realize_ex {φ : Formula L σ (m + 1) n} :
    φ.ex.Realize D v V ↔ ∃ a, φ.Realize D (push v a) V := by simp [ex]

@[simp] theorem realize_exP {φ : Formula L σ m (n + 1)} :
    φ.exP.Realize D v V ↔ ∃ X ∈ D, φ.Realize D v (push V X) := by simp [exP]

end Formula

/-! ### Change of variables -/

/-- A change of variables under one more quantifier. -/
def up (f : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) := push (Fin.castSucc ∘ f) (Fin.last m')

omit [L.Structure M] [Interp σ M] in
theorem push_comp_up {α : Type*} (f : Fin m → Fin m') (v : Fin m' → α) (a : α) :
    push v a ∘ up f = push (v ∘ f) a := by
  rw [up, comp_push, push_last, ← Function.comp_assoc, push_comp_castSucc]

/-- Change of variables in a plural term. -/
def PTerm.rename (g : Fin n → Fin n') : PTerm σ n → PTerm σ n'
  | .var X => .var (g X)
  | .const c => .const c

omit [L.Structure M] in
@[simp]
theorem PTerm.realize_rename (g : Fin n → Fin n') (V : Fin n' → Plurality M) (T : PTerm σ n) :
    (T.rename g).realize V = T.realize (V ∘ g) := by cases T <;> rfl

/-- Change of the singular variables along `f` and of the plural variables along `g`. -/
def Formula.rename : ∀ {m n m' n' : ℕ}, (Fin m → Fin m') → (Fin n → Fin n') → Formula L σ m n →
    Formula L σ m' n'
  | _, _, _, _, _, _, falsum => falsum
  | _, _, _, _, f, _, equal t₁ t₂ => equal (t₁.relabel f) (t₂.relabel f)
  | _, _, _, _, f, _, rel R ts => rel R fun i => (ts i).relabel f
  | _, _, _, _, f, g, oneOf t T => oneOf (t.relabel f) (T.rename g)
  | _, _, _, _, f, g, coll C ts Ts => coll C (fun i => (ts i).relabel f) fun i => (Ts i).rename g
  | _, _, _, _, f, g, imp φ ψ => imp (φ.rename f g) (ψ.rename f g)
  | _, _, _, _, f, g, all φ => all (φ.rename (up f) g)
  | _, _, _, _, f, g, allP φ => allP (φ.rename f (up g))

/-- The truth of a formula after a change of variables. -/
@[simp]
theorem Formula.realize_rename {D : Set (Plurality M)} (φ : Formula L σ m n) (f : Fin m → Fin m')
    (g : Fin n → Fin n') (v : Fin m' → M) (V : Fin n' → Plurality M) :
    (φ.rename f g).Realize D v V ↔ φ.Realize D (v ∘ f) (V ∘ g) := by
  induction φ generalizing m' n' with
  | falsum => rfl
  | equal t₁ t₂ => simp [rename]
  | rel R ts => simp [rename]
  | oneOf t T => simp [rename]
  | coll C ts Ts => simp [rename]
  | imp φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | all φ ih => simp [rename, ih, push_comp_up]
  | allP φ ih => simp [rename, ih, push_comp_up]

/-! ### First-order formulas -/

/-- A first-order formula as a formula of plural logic. -/
def ofFirstOrder : ∀ {m n : ℕ}, L.BoundedFormula Empty m → Formula L σ m n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.elim Empty.elim id))
      (t₂.relabel (Sum.elim Empty.elim id))
  | _, _, .rel R ts => .rel R fun i => (ts i).relabel (Sum.elim Empty.elim id)
  | _, _, .imp φ ψ => .imp (ofFirstOrder φ) (ofFirstOrder ψ)
  | _, _, .all φ => .all (ofFirstOrder φ)

/-- The translation of first-order formulas preserves truth. -/
@[simp]
theorem realize_ofFirstOrder {D : Set (Plurality M)} (φ : L.BoundedFormula Empty m) (v : Fin m → M)
    (V : Fin n → Plurality M) :
    (ofFirstOrder φ : Formula L σ m n).Realize D v V ↔ φ.Realize default v := by
  have h {k : ℕ} (v : Fin k → M) :
      v ∘ Sum.elim Empty.elim id = Sum.elim (default : Empty → M) v := by
    ext1 i
    rcases i with i | i
    exacts [i.elim, rfl]
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [ofFirstOrder, h, Language.BoundedFormula.Realize]
  | rel R ts => simp [ofFirstOrder, h, Language.BoundedFormula.Realize]
  | imp φ ψ ih₁ ih₂ => simp [ofFirstOrder, ih₁, ih₂]
  | all φ ih =>
    simp only [ofFirstOrder, Formula.realize_all, ih, Language.BoundedFormula.realize_all]
    rfl

/-- A first-order sentence is true in the sense of plural logic iff it is true in Mathlib's
sense. -/
@[simp]
theorem holds_ofFirstOrder (φ : L.Sentence) : Holds M (ofFirstOrder φ : Sentence L σ) ↔ M ⊨ φ := by
  rw [Holds, realize_ofFirstOrder]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Semantics

end PluralLogic
