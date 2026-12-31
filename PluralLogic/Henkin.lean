/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import PluralLogic.Axioms
public import PluralLogic.Expressive

/-!
# The Henkin semantics is compact

`HenkinSatisfiable T` says that the sentences `T` have a Henkin model: a structure with a range `D`
of the plural quantifiers that is closed under comprehension.

* `henkinSatisfiable_of_finite`: if every finite part of `T` has a Henkin model, then so has `T`.
* `exists_isHenkin_infinite_finiteOrder`: hence there is an infinite Henkin model of the sentence
  `finiteOrder`, whose full models are all finite. So the Henkin semantics has fewer valid
  consequences than the full semantics.

The proof translates plural logic into first-order logic. In `twoSorted L σ` there is one kind of
variable, which runs over things and pluralities, a predicate `thing`, and a relation `mem` for "is
one of". A Henkin model gives a structure for this language (`henkinStructure`). A structure that
satisfies the axioms `axioms L σ` gives back a Henkin model. Between the two, the translation
`toFirstOrder` preserves truth (`Represents.realize_toFirstOrder`). Then Mathlib's compactness
theorem applies.

## References

* S. Shapiro, *Foundations without Foundationalism* (1991), on Henkin semantics for second-order
  logic
* S. Florio and Ø. Linnebo, *The Many and the One* (2021), chapter 8, *On the Innocence
  and Determinacy of Plural Quantification*
-/

@[expose] public section

namespace PluralLogic

open FirstOrder Language

universe u v w x y

variable {L : Language.{u, v}} {σ : Signature.{w}} {m n : ℕ}

/-- The sentences in `T` have a common Henkin model in the universe of the language. -/
def HenkinSatisfiable (T : Set (Sentence L σ)) : Prop :=
  ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (_ : Interp σ M)
    (D : Set (Plurality M)), IsHenkin L σ D ∧ ∀ φ ∈ T, φ.Realize D Fin.elim0 Fin.elim0

/-- A set of sentences with a full model has a Henkin model. -/
theorem FullSatisfiable.henkinSatisfiable {T : Set (Sentence L σ)} (h : FullSatisfiable T) :
    HenkinSatisfiable T :=
  let ⟨M, i, j, k, h⟩ := h; ⟨M, i, j, k, Set.univ, isHenkin_univ, h⟩

/-! ### The first-order language -/

/-- The function symbols of the first-order language: those of `L`, and the plural constants. -/
inductive TwoSortedFunctions (L : Language.{u, v}) (σ : Signature.{w}) : ℕ → Type max u w
  /-- A function symbol of `L`. -/
  | fn {l : ℕ} (f : L.Functions l) : TwoSortedFunctions L σ l
  /-- A plural constant. -/
  | const (c : σ.Const) : TwoSortedFunctions L σ 0

/-- The relation symbols of the first-order language. -/
inductive TwoSortedRelations (L : Language.{u, v}) (σ : Signature.{w}) : ℕ → Type max v w
  /-- A relation symbol of `L`. -/
  | rel {l : ℕ} (R : L.Relations l) : TwoSortedRelations L σ l
  /-- `x` is a thing, not a plurality. -/
  | thing : TwoSortedRelations L σ 1
  /-- `x` is one of `y`. -/
  | mem : TwoSortedRelations L σ 2
  /-- A predicate with singular and plural places. -/
  | coll {j k : ℕ} (C : σ.Pred j k) : TwoSortedRelations L σ (j + k)

/-- The first-order language in which one kind of variable runs over things and pluralities. -/
def twoSorted (L : Language.{u, v}) (σ : Signature.{w}) : Language.{max u w, max v w} :=
  ⟨TwoSortedFunctions L σ, TwoSortedRelations L σ⟩

/-- The symbol for a function of `L`. -/
def fnSymb {l : ℕ} (f : L.Functions l) : (twoSorted L σ).Functions l := .fn f
/-- The symbol for a plural constant. -/
def constSymb (c : σ.Const) : (twoSorted L σ).Functions 0 := .const c
/-- The symbol for a relation of `L`. -/
def relSymb {l : ℕ} (R : L.Relations l) : (twoSorted L σ).Relations l := .rel R
/-- The symbol for "is a thing". -/
def thingSymb : (twoSorted L σ).Relations 1 := .thing
/-- The symbol for "is one of". -/
def memSymb : (twoSorted L σ).Relations 2 := .mem
/-- The symbol for a plural predicate. -/
def collSymb {j k : ℕ} (C : σ.Pred j k) : (twoSorted L σ).Relations (j + k) := .coll C

/-- "`t` is a thing". -/
def isThing {k : ℕ} (t : (twoSorted L σ).Term (Empty ⊕ Fin k)) :
    (twoSorted L σ).BoundedFormula Empty k := thingSymb.boundedFormula₁ t

/-- "`s` is one of `t`". -/
def isMem {k : ℕ} (s t : (twoSorted L σ).Term (Empty ⊕ Fin k)) :
    (twoSorted L σ).BoundedFormula Empty k := memSymb.boundedFormula₂ s t

/-! ### The translation -/

/-- Singular terms in the first-order language; `e` renames the variables. -/
def liftTerm {k : ℕ} (e : Fin m → Fin k) : L.Term (Fin m) → (twoSorted L σ).Term (Empty ⊕ Fin k)
  | .var i => .var (.inr (e i))
  | .func f ts => .func (fnSymb f) fun i => liftTerm e (ts i)

/-- Plural terms in the first-order language. -/
def liftPTerm {k : ℕ} (g : Fin n → Fin k) : PTerm σ n → (twoSorted L σ).Term (Empty ⊕ Fin k)
  | .var X => .var (.inr (g X))
  | .const c => .func (constSymb c) Fin.elim0

/-- The translation. The functions `e` and `g` say which first-order variables stand for the
singular and for the plural variables. -/
def toFirstOrder : ∀ {m n k : ℕ}, (Fin m → Fin k) → (Fin n → Fin k) → Formula L σ m n →
    (twoSorted L σ).BoundedFormula Empty k
  | _, _, _, _, _, .falsum => .falsum
  | _, _, _, e, _, .equal t₁ t₂ => .equal (liftTerm e t₁) (liftTerm e t₂)
  | _, _, _, e, _, .rel R ts => .rel (relSymb R) fun i => liftTerm e (ts i)
  | _, _, _, e, g, .oneOf t T => isMem (liftTerm e t) (liftPTerm g T)
  | _, _, _, e, g, .coll C ts Ts => .rel (collSymb C)
      (Fin.append (fun i => liftTerm e (ts i)) fun i => liftPTerm g (Ts i))
  | _, _, _, e, g, .imp φ ψ => .imp (toFirstOrder e g φ) (toFirstOrder e g ψ)
  | _, _, k, e, g, .all φ => .all (.imp (isThing (.var (.inr (Fin.last k))))
      (toFirstOrder (push (Fin.castSucc ∘ e) (Fin.last k)) (Fin.castSucc ∘ g) φ))
  | _, _, k, e, g, .allP φ => .all (.imp (.not (isThing (.var (.inr (Fin.last k)))))
      (toFirstOrder (Fin.castSucc ∘ e) (push (Fin.castSucc ∘ g) (Fin.last k)) φ))

/-- The translation of a sentence. -/
def toFirstOrderSentence (φ : Sentence L σ) : (twoSorted L σ).Sentence :=
  toFirstOrder Fin.elim0 Fin.elim0 φ

section Represents

variable {M : Type x} [L.Structure M] [Interp σ M] {N : Type y} [(twoSorted L σ).Structure N]

/-- `b` is a thing. -/
abbrev Thing (L : Language.{u, v}) (σ : Signature.{w}) {N : Type y} [(twoSorted L σ).Structure N]
    (b : N) : Prop := Structure.RelMap (thingSymb : (twoSorted L σ).Relations 1) ![b]

/-- `a` is one of `b`. -/
abbrev Mem (L : Language.{u, v}) (σ : Signature.{w}) {N : Type y} [(twoSorted L σ).Structure N]
    (a b : N) : Prop := Structure.RelMap (memSymb : (twoSorted L σ).Relations 2) ![a, b]

/-- The first-order structure `N` describes the model `M` with the range `D`: the map `ι` is a
bijection from `M` to the things of `N`, the map `π` goes from `D` onto the rest of `N`, and all
symbols agree. -/
structure Represents (D : Set (Plurality M)) (ι : M → N) (π : D → N) : Prop where
  /-- Different things stay different. -/
  injective : Function.Injective ι
  /-- Things are things. -/
  thing (a : M) : Thing L σ (ι a)
  /-- Every thing comes from `M`. -/
  exists_thing (b : N) : Thing L σ b → ∃ a, ι a = b
  /-- Pluralities are not things. -/
  not_thing (X : D) : ¬ Thing L σ (π X)
  /-- Everything else comes from `D`. -/
  exists_plurality (b : N) : ¬ Thing L σ b → ∃ X, π X = b
  /-- The relation "is one of". -/
  mem (a : M) (X : D) : Mem L σ (ι a) (π X) ↔ a ∈ X.1.1
  /-- Function symbols. -/
  fn {l : ℕ} (f : L.Functions l) (v : Fin l → M) :
    Structure.funMap (fnSymb f : (twoSorted L σ).Functions l) (ι ∘ v) = ι (Structure.funMap f v)
  /-- Relation symbols. -/
  rel {l : ℕ} (R : L.Relations l) (v : Fin l → M) :
    Structure.RelMap (relSymb R : (twoSorted L σ).Relations l) (ι ∘ v) ↔ Structure.RelMap R v
  /-- Plural constants. -/
  const (c : σ.Const) : ∃ X : D, X.1 = Interp.const c ∧
    Structure.funMap (constSymb c : (twoSorted L σ).Functions 0) Fin.elim0 = π X
  /-- Plural predicates. -/
  coll {j k : ℕ} (C : σ.Pred j k) (v : Fin j → M) (V : Fin k → D) :
    Structure.RelMap (collSymb C : (twoSorted L σ).Relations (j + k))
      (Fin.append (ι ∘ v) (π ∘ V)) ↔ Interp.pred C v fun i => (V i).1

namespace Represents

variable {D : Set (Plurality M)} {ι : M → N} {π : D → N}

theorem realize_liftTerm (h : Represents (L := L) (σ := σ) D ι π) {k : ℕ} {e : Fin m → Fin k}
    {xs : Fin k → N} {v : Fin m → M} (hv : ∀ i, xs (e i) = ι (v i)) (t : L.Term (Fin m)) :
    (liftTerm (σ := σ) e t).realize (Sum.elim default xs) = ι (t.realize v) := by
  induction t with
  | var i => exact hv i
  | func f ts ih =>
    simp only [liftTerm, Term.realize_func, ih]
    exact h.fn f _

theorem exists_realize_liftPTerm (h : Represents (L := L) (σ := σ) D ι π) {k : ℕ}
    {g : Fin n → Fin k} {xs : Fin k → N} {V : Fin n → D} (hV : ∀ i, xs (g i) = π (V i))
    (T : PTerm σ n) : ∃ X : D, X.1 = T.realize (fun i => (V i).1) ∧
      (liftPTerm (L := L) g T).realize (Sum.elim default xs) = π X := by
  cases T with
  | var X => exact ⟨V X, rfl, hV X⟩
  | const c =>
    obtain ⟨X, hX, hX'⟩ := h.const c
    refine ⟨X, hX, ?_⟩
    rw [← hX', liftPTerm, Term.realize_func]
    exact congrArg _ (Subsingleton.elim _ _)

/-- **The translation into first-order logic preserves truth.** -/
theorem realize_toFirstOrder (h : Represents (L := L) (σ := σ) D ι π) (φ : Formula L σ m n) :
    ∀ {k : ℕ} {e : Fin m → Fin k} {g : Fin n → Fin k} {xs : Fin k → N} {v : Fin m → M}
      {V : Fin n → D}, (∀ i, xs (e i) = ι (v i)) → (∀ i, xs (g i) = π (V i)) →
      ((toFirstOrder e g φ).Realize default xs ↔ φ.Realize D v fun i => (V i).1) := by
  induction φ with
  | falsum => exact fun _ _ => .rfl
  | equal t₁ t₂ =>
    intro k e g xs v V hv _
    simp only [toFirstOrder, BoundedFormula.Realize, h.realize_liftTerm hv, Formula.realize_equal]
    exact h.injective.eq_iff
  | rel R ts =>
    intro k e g xs v V hv _
    simp only [toFirstOrder, BoundedFormula.Realize, h.realize_liftTerm hv, Formula.realize_rel]
    exact h.rel R _
  | oneOf t T =>
    intro k e g xs v V hv hV
    obtain ⟨X, hX, hX'⟩ := h.exists_realize_liftPTerm hV T
    simp only [toFirstOrder, isMem, BoundedFormula.realize_rel₂, h.realize_liftTerm hv, hX',
      Formula.realize_oneOf, ← hX]
    exact h.mem _ X
  | coll C ts Ts =>
    intro k e g xs v V hv hV
    choose X hX hX' using fun i => h.exists_realize_liftPTerm hV (Ts i)
    simp only [toFirstOrder, BoundedFormula.Realize, Formula.realize_coll, ← hX]
    rw [← h.coll C]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    induction i using Fin.addCases with
    | left i => simp [h.realize_liftTerm hv]
    | right i => simp [hX']
  | imp φ ψ ih₁ ih₂ =>
    intro k e g xs v V hv hV
    simp only [toFirstOrder, BoundedFormula.realize_imp, ih₁ hv hV, ih₂ hv hV, Formula.realize_imp]
  | all φ ih =>
    intro k e g xs v V hv hV
    have key (a : M) := ih (e := push (Fin.castSucc ∘ e) (Fin.last k)) (g := Fin.castSucc ∘ g)
      (xs := Fin.snoc xs (ι a)) (v := push v a) (V := V)
      (fun i => by induction i using Fin.lastCases <;> simp [hv]) (fun i => by simp [hV])
    simp only [toFirstOrder, BoundedFormula.realize_all, BoundedFormula.realize_imp, isThing,
      BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
      Formula.realize_all]
    constructor
    · exact fun h' a => (key a).mp (h' _ (h.thing a))
    · intro h' b hb
      obtain ⟨a, rfl⟩ := h.exists_thing b hb
      exact (key a).mpr (h' a)
  | allP φ ih =>
    intro k e g xs v V hv hV
    have key (X : D) := ih (e := Fin.castSucc ∘ e) (g := push (Fin.castSucc ∘ g) (Fin.last k))
      (xs := Fin.snoc xs (π X)) (v := v) (V := push V X) (fun i => by simp [hv])
      (fun i => by induction i using Fin.lastCases <;> simp [hV])
    have hp (X : D) : (fun i => (push V X i).1) = push (fun i => (V i).1) X.1 :=
      comp_push Subtype.val V X
    simp only [hp] at key
    simp only [toFirstOrder, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, isThing, BoundedFormula.realize_rel₁, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, Formula.realize_allP]
    constructor
    · exact fun h' X hX => (key ⟨X, hX⟩).mp (h' _ (h.not_thing _))
    · intro h' b hb
      obtain ⟨X, rfl⟩ := h.exists_plurality b hb
      exact (key X).mpr (h' X.1 X.2)

/-- **The translation of a sentence preserves truth.** -/
theorem realize_toFirstOrderSentence (h : Represents (L := L) (σ := σ) D ι π) (φ : Sentence L σ) :
    N ⊨ toFirstOrderSentence φ ↔ φ.Realize D Fin.elim0 Fin.elim0 := by
  have := h.realize_toFirstOrder φ (k := 0) (e := Fin.elim0) (g := Fin.elim0) (xs := default)
    (v := Fin.elim0) (V := Fin.elim0) (fun i => i.elim0) fun i => i.elim0
  rw [Sentence.Realize, Language.Formula.Realize, toFirstOrderSentence, this]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Represents

end Represents

/-! ### From Henkin models to first-order structures -/

section ToStructure

variable {M : Type x} [Nonempty M] [L.Structure M] [Interp σ M]

/-- The things and the pluralities in `D` as one structure. The values of functions and relations at
places where they make no sense are chosen arbitrarily. -/
noncomputable abbrev henkinStructure (D : Set (Plurality M))
    (hD : ∀ c : σ.Const, Interp.const c ∈ D) :
    (twoSorted L σ).Structure (M ⊕ D) where
  funMap
    | .fn f, xs => .inl (Structure.funMap f fun i => (xs i).elim id fun _ => Classical.arbitrary M)
    | .const c, _ => .inr ⟨Interp.const c, hD c⟩
  RelMap
    | .rel R, xs => Structure.RelMap R fun i => (xs i).elim id fun _ => Classical.arbitrary M
    | .thing, xs => (xs 0).isLeft
    | .mem, xs => ∃ a X, xs 0 = .inl a ∧ xs 1 = .inr X ∧ a ∈ X.1.1
    | .coll (j := j) (k := _) C, xs =>
        Interp.pred C (fun i => (xs (i.castAdd _)).elim id fun _ => Classical.arbitrary M)
          fun i => (xs (i.natAdd j)).elim (fun _ => .all M) Subtype.val

/-- The structure of things and pluralities describes the model it was made from. -/
theorem represents_henkinStructure (D : Set (Plurality M))
    (hD : ∀ c : σ.Const, Interp.const c ∈ D) :
    @Represents L σ M _ _ (M ⊕ D) (henkinStructure D hD) D Sum.inl Sum.inr := by
  let _ := henkinStructure (L := L) D hD
  exact {
    injective := Sum.inl_injective
    thing := fun a => rfl
    exists_thing := fun b hb => by
      rcases b with a | X
      · exact ⟨a, rfl⟩
      · exact absurd (show (Sum.inr X : M ⊕ D).isLeft = true from hb) (by simp)
    not_thing := fun X h => absurd (show (Sum.inr X : M ⊕ D).isLeft = true from h) (by simp)
    exists_plurality := fun b hb => by
      rcases b with a | X
      · exact absurd (show (Sum.inl a : M ⊕ D).isLeft = true from rfl) hb
      · exact ⟨X, rfl⟩
    mem := fun a X => by
      constructor
      · rintro ⟨a', X', h, h', hmem⟩
        obtain rfl : a = a' := Sum.inl_injective h
        obtain rfl : X = X' := Sum.inr_injective h'
        exact hmem
      · exact fun h => ⟨a, X, rfl, rfl, h⟩
    fn := fun f v => rfl
    rel := fun R v => .rfl
    const := fun c => ⟨⟨_, hD c⟩, rfl, rfl⟩
    coll := fun {j k} C v V => by
      change Interp.pred C _ _ ↔ _
      simp }

end ToStructure

/-! ### From first-order structures to Henkin models -/

/-- There is a thing. -/
def existsThing : (twoSorted L σ).Sentence := BoundedFormula.ex (isThing (&0))

/-- The things are closed under the functions of `L`. -/
noncomputable def closedFn {l : ℕ} (f : L.Functions l) : (twoSorted L σ).Sentence :=
  BoundedFormula.alls (.imp (BoundedFormula.iInf fun i : Fin l => isThing (&i))
    (isThing (.func (fnSymb f) fun i => &i)))

/-- A plural constant does not stand for a thing. -/
def constNotThing (c : σ.Const) : (twoSorted L σ).Sentence :=
  BoundedFormula.not (isThing (.func (constSymb c) Fin.elim0))

/-- Whatever is not a thing has a thing as a member. -/
def notEmpty : (twoSorted L σ).Sentence :=
  .all (.imp (.not (isThing (&0))) (.ex (isThing (&1) ⊓ isMem (&1) (&0))))

/-- Two pluralities with the same members are identical. -/
def extensionality : (twoSorted L σ).Sentence :=
  .all (.all (.imp (.not (isThing (&0))) (.imp (.not (isThing (&1)))
    (.imp (.all (.imp (isThing (&2)) (.iff (isMem (&2) (&0)) (isMem (&2) (&1)))))
      (.equal (&0) (&1))))))

/-- The axioms for structures that come from Henkin models. -/
def axioms (L : Language.{u, v}) (σ : Signature.{w}) : (twoSorted L σ).Theory :=
  {φ | φ = existsThing ∨ (∃ (l : ℕ) (f : L.Functions l), φ = closedFn f) ∨
    (∃ c, φ = constNotThing c) ∨ φ = notEmpty ∨ φ = extensionality ∨
    ∃ (m n : ℕ) (ψ : Formula L σ (m + 1) n), φ = toFirstOrderSentence (close (comprehension ψ))}

section Realize

variable {N : Type y} [(twoSorted L σ).Structure N]

theorem realize_existsThing :
    N ⊨ (existsThing : (twoSorted L σ).Sentence) ↔ ∃ b : N, Thing L σ b := by
  simp only [existsThing, Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_ex,
    isThing, BoundedFormula.realize_rel₁]
  rfl

theorem realize_closedFn {l : ℕ} (f : L.Functions l) :
    N ⊨ (closedFn f : (twoSorted L σ).Sentence) ↔ ∀ xs : Fin l → N, (∀ i, Thing L σ (xs i)) →
      Thing L σ (Structure.funMap (fnSymb f : (twoSorted L σ).Functions l) xs) := by
  simp only [closedFn, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_imp,
    BoundedFormula.realize_iInf, isThing, BoundedFormula.realize_rel₁]
  rfl

theorem realize_constNotThing (c : σ.Const) :
    N ⊨ (constNotThing c : (twoSorted L σ).Sentence) ↔
      ¬ Thing L σ (Structure.funMap (constSymb c : (twoSorted L σ).Functions 0) Fin.elim0 : N) := by
  simp only [constNotThing, Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_not,
    isThing, BoundedFormula.realize_rel₁, Term.realize_func]
  rw [Subsingleton.elim (fun i : Fin 0 => _) (Fin.elim0 : Fin 0 → N)]

theorem realize_notEmpty : N ⊨ (notEmpty : (twoSorted L σ).Sentence) ↔
    ∀ b : N, ¬ Thing L σ b → ∃ a, Thing L σ a ∧ Mem L σ a b := by
  simp only [notEmpty, Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, isThing, isMem, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_rel₂]
  rfl

theorem realize_extensionality : N ⊨ (extensionality : (twoSorted L σ).Sentence) ↔
    ∀ b c : N, ¬ Thing L σ b → ¬ Thing L σ c →
      (∀ a, Thing L σ a → (Mem L σ a b ↔ Mem L σ a c)) → b = c := by
  simp only [extensionality, Sentence.Realize, Language.Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_iff, isThing,
    isMem, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂]
  rfl

end Realize

/-- The structure that comes from a Henkin model satisfies the axioms. -/
theorem henkinStructure_models {M : Type x} [Nonempty M] [L.Structure M] [Interp σ M]
    {D : Set (Plurality M)} (hD : IsHenkin L σ D) {φ : (twoSorted L σ).Sentence}
    (hφ : φ ∈ axioms L σ) :
    @Sentence.Realize _ (M ⊕ D) (henkinStructure D hD.const_mem) φ := by
  let _ := henkinStructure (L := L) D hD.const_mem
  have h := represents_henkinStructure (L := L) D hD.const_mem
  rcases hφ with rfl | ⟨l, f, rfl⟩ | ⟨c, rfl⟩ | rfl | rfl | ⟨m, n, ψ, rfl⟩
  · exact realize_existsThing.mpr ⟨_, h.thing (Classical.arbitrary M)⟩
  · refine (realize_closedFn f).mpr fun xs hxs => ?_
    choose v hv using fun i => h.exists_thing _ (hxs i)
    obtain rfl : Sum.inl ∘ v = xs := funext hv
    rw [h.fn]
    exact h.thing _
  · obtain ⟨X, -, hX⟩ := h.const c
    exact (realize_constNotThing c).mpr (hX ▸ h.not_thing X)
  · refine realize_notEmpty.mpr fun b hb => ?_
    obtain ⟨X, rfl⟩ := h.exists_plurality b hb
    obtain ⟨a, ha⟩ := X.1.2
    exact ⟨_, h.thing a, (h.mem a X).mpr ha⟩
  · refine realize_extensionality.mpr fun b c hb hc hbc => ?_
    obtain ⟨X, rfl⟩ := h.exists_plurality b hb
    obtain ⟨Y, rfl⟩ := h.exists_plurality c hc
    have : X = Y := Subtype.ext <| Plurality.ext_iff.mpr fun a => by
      rw [← h.mem, ← h.mem, hbc _ (h.thing a)]
    rw [this]
  · exact (h.realize_toFirstOrderSentence _).mpr ((isHenkin_iff.mp hD).2 m n ψ)

/-- Every structure that satisfies the axioms comes from a Henkin model. -/
theorem exists_represents {N : Type x} [(twoSorted L σ).Structure N] (hN : N ⊨ axioms L σ) :
    ∃ (M : Type x) (_ : Nonempty M) (_ : L.Structure M) (_ : Interp σ M) (D : Set (Plurality M))
      (ι : M → N) (π : D → N), Represents (L := L) (σ := σ) D ι π ∧ IsHenkin L σ D := by
  have hthing := realize_existsThing.mp (hN.realize_of_mem _ (.inl rfl))
  have hfn {l : ℕ} (f : L.Functions l) :=
    (realize_closedFn f).mp (hN.realize_of_mem _ (.inr (.inl ⟨l, f, rfl⟩)))
  have hconst (c : σ.Const) :=
    (realize_constNotThing c).mp (hN.realize_of_mem _ (.inr (.inr (.inl ⟨c, rfl⟩))))
  have hne := realize_notEmpty.mp (hN.realize_of_mem _ (.inr (.inr (.inr (.inl rfl)))))
  have hext := realize_extensionality.mp
    (hN.realize_of_mem _ (.inr (.inr (.inr (.inr (.inl rfl))))))
  let M := {b : N // Thing L σ b}
  let P := {b : N // ¬ Thing L σ b}
  let ext (p : P) : Plurality M :=
    ⟨{a | Mem L σ a.1 p.1}, let ⟨a, ha, h⟩ := hne p.1 p.2; ⟨⟨a, ha⟩, h⟩⟩
  have hinj : Function.Injective ext := fun p q h => Subtype.ext <|
    hext p.1 q.1 p.2 q.2 fun a ha => Plurality.ext_iff.mp h ⟨a, ha⟩
  let _ : L.Structure M :=
    { funMap := fun f v => ⟨Structure.funMap (fnSymb f : (twoSorted L σ).Functions _)
        fun i => (v i).1, hfn f _ fun i => (v i).2⟩
      RelMap := fun R v => Structure.RelMap (relSymb R : (twoSorted L σ).Relations _)
        fun i => (v i).1 }
  let _ : Interp σ M :=
    { const := fun c => ext ⟨_, hconst c⟩
      pred := fun {j k} C v V => ∃ p : Fin k → P, (∀ i, ext (p i) = V i) ∧
        Structure.RelMap (collSymb C : (twoSorted L σ).Relations (j + k))
          (Fin.append (fun i => (v i).1) fun i => (p i).1) }
  let D : Set (Plurality M) := Set.range ext
  let π (X : D) : P := X.2.choose
  have hπ (X : D) : ext (π X) = X.1 := X.2.choose_spec
  have hπ' (p : P) : π ⟨ext p, p, rfl⟩ = p := hinj (hπ _)
  have hrep : Represents (L := L) (σ := σ) D (Subtype.val : M → N) fun X => (π X).1 :=
    { injective := Subtype.val_injective
      thing := fun a => a.2
      exists_thing := fun b hb => ⟨⟨b, hb⟩, rfl⟩
      not_thing := fun X => (π X).2
      exists_plurality := fun b hb => ⟨⟨ext ⟨b, hb⟩, _, rfl⟩, by rw [hπ']⟩
      mem := fun a X => by rw [← hπ X]; rfl
      fn := fun f v => rfl
      rel := fun R v => .rfl
      const := fun c => ⟨⟨_, ⟨_, hconst c⟩, rfl⟩, rfl, by rw [hπ']⟩
      coll := fun C v V => by
        constructor
        · exact fun h => ⟨fun i => π (V i), fun i => hπ _, h⟩
        · rintro ⟨p, hp, h⟩
          obtain rfl : p = fun i => π (V i) := funext fun i => hinj ((hp i).trans (hπ _).symm)
          exact h }
  refine ⟨M, let ⟨b, hb⟩ := hthing; ⟨⟨b, hb⟩⟩, _, _, D, _, _, hrep, isHenkin_iff.mpr ⟨?_, ?_⟩⟩
  · exact fun c => ⟨_, rfl⟩
  · exact fun m n ψ => (hrep.realize_toFirstOrderSentence _).mp
      (hN.realize_of_mem _ (.inr (.inr (.inr (.inr (.inr ⟨m, n, ψ, rfl⟩))))))

/-- Satisfiability in the Henkin semantics is first-order satisfiability of the translation. -/
theorem henkinSatisfiable_iff {T : Set (Sentence L σ)} : HenkinSatisfiable T ↔
    Theory.IsSatisfiable (axioms L σ ∪ toFirstOrderSentence '' T) := by
  constructor
  · rintro ⟨M, _, _, _, D, hD, hT⟩
    let _ := henkinStructure (L := L) D hD.const_mem
    have : (M ⊕ D) ⊨ axioms L σ ∪ toFirstOrderSentence '' T := ⟨fun φ hφ => ?_⟩
    · exact ⟨Theory.ModelType.of _ (M ⊕ D)⟩
    rcases hφ with hφ | ⟨ψ, hψ, rfl⟩
    · exact henkinStructure_models hD hφ
    · exact ((represents_henkinStructure D hD.const_mem).realize_toFirstOrderSentence ψ).mpr
        (hT ψ hψ)
  · rintro ⟨N⟩
    obtain ⟨M, h₁, h₂, h₃, D, ι, π, h, hD⟩ :=
      exists_represents (N.is_model.mono Set.subset_union_left)
    exact ⟨M, h₁, h₂, h₃, D, hD, fun φ hφ => (h.realize_toFirstOrderSentence φ).mp
      (N.is_model.realize_of_mem _ (.inr ⟨φ, hφ, rfl⟩))⟩

/-- **The Henkin semantics of plural logic is compact**: if every finite part of a set of sentences
has a Henkin model, then the whole set has one. -/
theorem henkinSatisfiable_of_finite {T : Set (Sentence L σ)}
    (h : ∀ T₀ ⊆ T, T₀.Finite → HenkinSatisfiable T₀) : HenkinSatisfiable T := by
  rw [henkinSatisfiable_iff, Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro S hS
  have hfin : ((S : Set _) ∩ toFirstOrderSentence '' T).Finite :=
    S.finite_toSet.subset Set.inter_subset_left
  obtain ⟨T₀, hT₀, hT₀', hST⟩ := Set.exists_subset_image_finite_and.mp
    ⟨_, Set.inter_subset_right, hfin, rfl.subset⟩
  refine (henkinSatisfiable_iff.mp (h T₀ hT₀ hT₀')).mono fun φ hφ => ?_
  rcases hS hφ with h' | h'
  · exact .inl h'
  · exact .inr (hST ⟨hφ, h'⟩)

/-- **An infinite Henkin model of a sentence whose full models are finite.** -/
theorem exists_isHenkin_infinite_finiteOrder :
    ∃ (M : Type) (_ : Language.order.Structure M) (_ : Interp Signature.empty.{0} M)
      (D : Set (Plurality M)), IsHenkin Language.order Signature.empty D ∧ Infinite M ∧
        (finiteOrder : Sentence Language.order Signature.empty.{0}).Realize D
          Fin.elim0 Fin.elim0 := by
  obtain ⟨M, _, _, _, D, hD, h⟩ := henkinSatisfiable_of_finite (T := unboundedFiniteOrder)
    fun T₀ h h' => (fullSatisfiable_of_finite h h').henkinSatisfiable
  refine ⟨M, inferInstance, inferInstance, D, hD, ?_, h _ (.inl rfl)⟩
  rw [← model_infiniteTheory_iff Language.order]
  refine ⟨fun φ hφ => ?_⟩
  obtain ⟨n, rfl⟩ := hφ
  have := h _ (.inr ⟨n, rfl⟩)
  rw [realize_ofFirstOrder] at this
  rw [Sentence.Realize, Language.Formula.Realize]
  exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).mp this

end PluralLogic
