/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import PluralLogic.Axioms

/-!
# Plural logic and monadic second-order logic

Monadic second-order logic has variables for sets (or concepts) of things, which may be empty.
Plural variables always stand for at least one thing. Apart from that the two languages say the
same. `MFormula L σ m n` is the language of monadic second-order logic for the same signatures.

* `toMonadic`: "for any things `xx`" becomes "for every nonempty set `X`".
* `ofMonadic`: "for every set `X`, `φ`" becomes "for any things `xx`, `φ`, and also `φ*`", where
  `φ*` is `φ` with "`x` is in `X`" replaced by a falsehood. This is Boolos's translation, stated for
  the universal quantifier. The function `e` in `ofMonadic e φ` keeps track of the set variables
  that stand for the empty set.
* `realize_toMonadic`, `realize_ofMonadic`: both translations preserve truth, in the full and in the
  Henkin semantics.
* `exists_monadic_iff`: so the same classes of structures can be defined by a sentence. The
  structures are those in one universe, which can be chosen.

**The empty set and collective predicates.** Both languages are interpreted in the same structures,
in which a plural predicate is true or false of nonempty sets. We count an atomic formula `C(X)` of
monadic second-order logic as false if `X` is empty. Without such a convention there is no
translation back into plural logic, since nothing that one can say about pluralities determines
whether `C` is true of the empty set. For formulas without plural predicates (`PFO` in place
of `PFO+`) the convention plays no role.

The statements are about truth. The literature also shows that the translations map theorems to
theorems for given axiom systems. That is not treated here.

## References

* G. Boolos, *To Be Is to Be a Value of a Variable (or to Be Some Values of Some Variables)*,
  Journal of Philosophy 81 (1984)
* Ø. Linnebo, *Plural Quantification*, Stanford Encyclopedia of Philosophy, § 2.1
-/

@[expose] public section

namespace PluralLogic

open FirstOrder

universe u v w x

/-- Formulas of monadic second-order logic with `m` variables for things and `n` for sets. -/
inductive MFormula (L : Language.{u, v}) (σ : Signature.{w}) : ℕ → ℕ → Type max u v w
  /-- Falsity. -/
  | falsum {m n} : MFormula L σ m n
  /-- Identity of things. -/
  | equal {m n} (t₁ t₂ : L.Term (Fin m)) : MFormula L σ m n
  /-- A relation between things. -/
  | rel {m n l} (R : L.Relations l) (ts : Fin l → L.Term (Fin m)) : MFormula L σ m n
  /-- `t` is in the set `T`. -/
  | mem {m n} (t : L.Term (Fin m)) (T : PTerm σ n) : MFormula L σ m n
  /-- A predicate of things and sets. -/
  | coll {m n j k} (C : σ.Pred j k) (ts : Fin j → L.Term (Fin m)) (Ts : Fin k → PTerm σ n) :
      MFormula L σ m n
  /-- The conditional. -/
  | imp {m n} (φ ψ : MFormula L σ m n) : MFormula L σ m n
  /-- For every thing. -/
  | all {m n} (φ : MFormula L σ (m + 1) n) : MFormula L σ m n
  /-- For every set. -/
  | allS {m n} (φ : MFormula L σ m (n + 1)) : MFormula L σ m n

variable {L : Language.{u, v}} {σ : Signature.{w}} {m n n' : ℕ}

section Semantics

variable {M : Type x} [L.Structure M] [Interp σ M]

/-- The set that a term stands for. -/
def PTerm.realizeSet (V : Fin n → Set M) : PTerm σ n → Set M
  | .var X => V X
  | .const c => (Interp.const c : Plurality M).1

/-- Truth in monadic second-order logic. The set quantifiers run over the empty set and the nonempty
sets in `D`. Predicates of sets are false of the empty set; see the module documentation. -/
def MFormula.Realize (D : Set (Plurality M)) :
    ∀ {m n : ℕ}, MFormula L σ m n → (Fin m → M) → (Fin n → Set M) → Prop
  | _, _, falsum, _, _ => False
  | _, _, equal t₁ t₂, v, _ => t₁.realize v = t₂.realize v
  | _, _, rel R ts, v, _ => Language.Structure.RelMap R fun i => (ts i).realize v
  | _, _, mem t T, v, V => t.realize v ∈ T.realizeSet V
  | _, _, coll C ts Ts, v, V => ∃ h : ∀ i, ((Ts i).realizeSet V).Nonempty,
      Interp.pred C (fun i => (ts i).realize v) fun i => ⟨(Ts i).realizeSet V, h i⟩
  | _, _, imp φ ψ, v, V => φ.Realize D v V → ψ.Realize D v V
  | _, _, all φ, v, V => ∀ a, φ.Realize D (push v a) V
  | _, _, allS φ, v, V =>
      ∀ S : Set M, (∀ h : S.Nonempty, (⟨S, h⟩ : Plurality M) ∈ D) → φ.Realize D v (push V S)

end Semantics

/-! ### From plural logic to monadic second-order logic -/

/-- The last set variable is not empty. -/
def MFormula.lastNonempty : MFormula L σ m (n + 1) :=
  .imp (.all (.imp (.mem lastVar (.var (Fin.last n))) .falsum)) .falsum

/-- The translation into monadic second-order logic restricts plural quantifiers to nonempty
sets. -/
def toMonadic : ∀ {m n : ℕ}, Formula L σ m n → MFormula L σ m n
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal t₁ t₂
  | _, _, .rel R ts => .rel R ts
  | _, _, .oneOf t T => .mem t T
  | _, _, .coll C ts Ts => .coll C ts Ts
  | _, _, .imp φ ψ => .imp (toMonadic φ) (toMonadic ψ)
  | _, _, .all φ => .all (toMonadic φ)
  | _, _, .allP φ => .allS (.imp .lastNonempty (toMonadic φ))

/-! ### From monadic second-order logic to plural logic -/

/-- A term for a possibly empty set as a plural term, if it does not stand for the empty set. The
value `e X` is `none` if the variable `X` stands for the empty set. -/
def resolve (e : Fin n → Option (Fin n')) : PTerm σ n → Option (PTerm σ n')
  | .var X => (e X).map .var
  | .const c => some (.const c)

/-- Boolos's translation into plural logic. A set quantifier is split into the case of the nonempty
sets and the case of the empty set. -/
def ofMonadic : ∀ {m n n' : ℕ}, (Fin n → Option (Fin n')) → MFormula L σ m n → Formula L σ m n'
  | _, _, _, _, .falsum => .falsum
  | _, _, _, _, .equal t₁ t₂ => .equal t₁ t₂
  | _, _, _, _, .rel R ts => .rel R ts
  | _, _, _, e, .mem t T => (resolve e T).elim .falsum (.oneOf t)
  | _, _, _, e, .coll C ts Ts =>
      if h : ∀ i, (resolve e (Ts i)).isSome then .coll C ts fun i => (resolve e (Ts i)).get (h i)
      else .falsum
  | _, _, _, e, .imp φ ψ => .imp (ofMonadic e φ) (ofMonadic e ψ)
  | _, _, _, e, .all φ => .all (ofMonadic e φ)
  | _, _, _, e, .allS φ =>
      (Formula.allP (ofMonadic (push (Option.map Fin.castSucc ∘ e) (some (Fin.last _))) φ)).and
        (ofMonadic (push e none) φ)

/-- The translation of a sentence. -/
def ofMonadicSentence (φ : MFormula L σ 0 0) : Sentence L σ := ofMonadic Fin.elim0 φ

variable {M : Type x} [L.Structure M] [Interp σ M] {D : Set (Plurality M)}

omit [L.Structure M] in
theorem realizeSet_coe (V : Fin n → Plurality M) (T : PTerm σ n) :
    T.realizeSet (fun i => (V i).1) = (T.realize V).1 := by cases T <;> rfl

/-- **From plural to monadic second-order logic**: the translation preserves truth. -/
theorem realize_toMonadic (φ : Formula L σ m n) (v : Fin m → M) (V : Fin n → Plurality M) :
    (toMonadic φ).Realize D v (fun i => (V i).1) ↔ φ.Realize D v V := by
  induction φ with
  | falsum | equal | rel => rfl
  | oneOf t T => simp [toMonadic, MFormula.Realize, realizeSet_coe]
  | coll C ts Ts =>
    simp only [toMonadic, MFormula.Realize, realizeSet_coe, Formula.realize_coll]
    exact ⟨fun h => h.2, fun h => ⟨fun i => ((Ts i).realize V).2, h⟩⟩
  | imp φ ψ ih₁ ih₂ => simp [toMonadic, MFormula.Realize, ih₁, ih₂]
  | all φ ih => simp [toMonadic, MFormula.Realize, ih]
  | @allP _ n φ ih =>
    have hpush (X : Plurality M) : push (fun i => (V i).1) X.1 = fun i => (push V X i).1 :=
      (comp_push Subtype.val V X).symm
    simp only [toMonadic, MFormula.Realize, Formula.realize_allP, MFormula.lastNonempty,
      Language.Term.realize_var, push_last, PTerm.realizeSet, imp_false, not_forall, not_not]
    constructor
    · intro h X hX
      have := h X.1 (fun _ => hX) X.2
      rwa [hpush, ih] at this
    · rintro h S hS hne
      have := h ⟨S, hne⟩ (hS hne)
      rwa [← ih, ← hpush] at this

/-- The sets that the set variables stand for, given the values of the plural variables and the
information `e` about which of them are empty. -/
def decode (e : Fin n → Option (Fin n')) (V : Fin n' → Plurality M) (i : Fin n) : Set M :=
  (e i).elim ∅ fun j => (V j).1

omit [L.Structure M] in
theorem resolve_eq_some {e : Fin n → Option (Fin n')} {V : Fin n' → Plurality M} {T : PTerm σ n}
    {T' : PTerm σ n'} (h : resolve e T = some T') :
    T.realizeSet (decode e V) = (T'.realize V).1 := by
  cases T with
  | var X =>
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [PTerm.realizeSet, PTerm.realize, decode, hj]
  | const c =>
    cases h
    rfl

omit [L.Structure M] in
theorem resolve_eq_none {e : Fin n → Option (Fin n')} {V : Fin n' → Plurality M} {T : PTerm σ n}
    (h : resolve e T = none) : T.realizeSet (decode e V) = ∅ := by
  cases T with
  | var X => simp [PTerm.realizeSet, decode, Option.map_eq_none_iff.mp h]
  | const c => cases h

/-- **From monadic second-order to plural logic**: Boolos's translation preserves truth. -/
theorem realize_ofMonadic (φ : MFormula L σ m n) (e : Fin n → Option (Fin n')) (v : Fin m → M)
    (V : Fin n' → Plurality M) :
    (ofMonadic e φ).Realize D v V ↔ φ.Realize D v (decode e V) := by
  induction φ generalizing n' with
  | falsum | equal | rel => rfl
  | mem t T =>
    rcases h : resolve e T with _ | T'
    · simp [ofMonadic, h, MFormula.Realize, resolve_eq_none h]
    · simp [ofMonadic, h, MFormula.Realize, resolve_eq_some h]
  | coll C ts Ts =>
    simp only [ofMonadic, MFormula.Realize]
    split_ifs with h
    · have key i := resolve_eq_some (V := V) (Option.some_get (h i)).symm
      simp only [key, Formula.realize_coll]
      exact ⟨fun h' => ⟨fun i => Subtype.property _, h'⟩, fun h' => h'.2⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      simp only [Formula.realize_falsum, false_iff, not_exists]
      intro h'
      have := h' i
      rw [resolve_eq_none (by simpa using hi)] at this
      exact absurd this Set.not_nonempty_empty
  | imp φ ψ ih₁ ih₂ => simp [ofMonadic, MFormula.Realize, ih₁, ih₂]
  | all φ ih => simp [ofMonadic, MFormula.Realize, ih]
  | allS φ ih =>
    have h₁ (X : Plurality M) :
        decode (push (Option.map Fin.castSucc ∘ e) (some (Fin.last _))) (push V X) =
          push (decode e V) X.1 := by
      ext1 i
      induction i using Fin.lastCases with
      | last => simp [decode]
      | cast i => rcases h : e i with _ | j <;> simp [decode, h]
    have h₂ : decode (push e none) V = push (decode e V) ∅ := by
      ext1 i
      induction i using Fin.lastCases <;> simp [decode]
    simp only [ofMonadic, Formula.realize_and, Formula.realize_allP, ih, h₁, h₂, MFormula.Realize]
    constructor
    · rintro ⟨h, h'⟩ S hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact h'
      · exact h ⟨S, hne⟩ (hS hne)
    · exact fun h => ⟨fun X hX => h X.1 fun _ => hX,
        h ∅ fun h' => absurd h' Set.not_nonempty_empty⟩

/-- On sentences the translation from monadic second-order logic preserves truth. -/
theorem realize_ofMonadicSentence (φ : MFormula L σ 0 0) :
    (ofMonadicSentence φ).Realize D Fin.elim0 Fin.elim0 ↔
      φ.Realize (M := M) D Fin.elim0 Fin.elim0 := by
  rw [ofMonadicSentence, realize_ofMonadic, Subsingleton.elim (decode _ _) Fin.elim0]

/-- **The two languages define the same classes of structures**, in the full semantics. A property
`P` of the structures in a universe `Type x` is expressed there by a sentence of plural logic iff it
is expressed there by one of monadic second-order logic. -/
theorem exists_monadic_iff (P : ∀ (M : Type x) [L.Structure M] [Interp σ M], Prop) :
    (∃ φ : Sentence L σ, ∀ (M : Type x) [L.Structure M] [Interp σ M], Holds M φ ↔ P M) ↔
      ∃ φ : MFormula L σ 0 0, ∀ (M : Type x) [L.Structure M] [Interp σ M],
        φ.Realize (M := M) Set.univ Fin.elim0 Fin.elim0 ↔ P M := by
  constructor
  · rintro ⟨φ, h⟩
    refine ⟨toMonadic φ, fun M _ _ => ?_⟩
    rw [← h M, Holds, ← realize_toMonadic]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  · rintro ⟨φ, h⟩
    exact ⟨ofMonadicSentence φ, fun M _ _ => by rw [← h M, Holds, realize_ofMonadicSentence]⟩

end PluralLogic
