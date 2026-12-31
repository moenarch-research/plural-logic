/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import PluralLogic.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Tactic.FinCases

/-!
# What plural logic can say and first-order logic cannot

* `finiteOrder`: a sentence of plural logic about an order. Its full models are exactly the finite
  linear orders: "`≤` is a linear order, and any things have a least and a greatest one among them"
  (`finite_of_holds_finiteOrder`, `holds_finiteOrder`).
* `not_exists_firstOrder_finiteOrder`: no first-order theory has these models. Here and in
  `not_exists_firstOrder_geachKaplan` the structures are those in `Type`. So no
  sentence or theory is right even about these.
* `not_compact`: the full semantics is not compact. There is a set of sentences without a model of
  which every finite part has a model. It follows, which is not proved here, that no proof system
  with finite proofs is sound and strongly complete for the full semantics.
* `geachKaplan`: the Geach–Kaplan sentence "some critics admire only one another", with a predicate
  for "critic", as in the Stanford Encyclopedia. Boolos lets the variables run over critics only.
  `not_exists_firstOrder_geachKaplan` says that no first-order sentence about "critic" and "admires"
  is true in the same structures.

Both proofs that something is not first-order use the compactness theorem of Mathlib. That the
Geach–Kaplan sentence is not first-order was shown by Kaplan with non-standard models of arithmetic
(see Boolos). The proof here is a direct one with finite chains of critics.

We do not claim that plural logic with identity alone can express finiteness. The sentence
`finiteOrder` uses the order.

## References

* G. Boolos, *To Be Is to Be a Value of a Variable (or to Be Some Values of Some Variables)*,
  Journal of Philosophy 81 (1984)
* Ø. Linnebo, *Plural Quantification*, Stanford Encyclopedia of Philosophy, § 1
-/

@[expose] public section

namespace PluralLogic

open FirstOrder Language

universe u v w x

variable {σ : Signature.{w}} {m n : ℕ}

section Rel

variable {L : Language.{u, v}} {M : Type x} [L.Structure M] [Interp σ M]

/-- An atomic formula with a relation symbol with one place. -/
def rel₁ (R : L.Relations 1) (i : Fin m) : Formula L σ m n := .rel R fun _ => .var i

/-- An atomic formula with a relation symbol with two places. -/
def rel₂ (R : L.Relations 2) (i j : Fin m) : Formula L σ m n := .rel R ![.var i, .var j]

/-- The variable `x` is one of `X`. -/
def isOneOf (i : Fin m) (X : Fin n) : Formula L σ m n := .oneOf (.var i) (.var X)

variable {D : Set (Plurality M)} {v : Fin m → M} {V : Fin n → Plurality M}

@[simp]
theorem realize_rel₁ {R : L.Relations 1} {i : Fin m} :
    (rel₁ R i : Formula L σ m n).Realize D v V ↔ Structure.RelMap R ![v i] := by
  rw [rel₁, Formula.realize_rel]
  exact iff_of_eq (congrArg _ (funext fun k => by simp [Subsingleton.elim k 0]))

@[simp]
theorem realize_rel₂ {R : L.Relations 2} {i j : Fin m} :
    (rel₂ R i j : Formula L σ m n).Realize D v V ↔ Structure.RelMap R ![v i, v j] := by
  rw [rel₂, Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun k => ?_))
  fin_cases k <;> rfl

@[simp]
theorem realize_isOneOf {i : Fin m} {X : Fin n} :
    (isOneOf i X : Formula L σ m n).Realize D v V ↔ v i ∈ (V X).1 := .rfl

end Rel

/-! ### Finite orders -/

/-- The first-order part: `≤` is a linear order. -/
def linearOrderSentence : Language.order.Sentence :=
  leSymb.reflexive ⊓ leSymb.antisymmetric ⊓ leSymb.transitive ⊓ leSymb.total

/-- **Finite linear orders in plural logic**: `≤` is a linear order, and any things have a least and
a greatest one among them. -/
def finiteOrder : Sentence Language.order σ :=
  (ofFirstOrder linearOrderSentence).and
    ((Formula.allP (.ex ((isOneOf 0 0).and (.all ((isOneOf 1 0).imp (rel₂ leSymb 0 1)))))).and
      (Formula.allP (.ex ((isOneOf 0 0).and (.all ((isOneOf 1 0).imp (rel₂ leSymb 1 0)))))))

/-- If every nonempty set has a least and a greatest element with respect to an antisymmetric
relation, then there are only finitely many things. -/
theorem finite_of_least_greatest {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a → a = b)
    (h₁ : ∀ S : Set α, S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, r a b)
    (h₂ : ∀ S : Set α, S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, r b a) : Finite α := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨g, -, hg⟩ := h₂ Set.univ Set.univ_nonempty
  have hS : {a | {b | r b a}.Infinite}.Nonempty := by
    refine ⟨g, ?_⟩
    have : {b | r b g} = Set.univ := Set.eq_univ_of_forall fun b => hg b trivial
    rw [Set.mem_ofPred_eq, this]
    exact Set.infinite_univ
  obtain ⟨s, hs, hs'⟩ := h₁ _ hS
  have hP : ({b | r b s} \ {s}).Nonempty := (hs.sdiff (Set.finite_singleton s)).nonempty
  obtain ⟨p, ⟨hps, hne⟩, hp⟩ := h₂ _ hP
  have hfin : {b | r b p}.Finite := by
    by_contra hpinf
    exact hne (hr p s hps (hs' p hpinf))
  refine hs ((hfin.insert s).subset fun b hb => ?_)
  by_cases hbs : b = s
  · exact .inl hbs
  · exact .inr (hp b ⟨hb, hbs⟩)

section

variable {M : Type x} [Language.order.Structure M] [Interp σ M]

/-- What the sentence `finiteOrder` says: `≤` is a linear order, and any things have a least and a
greatest one among them. -/
theorem holds_finiteOrder_iff : Holds M (finiteOrder : Sentence Language.order σ) ↔
    M ⊨ linearOrderSentence ∧
      (∀ X : Plurality M, ∃ a ∈ X.1, ∀ b ∈ X.1,
        Structure.RelMap (leSymb (L := Language.order)) ![a, b]) ∧
      ∀ X : Plurality M, ∃ a ∈ X.1, ∀ b ∈ X.1,
        Structure.RelMap (leSymb (L := Language.order)) ![b, a] := by
  rw [← holds_ofFirstOrder (σ := σ)]
  have h0 (a b : M) : push (push (Fin.elim0 : Fin 0 → M) a) b 0 = a := rfl
  have h1 (a b : M) : push (push (Fin.elim0 : Fin 0 → M) a) b 1 = b := rfl
  have h2 (a : M) : push (Fin.elim0 : Fin 0 → M) a 0 = a := rfl
  have h3 (X : Plurality M) : push (Fin.elim0 : Fin 0 → Plurality M) X 0 = X := rfl
  simp only [Holds, finiteOrder, Formula.realize_and, Formula.realize_allP, Formula.realize_ex,
    Formula.realize_all, Formula.realize_imp,
    realize_isOneOf, realize_rel₂, h0, h1, h2, h3, Set.mem_univ, true_imp_iff]

/-- Every full model of `finiteOrder` is finite. -/
theorem finite_of_holds_finiteOrder (h : Holds M (finiteOrder : Sentence Language.order σ)) :
    Finite M := by
  obtain ⟨h, h₁, h₂⟩ := holds_finiteOrder_iff.mp h
  have hanti : M ⊨ (leSymb (L := Language.order)).antisymmetric := by
    simp only [linearOrderSentence, Sentence.Realize, Language.Formula.realize_inf] at h
    exact h.1.1.2
  rw [Relations.realize_antisymmetric] at hanti
  exact finite_of_least_greatest (fun a b => hanti.antisymm a b) (fun S hS => h₁ ⟨S, hS⟩)
    fun S hS => h₂ ⟨S, hS⟩

end

/-- Every finite linear order is a full model of `finiteOrder`. -/
theorem holds_finiteOrder {M : Type x} [LinearOrder M] [Finite M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] [Interp σ M] :
    Holds M (finiteOrder : Sentence Language.order σ) := by
  refine holds_finiteOrder_iff.mpr ⟨?_, fun X => ?_, fun X => ?_⟩
  · simp only [linearOrderSentence, Sentence.Realize, Language.Formula.realize_inf]
    have h : M ⊨ Language.order.linearOrderTheory := inferInstance
    simp only [linearOrderTheory, partialOrderTheory, preorderTheory, Theory.model_insert_iff,
      Theory.model_singleton_iff] at h
    exact ⟨⟨⟨h.2.2.1, h.2.1⟩, h.2.2.2⟩, h.1⟩
  · obtain ⟨a, ha, h⟩ := X.1.toFinite.exists_minimal X.2
    exact ⟨a, ha, fun b hb => (relMap_leSymb _).mpr (le_of_not_gt fun h' => h'.not_ge (h hb h'.le))⟩
  · obtain ⟨a, ha, h⟩ := X.1.toFinite.exists_maximal X.2
    exact ⟨a, ha, fun b hb => (relMap_leSymb _).mpr (le_of_not_gt fun h' => h'.not_ge (h hb h'.le))⟩

/-- The values of a sequence that lie in a finite set are reached up to some index `N`. -/
theorem exists_bound {α : Type*} {f : ℕ → α} {s : Set α} (hs : s.Finite) :
    ∃ N, ∀ a ∈ s, a ∈ Set.range f → ∃ n ≤ N, f n = a := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : a ∈ Set.range f
    · obtain ⟨n, rfl⟩ := h
      refine ⟨max n N, ?_⟩
      rintro b (rfl | hb) hbr
      · exact ⟨n, le_max_left _ _, rfl⟩
      · obtain ⟨k, hk, hk'⟩ := hN b hb hbr
        exact ⟨k, hk.trans (le_max_right _ _), hk'⟩
    · refine ⟨N, ?_⟩
      rintro b (rfl | hb) hbr
      · exact absurd hbr h
      · exact hN b hb hbr

/-- **Finite orders are not first-order**: no first-order theory has exactly the models of
the plural sentence `finiteOrder`. -/
theorem not_exists_firstOrder_finiteOrder : ¬ ∃ T : Language.order.Theory,
    ∀ (M : Type) [Nonempty M] [Language.order.Structure M] [Interp σ M],
      M ⊨ T ↔ Holds M (finiteOrder : Sentence Language.order σ) := by
  rintro ⟨T, hT⟩
  let I (M : Type) [Nonempty M] : Interp σ M :=
    ⟨fun _ => .all M, fun _ _ _ => True⟩
  have hsat : (T ∪ Set.range (Sentence.cardGe Language.order)).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    obtain ⟨N, hN⟩ := exists_bound (f := Sentence.cardGe Language.order) T₀.finite_toSet
    let _ : Interp σ (Fin (N + 1)) := I _
    let _ : Language.order.Structure (Fin (N + 1)) := Language.orderStructure _
    have : Language.order.OrderedStructure (Fin (N + 1)) := ⟨fun _ => .rfl⟩
    have hM : Fin (N + 1) ⊨ T := (hT _).mpr holds_finiteOrder
    refine ⟨Theory.ModelType.mk (T := (T₀ : Language.order.Theory)) (Fin (N + 1))
      (is_model := ⟨fun φ hφ => ?_⟩)⟩
    rcases hT₀ hφ with h | h
    · exact hM.realize_of_mem φ h
    · obtain ⟨n, hn, rfl⟩ := hN φ hφ h
      rw [Sentence.realize_cardGe]
      exact (Nat.cast_le.mpr (hn.trans N.le_succ)).trans_eq (by simp)
  obtain ⟨M⟩ := hsat
  let _ : Interp σ M := I _
  have h₁ : M ⊨ T := M.is_model.mono Set.subset_union_left
  have h₂ := finite_of_holds_finiteOrder ((hT M).mp h₁)
  have h₃ : Infinite M := by
    rw [← model_infiniteTheory_iff Language.order]
    exact M.is_model.mono Set.subset_union_right
  exact not_finite M

/-! ### Compactness fails -/

/-- A set of sentences is satisfiable in the full semantics if it has a full model. The models are
those in the universe of the language, as in Mathlib's `Theory.IsSatisfiable`. -/
def FullSatisfiable {L : Language.{u, v}} (T : Set (Sentence L σ)) : Prop :=
  ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (_ : Interp σ M), ∀ φ ∈ T, Holds M φ

/-- The sentence `finiteOrder` together with "there are at least `n` things" for every `n`. -/
def unboundedFiniteOrder : Set (Sentence Language.order Signature.empty.{0}) :=
  insert finiteOrder (Set.range fun n => ofFirstOrder (Sentence.cardGe Language.order n))

/-- Every finite part of `unboundedFiniteOrder` has a full model. -/
theorem fullSatisfiable_of_finite {T : Set (Sentence Language.order Signature.empty.{0})}
    (hT : T ⊆ unboundedFiniteOrder) (hfin : T.Finite) : FullSatisfiable T := by
  obtain ⟨N, hN⟩ := exists_bound
    (f := fun n => (ofFirstOrder (Sentence.cardGe Language.order n) : Sentence _ _)) hfin
  let _ : Language.order.Structure (Fin (N + 1)) := Language.orderStructure _
  have : Language.order.OrderedStructure (Fin (N + 1)) := ⟨fun _ => .rfl⟩
  refine ⟨Fin (N + 1), inferInstance, inferInstance, inferInstance, fun φ hφ => ?_⟩
  rcases hT hφ with rfl | h
  · exact holds_finiteOrder
  · obtain ⟨n, hn, rfl⟩ := hN φ hφ h
    rw [holds_ofFirstOrder, Sentence.realize_cardGe]
    exact (Nat.cast_le.mpr (hn.trans N.le_succ)).trans_eq (by simp)

/-- The whole set has no full model, in any universe. -/
theorem not_forall_holds_unboundedFiniteOrder (M : Type x) [Language.order.Structure M]
    [Interp Signature.empty.{0} M] :
    ¬ ∀ φ ∈ unboundedFiniteOrder, Holds M φ := by
  intro h
  have h₁ : Finite M := finite_of_holds_finiteOrder (h _ (.inl rfl))
  have h₂ : M ⊨ Language.order.infiniteTheory := by
    refine ⟨fun φ hφ => ?_⟩
    obtain ⟨n, rfl⟩ := hφ
    exact (holds_ofFirstOrder (σ := Signature.empty.{0}) _).mp (h _ (.inr ⟨n, rfl⟩))
  rw [model_infiniteTheory_iff] at h₂
  exact not_finite M

/-- **The full semantics of plural logic is not compact.** -/
theorem not_compact : ∃ T : Set (Sentence Language.order Signature.empty.{0}),
    (∀ T₀ ⊆ T, T₀.Finite → FullSatisfiable T₀) ∧ ¬ FullSatisfiable T :=
  ⟨unboundedFiniteOrder, fun _ h h' => fullSatisfiable_of_finite h h',
    fun ⟨M, _, _, _, h⟩ => not_forall_holds_unboundedFiniteOrder M h⟩

/-! ### The Geach–Kaplan sentence -/

/-- The relation symbols "is a critic" and "admires". -/
inductive CriticsRel : ℕ → Type
  /-- `x` is a critic. -/
  | critic : CriticsRel 1
  /-- `x` admires `y`. -/
  | admires : CriticsRel 2

/-- The first-order language with the predicates "is a critic" and "admires". -/
def critics : Language.{0, 0} := ⟨fun _ => Empty, CriticsRel⟩

/-- The symbol for "is a critic". -/
def critics.critic : critics.Relations 1 := .critic

/-- The symbol for "admires". -/
def critics.admires : critics.Relations 2 := .admires

/-- The structure with given critics and a given relation of admiration. -/
abbrev criticsStructure {M : Type x} (C : M → Prop) (A : M → M → Prop) : critics.Structure M where
  funMap f := f.elim
  RelMap
    | .critic, v => C (v 0)
    | .admires, v => A (v 0) (v 1)

/-- **Some critics admire only one another**: there are some things such that each of them is a
critic, and if one of them admires anything, then that is one of them too, and is not
the same. As usual this is also true if there is a critic who admires nobody. -/
def geachKaplan : Sentence critics σ :=
  Formula.exP ((Formula.all ((isOneOf 0 0).imp (rel₁ critics.critic 0))).and
    (Formula.all (Formula.all (((isOneOf 0 0).and (rel₂ critics.admires 0 1)).imp
      ((isOneOf 1 0).and (Formula.not (.equal (.var 0) (.var 1))))))))

/-- `x` is a critic. -/
abbrev IsCritic {M : Type x} [critics.Structure M] (a : M) : Prop :=
  Structure.RelMap critics.critic ![a]

/-- `x` admires `y`. -/
abbrev Admires {M : Type x} [critics.Structure M] (a b : M) : Prop :=
  Structure.RelMap critics.admires ![a, b]

/-- What the Geach–Kaplan sentence says: there is a nonempty set of critics who admire only other
members of this set. -/
theorem holds_geachKaplan_iff {M : Type x} [critics.Structure M] [Interp σ M] :
    Holds M (geachKaplan : Sentence critics σ) ↔ ∃ X : Set M, X.Nonempty ∧ (∀ a ∈ X, IsCritic a) ∧
      ∀ a b, a ∈ X → Admires a b → b ∈ X ∧ a ≠ b := by
  have h0 (a b : M) : push (push (Fin.elim0 : Fin 0 → M) a) b 0 = a := rfl
  have h1 (a b : M) : push (push (Fin.elim0 : Fin 0 → M) a) b 1 = b := rfl
  have h2 (a : M) : push (Fin.elim0 : Fin 0 → M) a 0 = a := rfl
  have h3 (X : Plurality M) : push (Fin.elim0 : Fin 0 → Plurality M) X 0 = X := rfl
  simp only [Holds, geachKaplan, Formula.realize_exP, Formula.realize_and, Formula.realize_all,
    Formula.realize_imp, realize_isOneOf, realize_rel₁, realize_rel₂, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, h0,
    h1, h2, h3, Set.mem_univ, true_and, and_imp]
  exact ⟨fun ⟨X, h⟩ => ⟨X.1, X.2, h⟩, fun ⟨X, hX, h⟩ => ⟨⟨X, hX⟩, h⟩⟩

/-- `a` is a critic who does not admire himself or herself, and the same holds for everybody
who can be reached from `a` in at most `n` steps of admiration. -/
def Selfless {M : Type x} [critics.Structure M] : ℕ → M → Prop
  | 0, a => IsCritic a ∧ ¬ Admires a a
  | n + 1, a => (IsCritic a ∧ ¬ Admires a a) ∧ ∀ b, Admires a b → Selfless n b

/-- The Geach–Kaplan sentence is true iff some critic satisfies all the conditions `Selfless n`,
which are first-order one by one. -/
theorem holds_geachKaplan_iff_exists {M : Type x} [critics.Structure M] [Interp σ M] :
    Holds M (geachKaplan : Sentence critics σ) ↔ ∃ a : M, ∀ n, Selfless n a := by
  rw [holds_geachKaplan_iff]
  constructor
  · rintro ⟨X, ⟨a, ha⟩, hC, hX⟩
    have h0 (b) (hb : b ∈ X) : IsCritic b ∧ ¬ Admires b b :=
      ⟨hC b hb, fun h => (hX b b hb h).2 rfl⟩
    have key (n : ℕ) : ∀ b ∈ X, Selfless n b := by
      induction n with
      | zero => exact h0
      | succ n ih => exact fun b hb => ⟨h0 b hb, fun c hc => ih c (hX b c hb hc).1⟩
    exact ⟨a, fun n => key n a ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨{b | ∀ n, Selfless n b}, ⟨a, ha⟩, fun b hb => (hb 0).1, fun b c hb hbc => ?_⟩
    refine ⟨fun n => (hb (n + 1)).2 c hbc, ?_⟩
    rintro rfl
    exact (hb 0).2 hbc

/-- The first-order formula for `Selfless n`, about the last variable. -/
def selfless (α : Type) : ℕ → ∀ k : ℕ, critics.BoundedFormula α (k + 1)
  | 0, k => (Relations.boundedFormula₁ critics.critic (&(Fin.last k))) ⊓
      ∼(Relations.boundedFormula₂ critics.admires (&(Fin.last k)) (&(Fin.last k)))
  | n + 1, k => selfless α 0 k ⊓
      ∀' ((Relations.boundedFormula₂ critics.admires (&(Fin.last k).castSucc)
        (&(Fin.last (k + 1)))) ⟹ selfless α n (k + 1))

theorem realize_selfless {M : Type x} [critics.Structure M] {α : Type} (v : α → M) (n : ℕ) :
    ∀ (k : ℕ) (xs : Fin (k + 1) → M),
      (selfless α n k).Realize v xs ↔ Selfless n (xs (Fin.last k)) := by
  have h0 (k : ℕ) (xs : Fin (k + 1) → M) :
      (selfless α 0 k).Realize v xs ↔ Selfless 0 (xs (Fin.last k)) := by
    simp [selfless, Selfless, BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂]
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro k xs
    rw [selfless, BoundedFormula.realize_inf, h0]
    refine and_congr .rfl ?_
    simp [ih, BoundedFormula.realize_rel₂]

/-- `Selfless n` as a formula with one free variable. -/
def selflessFormula (n : ℕ) : critics.Formula Unit :=
  ∃' ((&0 =' (Term.var (Sum.inl ()))) ⊓ selfless Unit n 0)

theorem realize_selflessFormula {M : Type x} [critics.Structure M] (v : Unit → M) (n : ℕ) :
    (selflessFormula n).Realize v ↔ Selfless n (v ()) := by
  simp only [selflessFormula, Language.Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
    realize_selfless]
  constructor
  · rintro ⟨a, h, h'⟩
    exact h ▸ h'
  · exact fun h => ⟨v (), rfl, h⟩

/-- A chain of critics `0, 1, 2, …` in which each one admires the next, except that everybody from
`N` on admires only himself or herself. -/
abbrev chain (N : ℕ) : critics.Structure ℕ :=
  criticsStructure (fun _ => True) fun a b => (a < N ∧ b = a + 1) ∨ (N ≤ a ∧ b = a)

/-- In the chain with the bound `N` the critic `a` satisfies `Selfless n` as long as `a + n < N`. -/
theorem selfless_chain (N n a : ℕ) (h : a + n < N) : @Selfless ℕ (chain N) n a := by
  let _ := chain N
  have h0 (b : ℕ) (hb : b < N) : IsCritic b ∧ ¬ Admires b b := by
    refine ⟨trivial, ?_⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd (show b = b + 1 from h) (by omega)
    · exact absurd (show N ≤ b from h) (by omega)
  induction n generalizing a with
  | zero => exact h0 a h
  | succ n ih =>
    refine ⟨h0 a (by omega), ?_⟩
    rintro b (⟨-, hb⟩ | ⟨ha, -⟩)
    · obtain rfl : b = a + 1 := hb
      exact ih _ (by omega)
    · exact absurd (show N ≤ a from ha) (by omega)

/-- In a chain no critic satisfies all the conditions `Selfless n`. -/
theorem not_forall_selfless_chain (N a : ℕ) : ¬ ∀ n, @Selfless ℕ (chain N) n a := by
  let _ := chain N
  intro h
  have key (k : ℕ) : ∀ n, Selfless n (a + k) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      by_cases hk : a + k < N
      · exact fun n => (ih (n + 1)).2 _ (.inl ⟨hk, rfl⟩)
      · exact absurd (show Admires (a + k) (a + k) from .inr ⟨not_lt.mp hk, rfl⟩) (ih 0).2
  exact (key N 0).2 (.inr ⟨Nat.le_add_left N a, rfl⟩)

/-- **The Geach–Kaplan sentence is not first-order**: no first-order sentence about "critic" and
"admires" is true in exactly those structures in `Type` in which some critics admire only one
another. -/
theorem not_exists_firstOrder_geachKaplan : ¬ ∃ ψ : critics.Sentence,
    ∀ (M : Type) [Nonempty M] [critics.Structure M],
      M ⊨ ψ ↔ Holds M (geachKaplan : Sentence critics Signature.empty.{0}) := by
  rintro ⟨ψ, hψ⟩
  let T : critics[[Unit]].Theory :=
    insert ((critics.lhomWithConstants Unit).onSentence (∼ψ))
      (Set.range fun n => Language.Formula.equivSentence (selflessFormula n))
  have hsat : T.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T₀ hT₀
    obtain ⟨N, hN⟩ := exists_bound
      (f := fun n => Language.Formula.equivSentence (selflessFormula n)) T₀.finite_toSet
    let _ : critics.Structure ℕ := chain (N + 1)
    let _ : (constantsOn Unit).Structure ℕ := constantsOn.structure fun _ => 0
    refine ⟨Theory.ModelType.mk (T := (T₀ : critics[[Unit]].Theory)) ℕ
      (is_model := ⟨fun φ hφ => ?_⟩)⟩
    rcases hT₀ hφ with rfl | h
    · rw [LHom.realize_onSentence, Sentence.realize_not, hψ ℕ, holds_geachKaplan_iff_exists]
      rintro ⟨a, ha⟩
      exact not_forall_selfless_chain _ a ha
    · obtain ⟨n, hn, rfl⟩ := hN φ hφ h
      rw [Language.Formula.realize_equivSentence, realize_selflessFormula]
      exact selfless_chain (N + 1) n 0 (by omega)
  obtain ⟨M⟩ := hsat
  let _ : critics.Structure M := (critics.lhomWithConstants Unit).reduct M
  have : (critics.lhomWithConstants Unit).IsExpansionOn M :=
    (critics.lhomWithConstants Unit).isExpansionOn_reduct M
  have h₁ := M.is_model.realize_of_mem _ (Set.mem_insert _ _)
  rw [LHom.realize_onSentence, Sentence.realize_not, hψ M, holds_geachKaplan_iff_exists] at h₁
  refine h₁ ⟨((critics.con () : critics[[Unit]].Constants) : M), fun n => ?_⟩
  have h₂ := M.is_model.realize_of_mem _ (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  rwa [Language.Formula.realize_equivSentence, realize_selflessFormula] at h₂

end PluralLogic
