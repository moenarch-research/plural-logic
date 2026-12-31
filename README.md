# plural-logic

[![CI](https://github.com/moenarch-research/plural-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/plural-logic/actions/workflows/ci.yml)

Plural logic in Lean 4 on top of Mathlib: quantifiers over some things, “is one of”, collective predicates, and what they add to first-order logic.

**[Tour with examples](https://moenarch-research.github.io/plural-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/plural-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`PluralLogic.Basic`](PluralLogic/Basic.lean) | the language `PFO+` over a Mathlib first-order language; truth over nonempty sets, with a chosen range for the plural quantifiers; change of variables; first-order formulas as a part |
| [`PluralLogic.Axioms`](PluralLogic/Axioms.lean) | comprehension, nonemptiness and the indiscernibility of pluralities with the same members; Henkin models |
| [`PluralLogic.Monadic`](PluralLogic/Monadic.lean) | translations into monadic second-order logic and back, with the treatment of the empty set |
| [`PluralLogic.Expressive`](PluralLogic/Expressive.lean) | a sentence whose models are the finite linear orders; the full semantics is not compact; the Geach–Kaplan sentence is not first-order |
| [`PluralLogic.Henkin`](PluralLogic/Henkin.lean) | translation of the Henkin semantics into first-order logic; the Henkin semantics is compact; an infinite Henkin model of the sentence for finite orders |
| [`PluralLogic.Cantor`](PluralLogic/Cantor.lean) | with at least two things there are more pluralities than things; in a Henkin model with at least two things no formula codes pluralities by things |
| [`PluralLogic.Predication`](PluralLogic/Predication.lean) | distributive, collective and cumulative predicates; covers; the cumulative reading of relations |
| [`PluralLogic.Mereology`](PluralLogic/Mereology.lean) | pluralities as an atomistic mereology; every atomistic mereology is of this form |

For example:

```lean
theorem not_exists_firstOrder_geachKaplan : ¬ ∃ ψ : critics.Sentence,
    ∀ (M : Type) [Nonempty M] [critics.Structure M],
      M ⊨ ψ ↔ Holds M (geachKaplan : Sentence critics Signature.empty.{0})

theorem henkinSatisfiable_of_finite {T : Set (Sentence L σ)}
    (h : ∀ T₀ ⊆ T, T₀.Finite → HenkinSatisfiable T₀) : HenkinSatisfiable T

theorem mk_lt_mk_plurality [Nontrivial M] : #M < #(Plurality M)

theorem distributive_iff : Distributive P ↔ Cumulative P ∧ Divisive P

theorem atomisticMereology_iff {α : Type u} [PartialOrder α] :
    AtomisticMereology α ↔ ∃ M : Type u, Nonempty (α ≃o Plurality M)
```

Here `geachKaplan` is the sentence “some critics admire only one another”.

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "PluralLogic"
git = "https://github.com/moenarch-research/plural-logic"
rev = "v0.1.0"
```

Then `import PluralLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The language has first-order terms, plural variables, plural constants, and predicates with singular and plural places. There are no terms for lists (“Abe and Bert”) or descriptions (“the critics”), and no variables for pluralities of pluralities.

The semantics is set-based: the value of a plural variable is a nonempty set. The library does not take sides on whether plural logic is ontologically innocent, and it has no semantics in a plural metalanguage. Comprehension holds for every formula that is true of something, so critical plural logic, which restricts it, is not covered.

There is no proof system. The axioms are shown to be true, and the translations to preserve truth. That the translations also preserve provability is not treated. For the Henkin semantics compactness is proved, but not completeness for a calculus.

In the translation back from monadic second-order logic, an atomic formula with a collective predicate counts as false of the empty set. For the language without collective predicates this makes no difference.

`finiteOrder` characterises the finite linear orders with the help of the order. The library makes no claim about finiteness in the language with identity alone. `not_exists_firstOrder_finiteOrder` excludes every first-order theory, `not_exists_firstOrder_geachKaplan` every single first-order sentence. The structures in both theorems are in `Type`.

Other statements about all structures also stay within one universe. `exists_monadic_iff` compares the two languages on the structures in a universe that can be chosen. `FullSatisfiable` and `HenkinSatisfiable`, and with them the theorems on compactness, ask for a model in the universe of the language, as Mathlib does for first-order logic. That a set of sentences with a model in a larger universe also has one there is not proved.

The plural version of Cantor’s theorem needs two things: a single thing forms exactly one plurality (`single_bijective_iff`).

Distributive and cumulative predicates are defined by their extension. In the literature a predicate is sometimes called distributive only if the equivalence is analytic. That is not modelled.

`Mereology` compares structures. It does not say that a plurality is a whole with parts. The mereological axioms are strong supplementation, a fusion for every nonempty family, and an atom in everything.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

Most checks by enumeration over small domains use `decide` and `decide +kernel`, so Lean’s kernel evaluates them. The larger ones use `#guard`, so they are evaluated and not checked by the kernel.

## Related work

* [linglib](https://github.com/linglib-community/linglib) has the semantics of plurals in linguistics: a distributivity operator, closure under sums for predicates and relations, pluralities as nonempty sets, reciprocals and minimal covers (`Linglib/Semantics/Plurality`, `Linglib/Core/Data/Set/Cover.lean`).
* [Foundation](https://github.com/FormalizedFormalLogic/Foundation) has first-order logic with completeness, and monadic second-order logic with a sequent calculus and systems of second-order arithmetic (`Foundation/SecondOrder`).
* [formal-papers](https://github.com/google-deepmind/formal-papers) has monadic second-order logic on directed graphs (`PaperLib/Logic/SecondOrder/MonadicDigraph.lean`), and [cslib-frontier](https://github.com/cslib-community/cslib-frontier) has it on words and trees (`CslibFrontier/Logics/SecondOrder`).
* [fagin](https://github.com/szymtor/fagin) has existential second-order logic on finite structures and Fagin’s theorem.
* [mereology](https://github.com/moenarch-research/mereology) treats the axioms of mereology and their relations. It also has the nonempty sets as a model. The representation by atoms is only here.

## Origin

Written for moenarch-research.

## References

* G. Boolos, *To Be Is to Be a Value of a Variable (or to Be Some Values of Some Variables)*, Journal of Philosophy 81 (1984)
* S. Florio and Ø. Linnebo, *The Many and the One: A Philosophical Study of Plural Logic* (2021)
* N. Haslinger, E. Rosina, M. Roszkowski, V. Schmitt and V. Wurm, [*Cumulation Cross-Linguistically*](https://langsci-press.org/catalog/view/316/3291/2296-1)
* G. Link, *The Logical Analysis of Plurals and Mass Terms* (1983)
* Ø. Linnebo, [*Plural Quantification*](https://plato.stanford.edu/entries/plural-quant/), Stanford Encyclopedia of Philosophy
* A. Oliver and T. Smiley, *Plural Logic* (2013)
* R. Scha, *Distributive, Collective and Cumulative Quantification* (1981)
* R. Schwarzschild, *Pluralities* (1996)
* S. Shapiro, *Foundations without Foundationalism* (1991)
* A. Varzi, [*Mereology*](https://plato.stanford.edu/entries/mereology/), Stanford Encyclopedia of Philosophy

## Licence

[Apache 2.0](LICENSE)
