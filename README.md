# proof-theory

[![CI](https://github.com/moenarch-research/proof-theory/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/proof-theory/actions/workflows/ci.yml)

Sequent calculi for classical and intuitionistic propositional logic, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/proof-theory/)** · [all definitions and theorems](https://moenarch-research.github.io/proof-theory/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ProofTheory.Formula`](ProofTheory/Formula.lean) | formulas, subformulas, atoms with their signs, connectives, substitution, truth values |
| [`ProofTheory.Classical`](ProofTheory/Classical.lean) | the calculus `G3c` with multisets on both sides; inversion, weakening and contraction with the same height; admissibility of cut; soundness and consistency |
| [`ProofTheory.Intuitionistic`](ProofTheory/Intuitionistic.lean) | the calculus `G3i` with one formula on the right; the same results as for `G3c`; the disjunction property, also with Harrop premises |
| [`ProofTheory.Subformula`](ProofTheory/Subformula.lean) | derivations as trees, their height, the subformula property |
| [`ProofTheory.Hilbert`](ProofTheory/Hilbert.lean) | Hilbert systems and natural deduction, their equivalence with the sequent calculi, the separation theorem |
| [`ProofTheory.Interpolation`](ProofTheory/Interpolation.lean) | Maehara's method; the theorems of Lyndon, Craig and Beth for both logics |
| [`ProofTheory.Decision`](ProofTheory/Decision.lean) | proof search as a program for both logics, with a countermodel in the classical case; completeness of `G3c` |
| [`ProofTheory.Normalization`](ProofTheory/Normalization.lean) | natural deductions for implication as simply typed terms: strong normalisation, normal derivations |

For example:

```lean
theorem G3c.Derivable.cut (h : Derivable Γ (A ::ₘ Δ)) (h' : Derivable (A ::ₘ Γ) Δ) : Derivable Γ Δ

theorem G3i.lyndon (h : Derivable {A} B) : ∃ C, Derivable {A} C ∧ Derivable {C} B ∧
    ∀ b, C.signedAtoms b ⊆ A.signedAtoms b ∩ B.signedAtoms b

theorem hilbert_separation {K : Set Connective} (h : Hilbert (intAxioms K) Γ C) :
    Hilbert (intAxioms (connectivesOf Γ C)) Γ C
```

The proofs of cut admissibility, interpolation and separation work on derivations and use no models. The decision procedures run: `decide` settles `G3i.Derivable 0 (p ⋎ ∼p)`, and `G3c.refute` returns the atoms that are true in a countermodel.

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ProofTheory"
git = "https://github.com/moenarch-research/proof-theory"
rev = "v0.1.0"
```

Then `import ProofTheory`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The library is about propositional logic. It has no quantifiers. For first-order logic see the related work below.

* The height is a bound: `G3c n Γ Δ` says that there is a derivation of height at most `n`.
* Cut is shown to be admissible. There is no calculus with a cut rule and no bound for the growth of derivations.
* The search for intuitionistic logic answers yes or no. It returns no derivation and no Kripke model. The library has no Kripke semantics; the tests use small Kripke models to check the search.
* Normalisation covers the terms for implication. A step removes a detour, that is, an introduction followed by an elimination (beta reduction, without eta). Every sequence of steps comes to an end. Confluence, and so the uniqueness of normal forms, is not proved.
* The separation theorems are about the usual axiom schemes, listed in `IntAxiom`. The classical one counts Peirce's law among the axioms for implication.

## Related work

* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) treats first-order logic in Lean 4: the calculus LK with cut elimination, completeness and interpolation, besides arithmetic and other logics. For classical propositional logic it has a calculus with a cut rule and its completeness. [FormalizedFormalLogic/ProvabilityLogic](https://github.com/FormalizedFormalLogic/ProvabilityLogic) has interpolation for provability logic.
* [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) contains a first-order sequent calculus over Mathlib's syntax with syntactic cut elimination.
* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) contains a sequent calculus for classical propositional logic with cut elimination, the subformula property and Craig interpolation, and calculi for an intuitionistic modal logic.
* [staroperator/sequent-calculus-lean](https://github.com/staroperator/sequent-calculus-lean) has propositional LJ and LK with cut elimination. [vajrabhrt/NatDed](https://github.com/vajrabhrt/NatDed) proves weak normalisation for natural deduction with all connectives, intuitionistic and classical. Here normalisation is strong, but only for implication.
* [leanprover/cslib](https://github.com/leanprover/cslib) has natural deduction for propositional logic, strong normalisation for the simply typed lambda calculus, and cut elimination for linear logic.
* Mathlib's tactic `itauto` searches with Dyckhoff's rules and produces Lean proofs. It is a tactic, without a theorem that it finds every proof. `G3i.search_iff` is such a theorem for the search here.
* [moenarch-research/linear-logic](https://github.com/moenarch-research/linear-logic) is about a sequent calculus without weakening and contraction.

This library stays with propositional logic and treats the classical and the intuitionistic calculus side by side: height, separation, signs of atoms in interpolants, and proof search as a program.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

Some tests run the two search procedures on all formulas with up to three connectives over two atoms and falsity, and compare the results with truth tables and small Kripke models. These tests use `#guard`: the results are computed by Lean's evaluator and not checked by its kernel.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* W. Craig, *Three uses of the Herbrand–Gentzen theorem in relating model theory and proof theory*, Journal of Symbolic Logic 22 (1957), 269–285
* R. Dyckhoff, *Contraction-free sequent calculi for intuitionistic logic*, Journal of Symbolic Logic 57 (1992), 795–807
* J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989
* R. Harrop, *Concerning formulas of the types A → B ∨ C, A → (Ex)B(x) in intuitionistic formal systems*, Journal of Symbolic Logic 25 (1960), 27–32
* A. Horn, *The separation theorem of intuitionist propositional calculus*, Journal of Symbolic Logic 27 (1962), 391–399
* R. C. Lyndon, *An interpolation theorem in the predicate calculus*, Pacific Journal of Mathematics 9 (1959), 129–142
* S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001
* W. W. Tait, *Intensional interpretations of functionals of finite type I*, Journal of Symbolic Logic 32 (1967), 198–212
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd edition, Cambridge University Press, 2000

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
