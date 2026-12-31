/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProofTheory

/-! # Worked examples -/

namespace ProofTheory.Examples

open Formula

/-- the atoms -/
abbrev p : Formula ℕ := atom 0
/-- the atoms -/
abbrev q : Formula ℕ := atom 1
/-- the atoms -/
abbrev r : Formula ℕ := atom 2

/-! ## Classical and intuitionistic laws, by proof search inside the kernel -/

section Laws

/-- excluded middle -/
abbrev lem : Formula ℕ := p ⋎ ∼p
/-- Peirce's law -/
abbrev peirce : Formula ℕ := ((p ⇒ q) ⇒ p) ⇒ p
/-- elimination of a double negation -/
abbrev dne : Formula ℕ := ∼∼p ⇒ p
/-- the De Morgan law that is not intuitionistic -/
abbrev deMorgan : Formula ℕ := ∼(p ⋏ q) ⇒ ∼p ⋎ ∼q
/-- Dummett's axiom -/
abbrev dummett : Formula ℕ := (p ⇒ q) ⋎ (q ⇒ p)
/-- the Kreisel–Putnam axiom -/
abbrev kreiselPutnam : Formula ℕ := (∼p ⇒ q ⋎ r) ⇒ (∼p ⇒ q) ⋎ (∼p ⇒ r)

-- All of them are classical laws.
example : ∀ A ∈ [lem, peirce, dne, deMorgan, dummett, kreiselPutnam], G3c.Derivable 0 {A} := by
  decide

-- None of them is an intuitionistic law.
example : ∀ A ∈ [lem, peirce, dne, deMorgan, dummett, kreiselPutnam], ¬ G3i.Derivable 0 A := by
  decide

-- Their double negations are intuitionistic laws, as Glivenko's theorem says.
example : ∀ A ∈ [lem, peirce, dne, deMorgan, dummett, kreiselPutnam],
    G3i.Derivable 0 (∼∼A) := by
  decide

-- Intuitionistic laws: distributivity, contraposition, three negations, currying, the other
-- De Morgan law.
example : ∀ A ∈ [p ⋏ (q ⋎ r) ⇒ (p ⋏ q) ⋎ (p ⋏ r), (p ⇒ q) ⇒ ∼q ⇒ ∼p, ∼(∼(∼p)) ⇒ ∼p,
    (p ⋏ q ⇒ r) ⇒ p ⇒ q ⇒ r, ∼(p ⋎ q) ⇒ ∼p ⋏ ∼q, ∼p ⋎ q ⇒ p ⇒ q], G3i.Derivable 0 A := by
  decide

end Laws

/-! ## Countermodels -/

-- `p ⇒ q` fails if `p` is true and `q` is false.
example : G3c.refute [] [p ⇒ q] = some [0] := by decide

example : G3c.refute [p ⋎ q, ∼p] [q] = none := by decide

example : ¬ G3c.Derivable {p ⋎ q} {p ⋏ q} := by decide

/-! ## A derivation tree -/

/-- A derivation of `p ⋏ q ⇒ q ⋏ p`. -/
def swapTree : G3i.Tree 0 (p ⋏ q ⇒ q ⋏ p) :=
  .impR (.andL (.andR (.ax (by simp)) (.ax (by simp))))

example : swapTree.height = 3 := rfl

example : G3i 3 0 (p ⋏ q ⇒ q ⋏ p) := G3i.iff_exists_tree.2 ⟨swapTree, le_rfl⟩

-- There is no derivation of height 0.
example : ¬ G3i 0 (0 : Multiset (Formula ℕ)) (p ⋏ q ⇒ q ⋏ p) := by
  intro h
  cases h with
  | botL h => simp at h

/-! ## Interpolation -/

-- `q` is an interpolant for `p ⋏ q ⇒ q ⋎ r`.
example : G3i.Interpolant q {p ⋏ q} 0 (q ⋎ r) where
  left := by decide
  right := by decide
  atoms_left b := by cases b <;> simp [signedAtoms]
  atoms_right b := by cases b <;> simp [signedAtoms]

-- The atom `p` occurs in `q ⋏ ∼p` and in `p ⋎ q`, but with different signs. So Craig's theorem
-- would allow it in the interpolant, and Lyndon's theorem does not.
example : (0 : ℕ) ∈ (q ⋏ ∼p).atoms ∩ (p ⋎ q).atoms := by simp [atoms]

example : ∃ C : Formula ℕ, G3c.Derivable {q ⋏ ∼p} {C} ∧ G3c.Derivable {C} {p ⋎ q} ∧
    0 ∉ C.atoms := by
  obtain ⟨C, hl, hr, hC⟩ := G3c.lyndon (A := q ⋏ ∼p) (B := p ⋎ q) (by decide)
  refine ⟨C, hl, hr, fun h => ?_⟩
  rw [atoms_eq] at h
  rcases h with h | h <;> have := hC _ h <;> simp [signedAtoms] at this

/-- `p` is defined to be `q ⋏ r`. -/
abbrev definition : Formula ℕ := (p ⇒ q ⋏ r) ⋏ (q ⋏ r ⇒ p)

-- Beth's theorem finds an explicit definition of `p` without `p`.
example : ∃ C : Formula ℕ, C.atoms ⊆ definition.atoms \ {0} ∧
    G3i.Derivable {definition} (p ⇒ C) ∧ G3i.Derivable {definition} (C ⇒ p) :=
  G3i.beth (p := 0) (q := 3) (by decide) (by simp [atoms]) (by decide)

/-! ## The disjunction property -/

-- Without premises a derivable disjunction has a derivable part.
example : G3i.Derivable 0 ((p ⇒ p) ⋎ q) ∧ G3i.Derivable 0 (p ⇒ p) := by decide

-- With a disjunction as a premise this is false.
example : G3i.Derivable {p ⋎ q} (p ⋎ q) ∧ ¬ G3i.Derivable {p ⋎ q} p ∧
    ¬ G3i.Derivable {p ⋎ q} q := by
  decide

-- A Harrop premise can contain a disjunction on the left of an implication.
example (h : G3i.Derivable {(p ⋎ q) ⇒ r} (p ⋎ q)) :
    G3i.Derivable {(p ⋎ q) ⇒ r} p ∨ G3i.Derivable {(p ⋎ q) ⇒ r} q :=
  h.or_of_isHarrop (by simp [IsHarrop])

-- Classical logic does not have the disjunction property.
example : G3c.Derivable 0 {p ⋎ ∼p} ∧ ¬ G3c.Derivable 0 {p} ∧ ¬ G3c.Derivable 0 {∼p} := by decide

/-! ## Hilbert systems, natural deduction and separation -/

/-- `p ⇒ p` from the schemes K and S. -/
example : Hilbert (intAxioms {.imp}) ∅ (p ⇒ p) :=
  .mp (.mp (.ax ⟨_, rfl, .s p (p ⇒ p) p⟩) (.ax ⟨_, rfl, .k p (p ⇒ p)⟩)) (.ax ⟨_, rfl, .k p p⟩)

/-- Excluded middle in classical natural deduction. -/
example : NaturalDeduction True ∅ (p ⋎ ∼p) := by
  refine .raa trivial (.impE (A := p ⋎ ∼p) (.hyp (by simp)) (.orI₂ (.impI ?_)))
  exact .impE (A := p ⋎ ∼p) (.hyp (by simp)) (.orI₁ (.hyp (by simp)))

/-- Peirce's law needs a classical axiom, although it is an implicational formula. -/
example : ¬ Hilbert (intAxioms Set.univ) ∅ (((p ⇒ q) ⇒ p) ⇒ p) := by
  have h : ¬ G3i.Derivable 0 (((p ⇒ q) ⇒ p) ⇒ p) := by decide
  rw [← hilbert_iff_g3i] at h
  simpa using h

/-- An implicational classical law follows from K, S and Peirce's law. -/
example : Hilbert (classicalAxioms {.imp}) ∅ (((p ⇒ q) ⇒ r) ⇒ (p ⇒ r) ⇒ r) := by
  have h : G3c.Derivable 0 {((p ⇒ q) ⇒ r) ⇒ (p ⇒ r) ⇒ r} := by decide
  have h := hilbert_classical_separation (hilbert_iff_g3c.2 h)
  simpa [connectivesOf, connectives] using h

/-! ## Normalisation -/

/-- `(λ x. x) y`, with one open assumption `y : p`. -/
abbrev detour : Term [p] p := .app (.lam (.var .zero)) (.var .zero)

example : detour.Step (.var .zero) := .beta ..

example : ¬ detour.IsNormal := fun h => h _ (.beta ..)

example : (Term.var .zero : Term [p] p).IsNormal := nofun

/-- No closed derivation has Peirce's law as its formula. -/
example : ¬ Nonempty (Term [] (((p ⇒ q) ⇒ p) ⇒ p)) := by
  rw [nonempty_term_iff_g3i (by simp [connectives]) (by simp)]
  decide

end ProofTheory.Examples
