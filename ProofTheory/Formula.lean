/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Propositional formulas

The formulas are built from atoms and falsity with conjunction, disjunction and implication.
Negation `∼A` is `A ⇒ ⊥`. Classical and intuitionistic logic share this language.

* `Formula α`: formulas over a type `α` of atoms.
* `Formula.Subformula`: a formula occurs in a formula.
* `Formula.atoms`, `Formula.signedAtoms`: the atoms of a formula, and those that occur in it
  positively or negatively. The left side of an implication changes the sign.
* `Formula.connectives`: the connectives that occur in a formula.
* `Formula.subst`: the replacement of atoms by formulas.
* `Formula.eval`: the classical truth value under a valuation.
-/

@[expose] public section

namespace ProofTheory

universe u v

/-- Propositional formulas over a type `α` of atoms. -/
inductive Formula (α : Type u) : Type u
  /-- a propositional atom -/
  | atom (p : α)
  /-- falsity -/
  | bot
  /-- the conjunction `A ⋏ B` -/
  | and (A B : Formula α)
  /-- the disjunction `A ⋎ B` -/
  | or (A B : Formula α)
  /-- the implication `A ⇒ B` -/
  | imp (A B : Formula α)
  deriving DecidableEq

@[inherit_doc] scoped infixr:70 " ⋏ " => Formula.and

@[inherit_doc] scoped infixr:65 " ⋎ " => Formula.or

@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp

/-- The negation `∼A` stands for `A ⇒ bot`. -/
scoped notation:max "∼" A:max => Formula.imp A Formula.bot

/-- The connectives, with falsity as a connective without arguments. -/
inductive Connective
  /-- falsity -/
  | bot
  /-- conjunction -/
  | and
  /-- disjunction -/
  | or
  /-- implication -/
  | imp
  deriving DecidableEq

namespace Formula

variable {α : Type u} {β : Type v}

/-- Falsity is a formula. -/
instance : Inhabited (Formula α) := ⟨bot⟩

/-- The number of atoms and connectives in a formula. -/
def size : Formula α → ℕ
  | atom _ | bot => 1
  | and A B | or A B | imp A B => A.size + B.size + 1

theorem size_pos (A : Formula α) : 0 < A.size := by
  cases A <;> simp [size]

/-- `A.Subformula B`: the formula `A` occurs in `B`, possibly as `B` itself. -/
def Subformula (A : Formula α) : Formula α → Prop
  | atom p => A = atom p
  | bot => A = bot
  | and B C => A = B ⋏ C ∨ A.Subformula B ∨ A.Subformula C
  | or B C => A = B ⋎ C ∨ A.Subformula B ∨ A.Subformula C
  | imp B C => A = (B ⇒ C) ∨ A.Subformula B ∨ A.Subformula C

/-- Every formula is a subformula of itself. -/
@[refl]
theorem Subformula.refl (A : Formula α) : A.Subformula A := by
  cases A <;> simp [Subformula]

/-- A subformula of a subformula is a subformula. -/
theorem Subformula.trans {A B C : Formula α} (hAB : A.Subformula B) (hBC : B.Subformula C) :
    A.Subformula C := by
  induction C with
  | atom | bot => cases hBC; exact hAB
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rcases hBC with rfl | h | h
    exacts [hAB, .inr (.inl (ih₁ h)), .inr (.inr (ih₂ h))]

/-- The atoms that occur in a formula. -/
def atoms : Formula α → Set α
  | atom p => {p}
  | bot => ∅
  | and A B | or A B | imp A B => A.atoms ∪ B.atoms

/-- `A.signedAtoms true` are the atoms that occur positively in `A`, `A.signedAtoms false` those
that occur negatively. An atom can do both. -/
def signedAtoms : Bool → Formula α → Set α
  | true, atom p => {p}
  | false, atom _ => ∅
  | _, bot => ∅
  | b, and A B | b, or A B => A.signedAtoms b ∪ B.signedAtoms b
  | b, imp A B => A.signedAtoms (!b) ∪ B.signedAtoms b

/-- Every atom of a formula occurs in it positively or negatively. -/
theorem atoms_eq (A : Formula α) : A.atoms = A.signedAtoms true ∪ A.signedAtoms false := by
  induction A with
  | atom | bot => simp [atoms, signedAtoms]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    ext p
    simp only [atoms, signedAtoms, ih₁, ih₂, Set.mem_union, Bool.not_true, Bool.not_false]
    tauto

theorem signedAtoms_subset_atoms (b : Bool) (A : Formula α) : A.signedAtoms b ⊆ A.atoms := by
  rw [atoms_eq]
  cases b
  exacts [Set.subset_union_right, Set.subset_union_left]

/-- The connectives that occur in a formula. -/
def connectives : Formula α → Set Connective
  | atom _ => ∅
  | bot => {.bot}
  | and A B => insert .and (A.connectives ∪ B.connectives)
  | or A B => insert .or (A.connectives ∪ B.connectives)
  | imp A B => insert .imp (A.connectives ∪ B.connectives)

/-- Replaces every atom `p` of a formula by the formula `σ p`. -/
def subst (σ : α → Formula β) : Formula α → Formula β
  | atom p => σ p
  | bot => bot
  | and A B => A.subst σ ⋏ B.subst σ
  | or A B => A.subst σ ⋎ B.subst σ
  | imp A B => A.subst σ ⇒ B.subst σ

/-- Two substitutions that agree on the atoms of `A` have the same effect on `A`. -/
theorem subst_congr {σ τ : α → Formula β} {A : Formula α} (h : ∀ p ∈ A.atoms, σ p = τ p) :
    A.subst σ = A.subst τ := by
  induction A with
  | atom p => exact h p rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, ih₁ fun p hp => h p (.inl hp), ih₂ fun p hp => h p (.inr hp)]

@[simp]
theorem subst_atom (A : Formula α) : A.subst atom = A := by
  induction A <;> simp_all [subst]

/-- Two substitutions one after the other are one substitution. -/
theorem subst_subst {γ : Type*} (σ : α → Formula β) (τ : β → Formula γ) (A : Formula α) :
    (A.subst σ).subst τ = A.subst fun p => (σ p).subst τ := by
  induction A <;> simp_all [subst]

/-- The atoms of `A.subst σ` are the atoms of the formulas `σ p` for the atoms `p` of `A`. -/
theorem mem_atoms_subst {σ : α → Formula β} {A : Formula α} {q : β} :
    q ∈ (A.subst σ).atoms ↔ ∃ p ∈ A.atoms, q ∈ (σ p).atoms := by
  induction A with
  | atom | bot => simp [subst, atoms]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, atoms, Set.mem_union, ih₁, ih₂, or_and_right, exists_or]

/-- The classical truth value of a formula, when `v p` says whether the atom `p` is true. -/
def eval (v : α → Prop) : Formula α → Prop
  | atom p => v p
  | bot => False
  | and A B => A.eval v ∧ B.eval v
  | or A B => A.eval v ∨ B.eval v
  | imp A B => A.eval v → B.eval v

end Formula

end ProofTheory
