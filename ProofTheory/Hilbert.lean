/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Multiset.Filter
public import ProofTheory.Intuitionistic

/-!
# Hilbert systems, natural deduction and separation

The sequent calculi without cut derive the same as Hilbert systems and natural deduction. The
translation of a cut-free derivation into a Hilbert system uses only axioms for connectives that
occur in the end sequent, and axioms for implication. This gives the separation theorem.

* `IntAxiom c A`: the formula `A` is an instance of a usual intuitionistic axiom scheme for the
  connective `c`. `intAxioms K` are the instances for the connectives in `K`, and
  `classicalAxioms K` has the instances of Peirce's law as well.
* `Hilbert Ax Γ C`: the formula `C` is derivable from axioms in `Ax` and premises in `Γ` by modus
  ponens.
* `NaturalDeduction cl Γ C`: natural deduction. It is classical if `cl` is true, and
  intuitionistic if `cl` is false.
* `naturalDeduction_iff_g3i`, `hilbert_iff_g3i`, `naturalDeduction_iff_g3c`, `hilbert_iff_g3c`: the
  three kinds of calculus are equivalent.
* `hilbert_separation`, `hilbert_classical_separation`: if `C` is derivable from `Γ` with the
  intuitionistic axioms, then those for implication and for the connectives that occur in `Γ` or
  `C` are enough. The same holds for the classical axioms, where Peirce's law is counted among the
  axioms for implication.

## References

* A. Horn, *The separation theorem of intuitionist propositional calculus*, Journal of Symbolic
  Logic 27 (1962)
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd edition, Cambridge University
  Press, 2000
-/

@[expose] public section

namespace ProofTheory

open Formula

universe u

variable {α : Type u}

/-! ### The systems -/

/-- The axiom schemes of intuitionistic propositional logic, sorted by connectives. Every scheme
contains implications besides its own connective. -/
inductive IntAxiom : Connective → Formula α → Prop
  /-- `A ⇒ (B ⇒ A)` -/
  | k (A B : Formula α) : IntAxiom .imp (A ⇒ B ⇒ A)
  /-- `(A ⇒ (B ⇒ C)) ⇒ ((A ⇒ B) ⇒ (A ⇒ C))` -/
  | s (A B C : Formula α) : IntAxiom .imp ((A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C)
  /-- `⊥ ⇒ A` -/
  | exFalso (A : Formula α) : IntAxiom .bot (bot ⇒ A)
  /-- `A ⇒ (B ⇒ A ⋏ B)` -/
  | andI (A B : Formula α) : IntAxiom .and (A ⇒ B ⇒ A ⋏ B)
  /-- `A ⋏ B ⇒ A` -/
  | andE₁ (A B : Formula α) : IntAxiom .and (A ⋏ B ⇒ A)
  /-- `A ⋏ B ⇒ B` -/
  | andE₂ (A B : Formula α) : IntAxiom .and (A ⋏ B ⇒ B)
  /-- `A ⇒ A ⋎ B` -/
  | orI₁ (A B : Formula α) : IntAxiom .or (A ⇒ A ⋎ B)
  /-- `B ⇒ A ⋎ B` -/
  | orI₂ (A B : Formula α) : IntAxiom .or (B ⇒ A ⋎ B)
  /-- `(A ⇒ C) ⇒ ((B ⇒ C) ⇒ (A ⋎ B ⇒ C))` -/
  | orE (A B C : Formula α) : IntAxiom .or ((A ⇒ C) ⇒ (B ⇒ C) ⇒ A ⋎ B ⇒ C)

/-- The instances of the intuitionistic axiom schemes for the connectives in `K`. -/
def intAxioms (K : Set Connective) : Set (Formula α) :=
  {A | ∃ c ∈ K, IntAxiom c A}

/-- The instances of Peirce's law `((A ⇒ B) ⇒ A) ⇒ A`. -/
def peirceAxioms : Set (Formula α) :=
  {C | ∃ A B, C = (((A ⇒ B) ⇒ A) ⇒ A)}

/-- The instances of the intuitionistic axiom schemes for the connectives in `K`, and those of
Peirce's law. -/
def classicalAxioms (K : Set Connective) : Set (Formula α) :=
  intAxioms K ∪ peirceAxioms

theorem intAxioms_mono {K K' : Set Connective} (h : K ⊆ K') :
    (intAxioms K : Set (Formula α)) ⊆ intAxioms K' :=
  fun _ ⟨c, hc, hA⟩ => ⟨c, h hc, hA⟩

/-- `Hilbert Ax Γ C`: the formula `C` is derivable from the axioms `Ax` and the premises `Γ` with
modus ponens as the only rule. -/
inductive Hilbert (Ax Γ : Set (Formula α)) : Formula α → Prop
  /-- an axiom -/
  | ax {A : Formula α} : A ∈ Ax → Hilbert Ax Γ A
  /-- a premise -/
  | hyp {A : Formula α} : A ∈ Γ → Hilbert Ax Γ A
  /-- modus ponens -/
  | mp {A B : Formula α} : Hilbert Ax Γ (A ⇒ B) → Hilbert Ax Γ A → Hilbert Ax Γ B

/-- Natural deduction, with the open assumptions as a set. The rule `raa` can be used only if `cl`
is true: `NaturalDeduction False` is the intuitionistic calculus, `NaturalDeduction True` the
classical one. -/
inductive NaturalDeduction (cl : Prop) : Set (Formula α) → Formula α → Prop
  /-- an assumption -/
  | hyp {Γ : Set (Formula α)} {A : Formula α} : A ∈ Γ → NaturalDeduction cl Γ A
  /-- from falsity anything follows -/
  | botE {Γ : Set (Formula α)} {A : Formula α} :
      NaturalDeduction cl Γ bot → NaturalDeduction cl Γ A
  /-- introduction of a conjunction -/
  | andI {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl Γ A → NaturalDeduction cl Γ B → NaturalDeduction cl Γ (A ⋏ B)
  /-- elimination of a conjunction, first part -/
  | andE₁ {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl Γ (A ⋏ B) → NaturalDeduction cl Γ A
  /-- elimination of a conjunction, second part -/
  | andE₂ {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl Γ (A ⋏ B) → NaturalDeduction cl Γ B
  /-- introduction of a disjunction, first part -/
  | orI₁ {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl Γ A → NaturalDeduction cl Γ (A ⋎ B)
  /-- introduction of a disjunction, second part -/
  | orI₂ {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl Γ B → NaturalDeduction cl Γ (A ⋎ B)
  /-- elimination of a disjunction: proof by cases -/
  | orE {Γ : Set (Formula α)} {A B C : Formula α} :
      NaturalDeduction cl Γ (A ⋎ B) → NaturalDeduction cl (insert A Γ) C →
      NaturalDeduction cl (insert B Γ) C → NaturalDeduction cl Γ C
  /-- introduction of an implication: the assumption `A` is discharged -/
  | impI {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl (insert A Γ) B → NaturalDeduction cl Γ (A ⇒ B)
  /-- elimination of an implication: modus ponens -/
  | impE {Γ : Set (Formula α)} {A B : Formula α} :
      NaturalDeduction cl Γ (A ⇒ B) → NaturalDeduction cl Γ A → NaturalDeduction cl Γ B
  /-- classical reductio ad absurdum: the assumption `∼A` is discharged -/
  | raa {Γ : Set (Formula α)} {A : Formula α} :
      cl → NaturalDeduction cl (insert (∼A) Γ) bot → NaturalDeduction cl Γ A

/-! ### From a Hilbert system to natural deduction -/

namespace NaturalDeduction

variable {cl : Prop} {Γ Γ' : Set (Formula α)} {A B C : Formula α}

/-- More assumptions prove more. -/
theorem mono (h : NaturalDeduction cl Γ C) (hΓ : Γ ⊆ Γ') : NaturalDeduction cl Γ' C := by
  induction h generalizing Γ' with
  | hyp h => exact hyp (hΓ h)
  | botE _ ih => exact botE (ih hΓ)
  | andI _ _ ih ih' => exact andI (ih hΓ) (ih' hΓ)
  | andE₁ _ ih => exact andE₁ (ih hΓ)
  | andE₂ _ ih => exact andE₂ (ih hΓ)
  | orI₁ _ ih => exact orI₁ (ih hΓ)
  | orI₂ _ ih => exact orI₂ (ih hΓ)
  | orE _ _ _ ih ih₁ ih₂ =>
    exact orE (ih hΓ) (ih₁ (Set.insert_subset_insert hΓ)) (ih₂ (Set.insert_subset_insert hΓ))
  | impI _ ih => exact impI (ih (Set.insert_subset_insert hΓ))
  | impE _ _ ih ih' => exact impE (ih hΓ) (ih' hΓ)
  | raa hcl _ ih => exact raa hcl (ih (Set.insert_subset_insert hΓ))

/-- The intuitionistic axioms are derivable. -/
theorem of_intAxiom {c : Connective} (h : IntAxiom c A) : NaturalDeduction cl Γ A := by
  cases h with
  | k => exact impI (impI (hyp (by simp)))
  | s A B C =>
    exact impI (impI (impI (impE (A := B) (impE (A := A) (hyp (by simp)) (hyp (by simp)))
      (impE (A := A) (hyp (by simp)) (hyp (by simp))))))
  | exFalso => exact impI (botE (hyp (by simp)))
  | andI => exact impI (impI (andI (hyp (by simp)) (hyp (by simp))))
  | andE₁ A B => exact impI (andE₁ (B := B) (hyp (by simp)))
  | andE₂ A B => exact impI (andE₂ (A := A) (hyp (by simp)))
  | orI₁ => exact impI (orI₁ (hyp (by simp)))
  | orI₂ => exact impI (orI₂ (hyp (by simp)))
  | orE A B C =>
    exact impI (impI (impI (orE (A := A) (B := B) (hyp (by simp))
      (impE (A := A) (hyp (by simp)) (hyp (by simp)))
      (impE (A := B) (hyp (by simp)) (hyp (by simp))))))

/-- Peirce's law is derivable classically. -/
theorem peirce (hcl : cl) (A B : Formula α) : NaturalDeduction cl Γ (((A ⇒ B) ⇒ A) ⇒ A) :=
  impI (raa hcl (impE (A := A) (hyp (by simp)) (impE (A := A ⇒ B) (hyp (by simp))
    (impI (botE (impE (A := A) (hyp (by simp)) (hyp (by simp))))))))

end NaturalDeduction

namespace Hilbert

variable {Ax Ax' Γ Γ' : Set (Formula α)} {A B C : Formula α}

/-- More axioms and more premises prove more. -/
theorem mono (h : Hilbert Ax Γ C) (hAx : Ax ⊆ Ax') (hΓ : Γ ⊆ Γ') : Hilbert Ax' Γ' C := by
  induction h with
  | ax h => exact ax (hAx h)
  | hyp h => exact hyp (hΓ h)
  | mp _ _ ih ih' => exact mp ih ih'

/-- A Hilbert derivation can be read as a natural deduction, if the axioms can be derived there. -/
theorem toNaturalDeduction {cl : Prop} (h : Hilbert Ax Γ C)
    (hAx : ∀ A ∈ Ax, NaturalDeduction cl Γ A) : NaturalDeduction cl Γ C := by
  induction h with
  | ax h => exact hAx _ h
  | hyp h => exact .hyp h
  | mp _ _ ih ih' => exact .impE ih ih'

/-- **The deduction theorem** for every system that contains the two schemes for implication. -/
theorem deduction (himp : intAxioms {.imp} ⊆ Ax) (h : Hilbert Ax (insert A Γ) B) :
    Hilbert Ax Γ (A ⇒ B) := by
  have k (A B : Formula α) : Hilbert Ax Γ (A ⇒ B ⇒ A) := ax (himp ⟨_, rfl, .k A B⟩)
  have s (A B C : Formula α) : Hilbert Ax Γ ((A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C) :=
    ax (himp ⟨_, rfl, .s A B C⟩)
  induction h with
  | ax h => exact mp (k _ _) (ax h)
  | hyp h =>
    rcases h with rfl | h
    · exact mp (mp (s _ (_ ⇒ _) _) (k _ _)) (k _ (bot))
    · exact mp (k _ _) (hyp h)
  | mp _ _ ih ih' => exact mp (mp (s _ _ _) ih) ih'

/-- A derivation stays one if the premises are replaced by derivable formulas. -/
theorem cut (h : Hilbert Ax Γ C) (hΓ : ∀ A ∈ Γ, Hilbert Ax Γ' A) : Hilbert Ax Γ' C := by
  induction h with
  | ax h => exact ax h
  | hyp h => exact hΓ _ h
  | mp _ _ ih ih' => exact mp ih ih'

end Hilbert

/-! ### From natural deduction to the sequent calculi, with cut -/

/-- If all formulas of `Γ₀` are `A` or belong to `Γ`, then `Γ₀` without `A` lies in `Γ`. -/
private theorem exists_discharge {Γ : Set (Formula α)} {A : Formula α}
    {Γ₀ : Multiset (Formula α)} (h : ∀ B ∈ Γ₀, B ∈ insert A Γ) :
    ∃ Γ₁ : Multiset (Formula α), (∀ B ∈ Γ₁, B ∈ Γ) ∧ Γ₀ ⊆ A ::ₘ Γ₁ := by
  classical
  refine ⟨Γ₀.filter (· ≠ A), fun B hB => ?_, fun B hB => ?_⟩
  · rw [Multiset.mem_filter] at hB
    exact (h B hB.1).resolve_left hB.2
  · by_cases hA : B = A <;> simp [hA, hB]

private theorem subset_add_left (Γ Δ : Multiset (Formula α)) : Γ ⊆ Γ + Δ :=
  Multiset.subset_of_le (Multiset.le_add_right ..)

private theorem subset_add_right (Γ Δ : Multiset (Formula α)) : Δ ⊆ Γ + Δ :=
  Multiset.subset_of_le (Multiset.le_add_left ..)

private theorem forall_mem_add {Γ : Set (Formula α)} {Γ₁ Γ₂ : Multiset (Formula α)}
    (h₁ : ∀ B ∈ Γ₁, B ∈ Γ) (h₂ : ∀ B ∈ Γ₂, B ∈ Γ) : ∀ B ∈ Γ₁ + Γ₂, B ∈ Γ :=
  fun B hB => (Multiset.mem_add.1 hB).elim (h₁ B) (h₂ B)

/-- What intuitionistic natural deduction derives from a set of premises, the sequent calculus
derives from finitely many of them. -/
theorem NaturalDeduction.exists_g3i {Γ : Set (Formula α)} {C : Formula α}
    (h : NaturalDeduction False Γ C) :
    ∃ Γ₀ : Multiset (Formula α), (∀ B ∈ Γ₀, B ∈ Γ) ∧ G3i.Derivable Γ₀ C := by
  induction h with
  | @hyp _ A h => exact ⟨{A}, by simpa using h, .identity (by simp)⟩
  | botE _ ih =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    exact ⟨Γ₀, h₀, h.cut (.botL (by simp))⟩
  | andI _ _ ih ih' =>
    obtain ⟨Γ₁, h₁, h⟩ := ih
    obtain ⟨Γ₂, h₂, h'⟩ := ih'
    exact ⟨Γ₁ + Γ₂, forall_mem_add h₁ h₂, G3i.Derivable.andR_iff.2
      ⟨h.mono (subset_add_left ..), h'.mono (subset_add_right ..)⟩⟩
  | andE₁ _ ih => exact ih.imp fun _ h => ⟨h.1, (G3i.Derivable.andR_iff.1 h.2).1⟩
  | andE₂ _ ih => exact ih.imp fun _ h => ⟨h.1, (G3i.Derivable.andR_iff.1 h.2).2⟩
  | orI₁ _ ih => exact ih.imp fun _ h => ⟨h.1, h.2.orR₁⟩
  | orI₂ _ ih => exact ih.imp fun _ h => ⟨h.1, h.2.orR₂⟩
  | orE _ _ _ ih ih₁ ih₂ =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    obtain ⟨Γ₁, h₁, h'⟩ := ih₁
    obtain ⟨Γ₂, h₂, h''⟩ := ih₂
    obtain ⟨Γ₁', h₁, hs₁⟩ := exists_discharge h₁
    obtain ⟨Γ₂', h₂, hs₂⟩ := exists_discharge h₂
    refine ⟨Γ₀ + (Γ₁' + Γ₂'), forall_mem_add h₀ (forall_mem_add h₁ h₂),
      h.cut_add (G3i.Derivable.orL_iff.2 ⟨h'.mono (hs₁.trans ?_), h''.mono (hs₂.trans ?_)⟩)⟩
    · exact Multiset.cons_subset_cons (subset_add_left ..)
    · exact Multiset.cons_subset_cons (subset_add_right ..)
  | impI _ ih =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    obtain ⟨Γ₁, h₁, hs⟩ := exists_discharge h₀
    exact ⟨Γ₁, h₁, G3i.Derivable.impR_iff.2 (h.mono hs)⟩
  | impE _ _ ih ih' =>
    obtain ⟨Γ₁, h₁, h⟩ := ih
    obtain ⟨Γ₂, h₂, h'⟩ := ih'
    exact ⟨Γ₁ + Γ₂, forall_mem_add h₁ h₂,
      (h.mono (subset_add_left ..)).mp (h'.mono (subset_add_right ..))⟩
  | raa h => exact h.elim

/-- What classical natural deduction derives from a set of premises, the sequent calculus derives
from finitely many of them. -/
theorem NaturalDeduction.exists_g3c {cl : Prop} {Γ : Set (Formula α)} {C : Formula α}
    (h : NaturalDeduction cl Γ C) :
    ∃ Γ₀ : Multiset (Formula α), (∀ B ∈ Γ₀, B ∈ Γ) ∧ G3c.Derivable Γ₀ {C} := by
  have mono {Γ Γ' Δ : Multiset (Formula α)} (h : G3c.Derivable Γ Δ) (hΓ : Γ ⊆ Γ') :
    G3c.Derivable Γ' Δ := h.mono hΓ fun _ => id
  have mono' {Γ Γ' : Multiset (Formula α)} {A B : Formula α} (h : G3c.Derivable Γ {A})
    (hΓ : Γ ⊆ Γ') : G3c.Derivable Γ' (A ::ₘ {B}) := h.mono hΓ (by simp)
  induction h with
  | @hyp _ A h => exact ⟨{A}, by simpa using h, .identity (A := A) (by simp) (by simp)⟩
  | botE _ ih =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    exact ⟨Γ₀, h₀, (mono' h fun _ => id).cut (.botL (by simp))⟩
  | andI _ _ ih ih' =>
    obtain ⟨Γ₁, h₁, h⟩ := ih
    obtain ⟨Γ₂, h₂, h'⟩ := ih'
    exact ⟨Γ₁ + Γ₂, forall_mem_add h₁ h₂, G3c.Derivable.andR_iff.2
      ⟨mono h (subset_add_left ..), mono h' (subset_add_right ..)⟩⟩
  | andE₁ _ ih => exact ih.imp fun _ h => ⟨h.1, (G3c.Derivable.andR_iff.1 h.2).1⟩
  | andE₂ _ ih => exact ih.imp fun _ h => ⟨h.1, (G3c.Derivable.andR_iff.1 h.2).2⟩
  | orI₁ _ ih =>
    exact ih.imp fun _ h => ⟨h.1, G3c.Derivable.orR_iff.2 (h.2.mono (fun _ => id) (by simp))⟩
  | orI₂ _ ih =>
    exact ih.imp fun _ h => ⟨h.1, G3c.Derivable.orR_iff.2 (h.2.mono (fun _ => id) (by simp))⟩
  | orE _ _ _ ih ih₁ ih₂ =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    obtain ⟨Γ₁, h₁, h'⟩ := ih₁
    obtain ⟨Γ₂, h₂, h''⟩ := ih₂
    obtain ⟨Γ₁', h₁, hs₁⟩ := exists_discharge h₁
    obtain ⟨Γ₂', h₂, hs₂⟩ := exists_discharge h₂
    refine ⟨Γ₀ + (Γ₁' + Γ₂'), forall_mem_add h₀ (forall_mem_add h₁ h₂),
      (mono' h (subset_add_left ..)).cut (G3c.Derivable.orL_iff.2
        ⟨mono h' (hs₁.trans ?_), mono h'' (hs₂.trans ?_)⟩)⟩ <;>
      refine Multiset.cons_subset_cons (.trans ?_ (subset_add_right ..))
    exacts [subset_add_left .., subset_add_right ..]
  | impI _ ih =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    obtain ⟨Γ₁, h₁, hs⟩ := exists_discharge h₀
    exact ⟨Γ₁, h₁, G3c.Derivable.impR_iff.2 (mono h hs)⟩
  | impE _ _ ih ih' =>
    obtain ⟨Γ₁, h₁, h⟩ := ih
    obtain ⟨Γ₂, h₂, h'⟩ := ih'
    exact ⟨Γ₁ + Γ₂, forall_mem_add h₁ h₂, (mono' h' (subset_add_right ..)).cut
      (G3c.Derivable.impR_iff.1 (mono h (subset_add_left ..)))⟩
  | raa _ _ ih =>
    obtain ⟨Γ₀, h₀, h⟩ := ih
    obtain ⟨Γ₁, h₁, hs⟩ := exists_discharge h₀
    refine ⟨Γ₁, h₁, G3c.Derivable.botR_iff.1 ?_⟩
    rw [← Multiset.cons_zero, Multiset.cons_swap]
    exact (G3c.Derivable.impL_iff.1 (mono h hs)).1

/-! ### From the sequent calculi to Hilbert systems -/

/-- The connectives that occur in a formula of `Γ` or in `C`, together with implication. -/
def connectivesOf (Γ : Set (Formula α)) (C : Formula α) : Set Connective :=
  insert .imp (C.connectives ∪ ⋃ A ∈ Γ, A.connectives)

/-- The translation of a cut-free intuitionistic derivation into a Hilbert system. If `K` contains
implication and the connectives of the end sequent, then the axioms for `K` are enough. -/
theorem G3i.Derivable.toHilbert {K : Set Connective} (hK : .imp ∈ K)
    {Γ₀ : Multiset (Formula α)} {C : Formula α} (h : G3i.Derivable Γ₀ C)
    (hΓK : ∀ A ∈ C ::ₘ Γ₀, A.connectives ⊆ K) {Γ : Set (Formula α)}
    (hΓ : ∀ A ∈ Γ₀, Hilbert (intAxioms K) Γ A) : Hilbert (intAxioms K) Γ C := by
  have himp : (intAxioms {.imp} : Set (Formula α)) ⊆ intAxioms K :=
    intAxioms_mono (Set.singleton_subset_iff.2 hK)
  obtain ⟨n, h⟩ := h
  induction h generalizing Γ with
  | ax h => exact hΓ _ h
  | botL h =>
    refine .mp (.ax ⟨.bot, ?_, .exFalso _⟩) (hΓ _ h)
    exact hΓK bot (Multiset.mem_cons_of_mem h) rfl
  | andL _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK hΓ ih
    refine ih ⟨hΓK.1, hΓK.2.1.2.1, hΓK.2.1.2.2, hΓK.2.2⟩ ⟨?_, ?_, hΓ.2⟩
    · exact .mp (.ax ⟨.and, hΓK.2.1.1, .andE₁ _ _⟩) hΓ.1
    · exact .mp (.ax ⟨.and, hΓK.2.1.1, .andE₂ _ _⟩) hΓ.1
  | andR _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK ih ih'
    exact .mp (.mp (.ax ⟨.and, hΓK.1.1, .andI _ _⟩) (ih ⟨hΓK.1.2.1, hΓK.2⟩ hΓ))
      (ih' ⟨hΓK.1.2.2, hΓK.2⟩ hΓ)
  | orL _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK hΓ ih ih'
    refine .mp (.mp (.mp (.ax ⟨.or, hΓK.2.1.1, .orE _ _ _⟩) (.deduction himp ?_))
      (.deduction himp ?_)) hΓ.1
    · exact ih ⟨hΓK.1, hΓK.2.1.2.1, hΓK.2.2⟩ ⟨.hyp (Set.mem_insert ..), fun A hA =>
        (hΓ.2 A hA).mono subset_rfl (Set.subset_insert ..)⟩
    · exact ih' ⟨hΓK.1, hΓK.2.1.2.2, hΓK.2.2⟩ ⟨.hyp (Set.mem_insert ..), fun A hA =>
        (hΓ.2 A hA).mono subset_rfl (Set.subset_insert ..)⟩
  | orR₁ _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK ih
    exact .mp (.ax ⟨.or, hΓK.1.1, .orI₁ _ _⟩) (ih ⟨hΓK.1.2.1, hΓK.2⟩ hΓ)
  | orR₂ _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK ih
    exact .mp (.ax ⟨.or, hΓK.1.1, .orI₂ _ _⟩) (ih ⟨hΓK.1.2.2, hΓK.2⟩ hΓ)
  | impL _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK hΓ ih ih'
    exact ih' ⟨hΓK.1, hΓK.2.1.2.2, hΓK.2.2⟩
      ⟨.mp hΓ.1 (ih ⟨hΓK.2.1.2.1, hΓK.2.1, hΓK.2.2⟩ hΓ), hΓ.2⟩
  | impR _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK ih
    exact .deduction himp (ih ⟨hΓK.1.2.2, hΓK.1.2.1, hΓK.2⟩ ⟨.hyp (Set.mem_insert ..), fun A hA =>
      (hΓ A hA).mono subset_rfl (Set.subset_insert ..)⟩)

/-- The translation of a cut-free classical derivation into a Hilbert system. A sequent `Γ₀ ⇒ Δ₀`
is read as: whatever follows from each formula of `Δ₀` follows from `Γ₀`. This reading needs no
connective besides implication. -/
theorem G3c.Derivable.toHilbert {K : Set Connective} (hK : .imp ∈ K)
    {Γ₀ Δ₀ : Multiset (Formula α)} (h : G3c.Derivable Γ₀ Δ₀)
    (hΓK : ∀ A ∈ Γ₀, A.connectives ⊆ K) (hΔK : ∀ A ∈ Δ₀, A.connectives ⊆ K)
    {Γ : Set (Formula α)} {C : Formula α} (hΓ : ∀ A ∈ Γ₀, Hilbert (classicalAxioms K) Γ A)
    (hΔ : ∀ A ∈ Δ₀, Hilbert (classicalAxioms K) Γ (A ⇒ C)) :
    Hilbert (classicalAxioms K) Γ C := by
  have himp : (intAxioms {.imp} : Set (Formula α)) ⊆ classicalAxioms K :=
    (intAxioms_mono (Set.singleton_subset_iff.2 hK)).trans Set.subset_union_left
  have ax {c : Connective} {A : Formula α} {Γ : Set (Formula α)} (hc : c ∈ K)
    (h : IntAxiom c A) : Hilbert (classicalAxioms K) Γ A := .ax (.inl ⟨c, hc, h⟩)
  -- Assume a formula, and keep what has been derived.
  have up {Γ : Set (Formula α)} {A B : Formula α} (h : Hilbert (classicalAxioms K) Γ B) :
    Hilbert (classicalAxioms K) (insert A Γ) B := h.mono subset_rfl (Set.subset_insert ..)
  have top {Γ : Set (Formula α)} {A : Formula α} :
    Hilbert (classicalAxioms K) (insert A Γ) A := .hyp (Set.mem_insert ..)
  obtain ⟨n, h⟩ := h
  induction h generalizing Γ with
  | ax h h' => exact .mp (hΔ _ h') (hΓ _ h)
  | botL h => exact .mp (ax (hΓK bot h rfl) (.exFalso _)) (hΓ _ h)
  | andL _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK hΓ ih
    exact ih ⟨hΓK.1.2.1, hΓK.1.2.2, hΓK.2⟩ hΔK
      ⟨.mp (ax hΓK.1.1 (.andE₁ _ _)) hΓ.1, .mp (ax hΓK.1.1 (.andE₂ _ _)) hΓ.1, hΓ.2⟩ hΔ
  | andR _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΔK hΔ ih ih'
    refine ih hΓK ⟨hΔK.1.2.1, hΔK.2⟩ hΓ ⟨.deduction himp ?_, hΔ.2⟩
    refine ih' hΓK ⟨hΔK.1.2.2, hΔK.2⟩ (fun A hA => up (hΓ A hA))
      ⟨.deduction himp ?_, fun A hA => up (hΔ.2 A hA)⟩
    exact .mp (up (up hΔ.1)) (.mp (.mp (ax hΔK.1.1 (.andI _ _)) (up top)) top)
  | orL _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK hΓ ih ih'
    refine .mp (.mp (.mp (ax hΓK.1.1 (.orE _ _ _)) (.deduction himp ?_))
      (.deduction himp ?_)) hΓ.1
    · exact ih ⟨hΓK.1.2.1, hΓK.2⟩ hΔK ⟨top, fun A hA => up (hΓ.2 A hA)⟩ fun A hA => up (hΔ A hA)
    · exact ih' ⟨hΓK.1.2.2, hΓK.2⟩ hΔK ⟨top, fun A hA => up (hΓ.2 A hA)⟩
        fun A hA => up (hΔ A hA)
  | orR _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΔK hΔ ih
    exact ih hΓK ⟨hΔK.1.2.1, hΔK.1.2.2, hΔK.2⟩ hΓ
      ⟨.deduction himp (.mp (up hΔ.1) (.mp (ax hΔK.1.1 (.orI₁ _ _)) top)),
        .deduction himp (.mp (up hΔ.1) (.mp (ax hΔK.1.1 (.orI₂ _ _)) top)), hΔ.2⟩
  | impL _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΓK hΓ ih ih'
    refine ih hΓK.2 ⟨hΓK.1.2.1, hΔK⟩ hΓ.2 ⟨.deduction himp ?_, hΔ⟩
    exact ih' ⟨hΓK.1.2.2, hΓK.2⟩ hΔK ⟨.mp (up hΓ.1) top, fun A hA => up (hΓ.2 A hA)⟩
      fun A hA => up (hΔ A hA)
  | @impR _ _ _ A B _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, connectives, Set.insert_subset_iff,
      Set.union_subset_iff] at hΔK hΔ ih
    -- By Peirce's law we may assume `C ⇒ B`. Then `A ⇒ B` follows.
    refine .mp (.ax (.inr ⟨C, B, rfl⟩)) (.deduction himp ?_)
    refine .mp (up hΔ.1) (.deduction himp (.mp (up top) ?_))
    refine ih ⟨hΔK.1.2.1, hΓK⟩ ⟨hΔK.1.2.2, hΔK.2⟩ ⟨top, fun A hA => up (up (hΓ A hA))⟩
      ⟨.deduction himp (.mp (up (up (up hΔ.1))) (.deduction himp (up top))),
        fun A hA => up (up (hΔ.2 A hA))⟩

/-! ### The equivalences -/

section Equivalence

variable {Γ : Set (Formula α)} {Γ₀ : Multiset (Formula α)} {C : Formula α}

/-- What is derivable in the intuitionistic Hilbert system has a natural deduction. -/
theorem Hilbert.toNaturalDeduction_int {K : Set Connective} {cl : Prop}
    (h : Hilbert (intAxioms K) Γ C) : NaturalDeduction cl Γ C :=
  h.toNaturalDeduction fun _ ⟨_, _, h⟩ => .of_intAxiom h

/-- What is derivable in the classical Hilbert system has a classical natural deduction. -/
theorem Hilbert.toNaturalDeduction_classical {K : Set Connective}
    (h : Hilbert (classicalAxioms K) Γ C) : NaturalDeduction True Γ C := by
  refine h.toNaturalDeduction ?_
  rintro _ (⟨_, _, h⟩ | ⟨A, B, rfl⟩)
  exacts [.of_intAxiom h, .peirce trivial A B]

/-- Intuitionistic natural deduction and the Hilbert system derive the same. Of the axioms only
those for implication and for the connectives in `Γ` and `C` are needed. -/
theorem naturalDeduction_iff_hilbert :
    NaturalDeduction False Γ C ↔ Hilbert (intAxioms (connectivesOf Γ C)) Γ C := by
  refine ⟨fun h => ?_, Hilbert.toNaturalDeduction_int⟩
  obtain ⟨Γ₀, h₀, h⟩ := h.exists_g3i
  refine h.toHilbert (Set.mem_insert ..) (fun A hA => ?_) fun A hA => .hyp (h₀ A hA)
  refine .trans ?_ (Set.subset_insert ..)
  rcases Multiset.mem_cons.1 hA with rfl | hA
  exacts [Set.subset_union_left, fun c hc => .inr (Set.mem_iUnion₂.2 ⟨A, h₀ A hA, hc⟩)]

/-- Classical natural deduction and the Hilbert system with Peirce's law derive the same. Of the
other axioms only those for implication and for the connectives in `Γ` and `C` are needed. -/
theorem naturalDeduction_iff_hilbert_classical :
    NaturalDeduction True Γ C ↔ Hilbert (classicalAxioms (connectivesOf Γ C)) Γ C := by
  refine ⟨fun h => ?_, Hilbert.toNaturalDeduction_classical⟩
  obtain ⟨Γ₀, h₀, h⟩ := h.exists_g3c
  have himp : (intAxioms {.imp} : Set (Formula α)) ⊆ classicalAxioms (connectivesOf Γ C) :=
    (intAxioms_mono (Set.singleton_subset_iff.2 (Set.mem_insert ..))).trans Set.subset_union_left
  refine h.toHilbert (Set.mem_insert ..) (fun A hA => ?_) ?_ (fun A hA => .hyp (h₀ A hA)) ?_
  · exact fun c hc => .inr (.inr (Set.mem_iUnion₂.2 ⟨A, h₀ A hA, hc⟩))
  · simpa using Set.subset_union_left.trans (Set.subset_insert ..)
  · simp only [Multiset.mem_singleton, forall_eq]
    exact Hilbert.deduction himp (.hyp (Set.mem_insert ..))

/-- **Separation theorem** (Horn) for intuitionistic logic. If `C` is derivable from `Γ` with the
intuitionistic axioms for some connectives, then it is derivable with those for implication and for
the connectives that occur in `Γ` or in `C`. -/
theorem hilbert_separation {K : Set Connective} (h : Hilbert (intAxioms K) Γ C) :
    Hilbert (intAxioms (connectivesOf Γ C)) Γ C :=
  naturalDeduction_iff_hilbert.1 h.toNaturalDeduction_int

/-- **Separation theorem** for classical logic. If `C` is derivable from `Γ` with the classical
axioms for some connectives, then it is derivable with Peirce's law and the axioms for implication
and for the connectives that occur in `Γ` or in `C`. -/
theorem hilbert_classical_separation {K : Set Connective}
    (h : Hilbert (classicalAxioms K) Γ C) :
    Hilbert (classicalAxioms (connectivesOf Γ C)) Γ C :=
  naturalDeduction_iff_hilbert_classical.1 h.toNaturalDeduction_classical

/-- The cut-free sequent calculus `G3i` and intuitionistic natural deduction derive the same. -/
theorem naturalDeduction_iff_g3i :
    NaturalDeduction False {A | A ∈ Γ₀} C ↔ G3i.Derivable Γ₀ C := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨Γ₁, h₁, h⟩ := h.exists_g3i
    exact h.mono h₁
  · exact (h.toHilbert (Set.mem_univ _) (fun _ _ => Set.subset_univ _)
      fun _ hA => .hyp hA).toNaturalDeduction_int

/-- The cut-free sequent calculus `G3c` and classical natural deduction derive the same. -/
theorem naturalDeduction_iff_g3c :
    NaturalDeduction True {A | A ∈ Γ₀} C ↔ G3c.Derivable Γ₀ {C} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨Γ₁, h₁, h⟩ := h.exists_g3c
    exact h.mono h₁ fun _ => id
  · have himp : (intAxioms {.imp} : Set (Formula α)) ⊆ classicalAxioms Set.univ :=
      (intAxioms_mono (Set.subset_univ _)).trans Set.subset_union_left
    refine (h.toHilbert (Set.mem_univ _) (fun _ _ => Set.subset_univ _)
      (fun _ _ => Set.subset_univ _) (fun _ hA => .hyp hA) ?_).toNaturalDeduction_classical
    simpa using Hilbert.deduction himp (.hyp (Set.mem_insert ..))

/-- The cut-free sequent calculus `G3i` and the intuitionistic Hilbert system derive the same. -/
theorem hilbert_iff_g3i :
    Hilbert (intAxioms Set.univ) {A | A ∈ Γ₀} C ↔ G3i.Derivable Γ₀ C :=
  ⟨fun h => naturalDeduction_iff_g3i.1 h.toNaturalDeduction_int, fun h =>
    h.toHilbert (Set.mem_univ _) (fun _ _ => Set.subset_univ _) fun _ hA => .hyp hA⟩

/-- The cut-free sequent calculus `G3c` and the classical Hilbert system derive the same. -/
theorem hilbert_iff_g3c :
    Hilbert (classicalAxioms Set.univ) {A | A ∈ Γ₀} C ↔ G3c.Derivable Γ₀ {C} :=
  ⟨fun h => naturalDeduction_iff_g3c.1 h.toNaturalDeduction_classical, fun h =>
    (naturalDeduction_iff_hilbert_classical.1 (naturalDeduction_iff_g3c.2 h)).mono
      (Set.union_subset_union_left _ (intAxioms_mono (Set.subset_univ _))) subset_rfl⟩

end Equivalence

end ProofTheory
