/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ProofTheory.Intuitionistic

/-!
# Derivation trees and the subformula property

`G3c n Γ Δ` and `G3i n Γ C` say that there is a derivation. Here the derivations themselves are
objects: trees with the end sequent in their type.

* `G3c.Tree`, `G3i.Tree`: derivation trees, with their `height` and the set `sequents` of all
  sequents that occur in them.
* `G3c.iff_exists_tree`, `G3i.iff_exists_tree`: `n` bounds the height of a derivation in the sense
  of `G3c` or `G3i` iff there is a tree of height at most `n`.
* `G3c.Tree.subformula_property`, `G3i.Tree.subformula_property`: every formula in a derivation is a
  subformula of a formula in the end sequent.

## References

* S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001
-/

@[expose] public section

namespace ProofTheory

open Formula

universe u

variable {α : Type u}

/-- `B` is a subformula of a formula in `S`. -/
def OccursIn (B : Formula α) (S : Multiset (Formula α)) : Prop :=
  ∃ C ∈ S, B.Subformula C

/-- If `B` occurs in `S`, and all formulas of `S` occur in `T`, then `B` occurs in `T`. -/
theorem OccursIn.trans {B : Formula α} {S T : Multiset (Formula α)} (h : OccursIn B S)
    (hS : ∀ C ∈ S, OccursIn C T) : OccursIn B T := by
  obtain ⟨C, hC, hBC⟩ := h
  obtain ⟨D, hD, hCD⟩ := hS C hC
  exact ⟨D, hD, hBC.trans hCD⟩

theorem OccursIn.of_mem {B : Formula α} {S : Multiset (Formula α)} (h : B ∈ S) : OccursIn B S :=
  ⟨B, h, .refl B⟩

theorem occursIn_cons {B C : Formula α} {S : Multiset (Formula α)} :
    OccursIn B (C ::ₘ S) ↔ B.Subformula C ∨ OccursIn B S := by
  simp [OccursIn]

theorem occursIn_add {B : Formula α} {S T : Multiset (Formula α)} :
    OccursIn B (S + T) ↔ OccursIn B S ∨ OccursIn B T := by
  simp [OccursIn, or_and_right, exists_or]

namespace G3c

/-- Derivation trees of the classical calculus. `Tree Γ Δ` is the type of the trees with the end
sequent `Γ ⇒ Δ`. The rules are those of `G3c`. -/
inductive Tree : Multiset (Formula α) → Multiset (Formula α) → Type u
  /-- the axiom for an atom on both sides -/
  | ax {Γ Δ : Multiset (Formula α)} {p : α} : atom p ∈ Γ → atom p ∈ Δ → Tree Γ Δ
  /-- the axiom for falsity on the left -/
  | botL {Γ Δ : Multiset (Formula α)} : bot ∈ Γ → Tree Γ Δ
  /-- conjunction on the left -/
  | andL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Tree (A ::ₘ B ::ₘ Γ) Δ → Tree ((A ⋏ B) ::ₘ Γ) Δ
  /-- conjunction on the right -/
  | andR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Tree Γ (A ::ₘ Δ) → Tree Γ (B ::ₘ Δ) → Tree Γ ((A ⋏ B) ::ₘ Δ)
  /-- disjunction on the left -/
  | orL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Tree (A ::ₘ Γ) Δ → Tree (B ::ₘ Γ) Δ → Tree ((A ⋎ B) ::ₘ Γ) Δ
  /-- disjunction on the right -/
  | orR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Tree Γ (A ::ₘ B ::ₘ Δ) → Tree Γ ((A ⋎ B) ::ₘ Δ)
  /-- implication on the left -/
  | impL {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Tree Γ (A ::ₘ Δ) → Tree (B ::ₘ Γ) Δ → Tree ((A ⇒ B) ::ₘ Γ) Δ
  /-- implication on the right -/
  | impR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Tree (A ::ₘ Γ) (B ::ₘ Δ) → Tree Γ ((A ⇒ B) ::ₘ Δ)

namespace Tree

/-- The height of a derivation tree. Axioms have height `0`. -/
def height : {Γ Δ : Multiset (Formula α)} → Tree Γ Δ → ℕ
  | _, _, ax _ _ | _, _, botL _ => 0
  | _, _, andL t | _, _, orR t | _, _, impR t => t.height + 1
  | _, _, andR t s | _, _, orL t s | _, _, impL t s => max t.height s.height + 1

/-- The sequents that occur in a derivation tree, the end sequent included. -/
def sequents : {Γ Δ : Multiset (Formula α)} → Tree Γ Δ →
    Set (Multiset (Formula α) × Multiset (Formula α))
  | Γ, Δ, ax _ _ | Γ, Δ, botL _ => {(Γ, Δ)}
  | _, Δ, andL (Γ := Γ) (A := A) (B := B) t => insert ((A ⋏ B) ::ₘ Γ, Δ) t.sequents
  | Γ, _, orR (Δ := Δ) (A := A) (B := B) t => insert (Γ, (A ⋎ B) ::ₘ Δ) t.sequents
  | Γ, _, impR (Δ := Δ) (A := A) (B := B) t => insert (Γ, (A ⇒ B) ::ₘ Δ) t.sequents
  | Γ, _, andR (Δ := Δ) (A := A) (B := B) t s =>
    insert (Γ, (A ⋏ B) ::ₘ Δ) (t.sequents ∪ s.sequents)
  | _, Δ, orL (Γ := Γ) (A := A) (B := B) t s =>
    insert ((A ⋎ B) ::ₘ Γ, Δ) (t.sequents ∪ s.sequents)
  | _, Δ, impL (Γ := Γ) (A := A) (B := B) t s =>
    insert ((A ⇒ B) ::ₘ Γ, Δ) (t.sequents ∪ s.sequents)

/-- **Subformula property** of the classical calculus. Every formula of every sequent in a
derivation of `Γ ⇒ Δ` is a subformula of a formula in `Γ` or `Δ`. -/
theorem subformula_property {Γ Δ : Multiset (Formula α)} (t : Tree Γ Δ)
    {s : Multiset (Formula α) × Multiset (Formula α)} (hs : s ∈ t.sequents)
    {B : Formula α} (hB : B ∈ s.1 + s.2) : OccursIn B (Γ + Δ) := by
  induction t with
  | ax | botL => cases hs; exact .of_mem hB
  | andL _ ih | orR _ ih | impR _ ih =>
    rcases hs with rfl | hs
    · exact .of_mem hB
    · exact (ih hs).trans (by simp +contextual [or_imp, occursIn_cons, occursIn_add,
        Subformula, Subformula.refl, OccursIn.of_mem])
  | andR _ _ ih ih' | orL _ _ ih ih' | impL _ _ ih ih' =>
    rcases hs with rfl | hs | hs
    · exact .of_mem hB
    · exact (ih hs).trans (by simp +contextual [or_imp, occursIn_cons, occursIn_add,
        Subformula, Subformula.refl, OccursIn.of_mem])
    · exact (ih' hs).trans (by simp +contextual [or_imp, occursIn_cons, occursIn_add,
        Subformula, Subformula.refl, OccursIn.of_mem])

end Tree

/-- `n` bounds the height of a derivation of `Γ ⇒ Δ` iff there is a derivation tree of height at
most `n`. -/
theorem iff_exists_tree {n : ℕ} {Γ Δ : Multiset (Formula α)} :
    G3c n Γ Δ ↔ ∃ t : Tree Γ Δ, t.height ≤ n := by
  constructor
  · intro h
    induction h with
    | ax h h' => exact ⟨.ax h h', Nat.zero_le _⟩
    | botL h => exact ⟨.botL h, Nat.zero_le _⟩
    | andL _ ih => exact ih.elim fun t ht => ⟨.andL t, Nat.succ_le_succ ht⟩
    | orR _ ih => exact ih.elim fun t ht => ⟨.orR t, Nat.succ_le_succ ht⟩
    | impR _ ih => exact ih.elim fun t ht => ⟨.impR t, Nat.succ_le_succ ht⟩
    | andR _ _ ih ih' =>
      exact ih.elim fun t ht => ih'.elim fun s hs =>
        ⟨.andR t s, Nat.succ_le_succ (max_le ht hs)⟩
    | orL _ _ ih ih' =>
      exact ih.elim fun t ht => ih'.elim fun s hs => ⟨.orL t s, Nat.succ_le_succ (max_le ht hs)⟩
    | impL _ _ ih ih' =>
      exact ih.elim fun t ht => ih'.elim fun s hs =>
        ⟨.impL t s, Nat.succ_le_succ (max_le ht hs)⟩
  · rintro ⟨t, ht⟩
    refine G3c.of_le ?_ ht
    clear ht
    induction t with
    | ax h h' => exact .ax h h'
    | botL h => exact .botL h
    | andL _ ih => exact .andL ih
    | orR _ ih => exact .orR ih
    | impR _ ih => exact .impR ih
    | andR _ _ ih ih' => exact .andR (ih.of_le (le_max_left ..)) (ih'.of_le (le_max_right ..))
    | orL _ _ ih ih' => exact .orL (ih.of_le (le_max_left ..)) (ih'.of_le (le_max_right ..))
    | impL _ _ ih ih' => exact .impL (ih.of_le (le_max_left ..)) (ih'.of_le (le_max_right ..))

/-- A sequent is derivable in the classical calculus iff it has a derivation tree. -/
theorem derivable_iff_nonempty_tree {Γ Δ : Multiset (Formula α)} :
    Derivable Γ Δ ↔ Nonempty (Tree Γ Δ) :=
  ⟨fun ⟨_, h⟩ => (iff_exists_tree.1 h).nonempty, fun ⟨t⟩ => ⟨_, iff_exists_tree.2 ⟨t, le_rfl⟩⟩⟩

end G3c

namespace G3i

/-- Derivation trees of the intuitionistic calculus. `Tree Γ C` is the type of the trees with the
end sequent `Γ ⇒ C`. The rules are those of `G3i`. -/
inductive Tree : Multiset (Formula α) → Formula α → Type u
  /-- the axiom for an atom on both sides -/
  | ax {Γ : Multiset (Formula α)} {p : α} : atom p ∈ Γ → Tree Γ (atom p)
  /-- the axiom for falsity on the left -/
  | botL {Γ : Multiset (Formula α)} {C : Formula α} : bot ∈ Γ → Tree Γ C
  /-- conjunction on the left -/
  | andL {Γ : Multiset (Formula α)} {A B C : Formula α} :
      Tree (A ::ₘ B ::ₘ Γ) C → Tree ((A ⋏ B) ::ₘ Γ) C
  /-- conjunction on the right -/
  | andR {Γ : Multiset (Formula α)} {A B : Formula α} : Tree Γ A → Tree Γ B → Tree Γ (A ⋏ B)
  /-- disjunction on the left -/
  | orL {Γ : Multiset (Formula α)} {A B C : Formula α} :
      Tree (A ::ₘ Γ) C → Tree (B ::ₘ Γ) C → Tree ((A ⋎ B) ::ₘ Γ) C
  /-- disjunction on the right, from the left part -/
  | orR₁ {Γ : Multiset (Formula α)} {A B : Formula α} : Tree Γ A → Tree Γ (A ⋎ B)
  /-- disjunction on the right, from the right part -/
  | orR₂ {Γ : Multiset (Formula α)} {A B : Formula α} : Tree Γ B → Tree Γ (A ⋎ B)
  /-- implication on the left -/
  | impL {Γ : Multiset (Formula α)} {A B C : Formula α} :
      Tree ((A ⇒ B) ::ₘ Γ) A → Tree (B ::ₘ Γ) C → Tree ((A ⇒ B) ::ₘ Γ) C
  /-- implication on the right -/
  | impR {Γ : Multiset (Formula α)} {A B : Formula α} : Tree (A ::ₘ Γ) B → Tree Γ (A ⇒ B)

namespace Tree

/-- The height of a derivation tree. Axioms have height `0`. -/
def height : {Γ : Multiset (Formula α)} → {C : Formula α} → Tree Γ C → ℕ
  | _, _, ax _ | _, _, botL _ => 0
  | _, _, andL t | _, _, orR₁ t | _, _, orR₂ t | _, _, impR t => t.height + 1
  | _, _, andR t s | _, _, orL t s | _, _, impL t s => max t.height s.height + 1

/-- The sequents that occur in a derivation tree, the end sequent included. -/
def sequents : {Γ : Multiset (Formula α)} → {C : Formula α} → Tree Γ C →
    Set (Multiset (Formula α) × Formula α)
  | Γ, _, ax (p := p) _ => {(Γ, atom p)}
  | Γ, C, botL _ => {(Γ, C)}
  | _, C, andL (Γ := Γ) (A := A) (B := B) t => insert ((A ⋏ B) ::ₘ Γ, C) t.sequents
  | Γ, _, orR₁ (A := A) (B := B) t => insert (Γ, A ⋎ B) t.sequents
  | Γ, _, orR₂ (A := A) (B := B) t => insert (Γ, A ⋎ B) t.sequents
  | Γ, _, impR (A := A) (B := B) t => insert (Γ, A ⇒ B) t.sequents
  | Γ, _, andR (A := A) (B := B) t s => insert (Γ, A ⋏ B) (t.sequents ∪ s.sequents)
  | _, C, orL (Γ := Γ) (A := A) (B := B) t s =>
    insert ((A ⋎ B) ::ₘ Γ, C) (t.sequents ∪ s.sequents)
  | _, C, impL (Γ := Γ) (A := A) (B := B) t s =>
    insert ((A ⇒ B) ::ₘ Γ, C) (t.sequents ∪ s.sequents)

/-- **Subformula property** of the intuitionistic calculus. Every formula of every sequent in a
derivation of `Γ ⇒ C` is a subformula of `C` or of a formula in `Γ`. -/
theorem subformula_property {Γ : Multiset (Formula α)} {C : Formula α} (t : Tree Γ C)
    {s : Multiset (Formula α) × Formula α} (hs : s ∈ t.sequents)
    {B : Formula α} (hB : B ∈ s.2 ::ₘ s.1) : OccursIn B (C ::ₘ Γ) := by
  induction t with
  | ax | botL => cases hs; exact .of_mem hB
  | andL _ ih | orR₁ _ ih | orR₂ _ ih | impR _ ih =>
    rcases hs with rfl | hs
    · exact .of_mem hB
    · exact (ih hs).trans (by simp +contextual [or_imp, occursIn_cons, Subformula,
        Subformula.refl, OccursIn.of_mem])
  | andR _ _ ih ih' | orL _ _ ih ih' | impL _ _ ih ih' =>
    rcases hs with rfl | hs | hs
    · exact .of_mem hB
    · exact (ih hs).trans (by simp +contextual [or_imp, occursIn_cons, Subformula,
        Subformula.refl, OccursIn.of_mem])
    · exact (ih' hs).trans (by simp +contextual [or_imp, occursIn_cons, Subformula,
        Subformula.refl, OccursIn.of_mem])

end Tree

/-- `n` bounds the height of a derivation of `Γ ⇒ C` iff there is a derivation tree of height at
most `n`. -/
theorem iff_exists_tree {n : ℕ} {Γ : Multiset (Formula α)} {C : Formula α} :
    G3i n Γ C ↔ ∃ t : Tree Γ C, t.height ≤ n := by
  constructor
  · intro h
    induction h with
    | ax h => exact ⟨.ax h, Nat.zero_le _⟩
    | botL h => exact ⟨.botL h, Nat.zero_le _⟩
    | andL _ ih => exact ih.elim fun t ht => ⟨.andL t, Nat.succ_le_succ ht⟩
    | orR₁ _ ih => exact ih.elim fun t ht => ⟨.orR₁ t, Nat.succ_le_succ ht⟩
    | orR₂ _ ih => exact ih.elim fun t ht => ⟨.orR₂ t, Nat.succ_le_succ ht⟩
    | impR _ ih => exact ih.elim fun t ht => ⟨.impR t, Nat.succ_le_succ ht⟩
    | andR _ _ ih ih' =>
      exact ih.elim fun t ht => ih'.elim fun s hs =>
        ⟨.andR t s, Nat.succ_le_succ (max_le ht hs)⟩
    | orL _ _ ih ih' =>
      exact ih.elim fun t ht => ih'.elim fun s hs => ⟨.orL t s, Nat.succ_le_succ (max_le ht hs)⟩
    | impL _ _ ih ih' =>
      exact ih.elim fun t ht => ih'.elim fun s hs =>
        ⟨.impL t s, Nat.succ_le_succ (max_le ht hs)⟩
  · rintro ⟨t, ht⟩
    refine G3i.of_le ?_ ht
    clear ht
    induction t with
    | ax h => exact .ax h
    | botL h => exact .botL h
    | andL _ ih => exact .andL ih
    | orR₁ _ ih => exact .orR₁ ih
    | orR₂ _ ih => exact .orR₂ ih
    | impR _ ih => exact .impR ih
    | andR _ _ ih ih' => exact .andR (ih.of_le (le_max_left ..)) (ih'.of_le (le_max_right ..))
    | orL _ _ ih ih' => exact .orL (ih.of_le (le_max_left ..)) (ih'.of_le (le_max_right ..))
    | impL _ _ ih ih' => exact .impL (ih.of_le (le_max_left ..)) (ih'.of_le (le_max_right ..))

/-- A sequent is derivable in the intuitionistic calculus iff it has a derivation tree. -/
theorem derivable_iff_nonempty_tree {Γ : Multiset (Formula α)} {C : Formula α} :
    Derivable Γ C ↔ Nonempty (Tree Γ C) :=
  ⟨fun ⟨_, h⟩ => (iff_exists_tree.1 h).nonempty, fun ⟨t⟩ => ⟨_, iff_exists_tree.2 ⟨t, le_rfl⟩⟩⟩

end G3i

end ProofTheory
