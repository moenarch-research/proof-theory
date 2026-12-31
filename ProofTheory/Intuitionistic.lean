/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ProofTheory.Classical

/-!
# The intuitionistic sequent calculus G3i

The sequents are `Γ ⇒ C` with a multiset of formulas on the left and exactly one formula on the
right. As in `G3c` there are no structural rules. It is the calculus `G3ip` of Negri and von Plato,
the propositional part of `G3i` of Troelstra and Schwichtenberg. The rule for an implication on the
left repeats the implication in its first premise. Without the repetition contraction would not be
admissible.

* `G3i n Γ C`: the sequent `Γ ⇒ C` has a derivation of height at most `n`.
* `G3i.Derivable Γ C`: it has a derivation.
* `G3i.andL_inv` and so on: the rules that are invertible, with the same height.
* `G3i.mono`: weakening and contraction are admissible, with the same height.
* `G3i.Derivable.cut`: cut is admissible, proved by a transformation of derivations.
* `G3i.Derivable.disjunction_property`: a derivable disjunction has a derivable part, by a look at
  the last rule of a cut-free derivation. The same holds with premises that are Harrop formulas.
* `G3i.Derivable.toG3c`: what is derivable intuitionistically is derivable classically.

## References

* S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd edition, Cambridge University
  Press, 2000
-/

@[expose] public section

namespace ProofTheory

open Formula

universe u v

variable {α : Type u} {β : Type v}

/-- `G3i n Γ C`: there is a cut-free derivation of the sequent `Γ ⇒ C` of height at most `n` in the
intuitionistic calculus. Axioms have height `0`, and every other rule adds `1`. -/
inductive G3i : ℕ → Multiset (Formula α) → Formula α → Prop
  /-- the axiom `p, Γ ⇒ p` for an atom `p` -/
  | ax {n : ℕ} {Γ : Multiset (Formula α)} {p : α} : atom p ∈ Γ → G3i n Γ (atom p)
  /-- the axiom `⊥, Γ ⇒ C` -/
  | botL {n : ℕ} {Γ : Multiset (Formula α)} {C : Formula α} : bot ∈ Γ → G3i n Γ C
  /-- from `A, B, Γ ⇒ C` to `A ⋏ B, Γ ⇒ C` -/
  | andL {n : ℕ} {Γ : Multiset (Formula α)} {A B C : Formula α} :
      G3i n (A ::ₘ B ::ₘ Γ) C → G3i (n + 1) ((A ⋏ B) ::ₘ Γ) C
  /-- from `Γ ⇒ A` and `Γ ⇒ B` to `Γ ⇒ A ⋏ B` -/
  | andR {n : ℕ} {Γ : Multiset (Formula α)} {A B : Formula α} :
      G3i n Γ A → G3i n Γ B → G3i (n + 1) Γ (A ⋏ B)
  /-- from `A, Γ ⇒ C` and `B, Γ ⇒ C` to `A ⋎ B, Γ ⇒ C` -/
  | orL {n : ℕ} {Γ : Multiset (Formula α)} {A B C : Formula α} :
      G3i n (A ::ₘ Γ) C → G3i n (B ::ₘ Γ) C → G3i (n + 1) ((A ⋎ B) ::ₘ Γ) C
  /-- from `Γ ⇒ A` to `Γ ⇒ A ⋎ B` -/
  | orR₁ {n : ℕ} {Γ : Multiset (Formula α)} {A B : Formula α} :
      G3i n Γ A → G3i (n + 1) Γ (A ⋎ B)
  /-- from `Γ ⇒ B` to `Γ ⇒ A ⋎ B` -/
  | orR₂ {n : ℕ} {Γ : Multiset (Formula α)} {A B : Formula α} :
      G3i n Γ B → G3i (n + 1) Γ (A ⋎ B)
  /-- from `A ⇒ B, Γ ⇒ A` and `B, Γ ⇒ C` to `A ⇒ B, Γ ⇒ C` -/
  | impL {n : ℕ} {Γ : Multiset (Formula α)} {A B C : Formula α} :
      G3i n ((A ⇒ B) ::ₘ Γ) A → G3i n (B ::ₘ Γ) C → G3i (n + 1) ((A ⇒ B) ::ₘ Γ) C
  /-- from `A, Γ ⇒ B` to `Γ ⇒ A ⇒ B` -/
  | impR {n : ℕ} {Γ : Multiset (Formula α)} {A B : Formula α} :
      G3i n (A ::ₘ Γ) B → G3i (n + 1) Γ (A ⇒ B)

namespace G3i

variable {n m : ℕ} {Γ Γ' : Multiset (Formula α)} {A B C : Formula α} {p : α}

/-- A bound on the height can be raised. -/
theorem of_le (h : G3i n Γ C) (hnm : n ≤ m) : G3i m Γ C := by
  induction h generalizing m with
  | ax h => exact ax h
  | botL h => exact botL h
  | andL _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact andL (ih (by omega))
  | orR₁ _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact orR₁ (ih (by omega))
  | orR₂ _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact orR₂ (ih (by omega))
  | impR _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact impR (ih (by omega))
  | andR _ _ ih ih' =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact andR (ih (by omega)) (ih' (by omega))
  | orL _ _ ih ih' =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact orL (ih (by omega)) (ih' (by omega))
  | impL _ _ ih ih' =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact impL (ih (by omega)) (ih' (by omega))

/-! ### Inversion -/

/-- The common part of the inversion lemmas for the left side: the compound formula `X` can be
replaced by `P`, if this is so where `X` is principal. -/
private theorem replaceL {X : Formula α} {P : Multiset (Formula α)}
    (hatom : ∀ p, X ≠ atom p) (hbot : X ≠ bot)
    (hand : ∀ {A B C n Γ}, X = A ⋏ B → G3i n (A ::ₘ B ::ₘ Γ) C → G3i n (P + Γ) C)
    (hor : ∀ {A B C n Γ}, X = A ⋎ B → G3i n (A ::ₘ Γ) C → G3i n (B ::ₘ Γ) C → G3i n (P + Γ) C)
    (himp : ∀ {A B C n Γ}, X = (A ⇒ B) → G3i n (B ::ₘ Γ) C → G3i n (P + Γ) C)
    (h : G3i n (X ::ₘ Γ) C) : G3i n (P + Γ) C := by
  generalize hS : X ::ₘ Γ = S at h
  induction h generalizing Γ with
  | ax h =>
    subst hS
    refine ax (Multiset.mem_add.2 (.inr ?_))
    exact (Multiset.mem_cons.1 h).resolve_left fun e => hatom _ e.symm
  | botL h =>
    subst hS
    exact botL (Multiset.mem_add.2 (.inr ((Multiset.mem_cons.1 h).resolve_left (Ne.symm hbot))))
  | @andL n Γ' A B C h ih =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (hand e h).of_le n.le_succ
    · rw [Multiset.add_cons]
      have := ih (Γ := A ::ₘ B ::ₘ cs) (by rw [Multiset.cons_swap X, Multiset.cons_swap X])
      rw [Multiset.add_cons, Multiset.add_cons] at this
      exact andL this
  | @orL n Γ' A B C h h' ih ih' =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (hor e h h').of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Γ := A ::ₘ cs) (Multiset.cons_swap ..)
      have h₂ := ih' (Γ := B ::ₘ cs) (Multiset.cons_swap ..)
      rw [Multiset.add_cons] at h₁ h₂
      exact orL h₁ h₂
  | @impL n Γ' A B C h h' ih ih' =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (himp e h').of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Γ := (A ⇒ B) ::ₘ cs) (Multiset.cons_swap ..)
      have h₂ := ih' (Γ := B ::ₘ cs) (Multiset.cons_swap ..)
      rw [Multiset.add_cons] at h₁ h₂
      exact impL h₁ h₂
  | andR _ _ ih ih' => exact andR (ih hS) (ih' hS)
  | orR₁ _ ih => exact orR₁ (ih hS)
  | orR₂ _ ih => exact orR₂ (ih hS)
  | @impR n Γ' A B _ ih =>
    have h₁ := ih (Γ := A ::ₘ Γ) (by rw [Multiset.cons_swap, hS])
    rw [Multiset.add_cons] at h₁
    exact impR h₁

/-- The rule for a conjunction on the left is invertible, with the same height. -/
theorem andL_inv (h : G3i n ((A ⋏ B) ::ₘ Γ) C) : G3i n (A ::ₘ B ::ₘ Γ) C := by
  simpa using replaceL (P := {A, B}) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h; simpa using h) (by simp) (by simp) h

/-- The rule for a disjunction on the left is invertible: the first premise. -/
theorem orL_inv₁ (h : G3i n ((A ⋎ B) ::ₘ Γ) C) : G3i n (A ::ₘ Γ) C := by
  simpa using replaceL (P := {A}) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h _; simpa using h) (by simp) h

/-- The rule for a disjunction on the left is invertible: the second premise. -/
theorem orL_inv₂ (h : G3i n ((A ⋎ B) ::ₘ Γ) C) : G3i n (B ::ₘ Γ) C := by
  simpa using replaceL (P := {B}) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ _ h; simpa using h) (by simp) h

/-- The rule for an implication on the left is invertible in its second premise. In the first
premise it is not. -/
theorem impL_inv₂ (h : G3i n ((A ⇒ B) ::ₘ Γ) C) : G3i n (B ::ₘ Γ) C := by
  simpa using replaceL (P := {B}) (by simp) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h; simpa using h) h

/-- The rule for a conjunction on the right is invertible, with the same height. -/
theorem andR_inv (h : G3i n Γ (A ⋏ B)) : G3i n Γ A ∧ G3i n Γ B := by
  generalize hC : A ⋏ B = C at h
  induction h with
  | ax => cases hC
  | botL h => exact ⟨botL h, botL h⟩
  | andL _ ih => exact ⟨andL (ih hC).1, andL (ih hC).2⟩
  | orL _ _ ih ih' => exact ⟨orL (ih hC).1 (ih' hC).1, orL (ih hC).2 (ih' hC).2⟩
  | impL h _ _ ih' => exact ⟨impL h (ih' hC).1, impL h (ih' hC).2⟩
  | andR h h' => cases hC; exact ⟨h.of_le (Nat.le_succ _), h'.of_le (Nat.le_succ _)⟩
  | orR₁ | orR₂ | impR => cases hC

/-! ### Weakening and contraction -/

/-- **Weakening and contraction are admissible with the same height.** The left side can be replaced
by any multiset that contains the same formulas and possibly more. -/
theorem mono (h : G3i n Γ C) (hΓ : Γ ⊆ Γ') : G3i n Γ' C := by
  induction n generalizing Γ C Γ' with
  | zero =>
    cases h with
    | ax h => exact ax (hΓ h)
    | botL h => exact botL (hΓ h)
  | succ n ih =>
    cases h with
    | ax h => exact ax (hΓ h)
    | botL h => exact botL (hΓ h)
    | @andL _ _ A B _ h =>
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem (hΓ (Multiset.mem_cons_self ..))
      have hΓ := (Multiset.cons_subset.1 hΓ).2
      refine andL (ih (andL_inv (ih (Γ' := (A ⋏ B) ::ₘ A ::ₘ B ::ₘ Γ') h ?_)) ?_) <;>
        intro C hC <;> have := @hΓ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @orL _ _ A B _ h h' =>
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem (hΓ (Multiset.mem_cons_self ..))
      have hΓ := (Multiset.cons_subset.1 hΓ).2
      refine orL (ih (orL_inv₁ (ih (Γ' := (A ⋎ B) ::ₘ A ::ₘ Γ') h ?_)) ?_)
        (ih (orL_inv₂ (ih (Γ' := (A ⋎ B) ::ₘ B ::ₘ Γ') h' ?_)) ?_) <;>
        intro C hC <;> have := @hΓ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @impL _ _ A B _ h h' =>
      have hΓ₀ := hΓ
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem (hΓ (Multiset.mem_cons_self ..))
      have hΓ := (Multiset.cons_subset.1 hΓ).2
      refine impL (ih h hΓ₀) (ih (impL_inv₂ (ih (Γ' := (A ⇒ B) ::ₘ B ::ₘ Γ') h' ?_)) ?_) <;>
        intro C hC <;> have := @hΓ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | andR h h' => exact andR (ih h hΓ) (ih h' hΓ)
    | orR₁ h => exact orR₁ (ih h hΓ)
    | orR₂ h => exact orR₂ (ih h hΓ)
    | impR h => exact impR (ih h (Multiset.cons_subset_cons hΓ))

/-- Weakening, with the same height. -/
theorem weaken (A : Formula α) (h : G3i n Γ C) : G3i n (A ::ₘ Γ) C :=
  h.mono (Multiset.subset_cons ..)

/-- Contraction, with the same height. -/
theorem contract (h : G3i n (A ::ₘ A ::ₘ Γ) C) : G3i n (A ::ₘ Γ) C :=
  h.mono (by simp)

/-- The rule for an implication on the right is invertible, with the same height. -/
theorem impR_inv (h : G3i n Γ (A ⇒ B)) : G3i n (A ::ₘ Γ) B := by
  generalize hC : (A ⇒ B) = C at h
  induction h with
  | ax => cases hC
  | botL h => exact botL (Multiset.mem_cons_of_mem h)
  | andL _ ih =>
    rw [Multiset.cons_swap]
    refine andL ?_
    rw [Multiset.cons_swap _ A, Multiset.cons_swap _ A]
    exact ih hC
  | orL _ _ ih ih' =>
    rw [Multiset.cons_swap]
    refine orL ?_ ?_ <;> rw [Multiset.cons_swap]
    exacts [ih hC, ih' hC]
  | impL h _ _ ih' =>
    rw [Multiset.cons_swap]
    refine impL ?_ ?_ <;> rw [Multiset.cons_swap]
    exacts [h.weaken A, ih' hC]
  | impR h => cases hC; exact h.of_le (Nat.le_succ _)
  | andR | orR₁ | orR₂ => cases hC

/-! ### Derivability and cut -/

/-- The sequent `Γ ⇒ C` is derivable in the intuitionistic calculus without cut. -/
def Derivable (Γ : Multiset (Formula α)) (C : Formula α) : Prop :=
  ∃ n, G3i n Γ C

namespace Derivable

/-- Weakening and contraction: a derivable sequent stays derivable if formulas are added on the
left, and the number of copies does not matter. -/
theorem mono (h : Derivable Γ C) (hΓ : Γ ⊆ Γ') : Derivable Γ' C :=
  h.imp fun _ h => h.mono hΓ

theorem weaken (A : Formula α) (h : Derivable Γ C) : Derivable (A ::ₘ Γ) C :=
  h.mono (Multiset.subset_cons ..)

theorem botL (h : bot ∈ Γ) : Derivable Γ C := ⟨0, .botL h⟩

/-- The left rule for conjunction can be inverted. -/
theorem andL_iff : Derivable ((A ⋏ B) ::ₘ Γ) C ↔ Derivable (A ::ₘ B ::ₘ Γ) C :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.andL_inv⟩, fun ⟨n, h⟩ => ⟨n + 1, h.andL⟩⟩

/-- The left rule for disjunction can be inverted. -/
theorem orL_iff :
    Derivable ((A ⋎ B) ::ₘ Γ) C ↔ Derivable (A ::ₘ Γ) C ∧ Derivable (B ::ₘ Γ) C :=
  ⟨fun ⟨n, h⟩ => ⟨⟨n, h.orL_inv₁⟩, n, h.orL_inv₂⟩, fun ⟨⟨n, h⟩, m, h'⟩ =>
    ⟨_, .orL (h.of_le (n.le_max_left m)) (h'.of_le (n.le_max_right m))⟩⟩

theorem impL (h : Derivable ((A ⇒ B) ::ₘ Γ) A) (h' : Derivable (B ::ₘ Γ) C) :
    Derivable ((A ⇒ B) ::ₘ Γ) C :=
  let ⟨n, h⟩ := h
  let ⟨m, h'⟩ := h'
  ⟨_, .impL (h.of_le (n.le_max_left m)) (h'.of_le (n.le_max_right m))⟩

theorem impL_inv₂ (h : Derivable ((A ⇒ B) ::ₘ Γ) C) : Derivable (B ::ₘ Γ) C :=
  h.imp fun _ => G3i.impL_inv₂

/-- The right rule for conjunction can be inverted. -/
theorem andR_iff : Derivable Γ (A ⋏ B) ↔ Derivable Γ A ∧ Derivable Γ B :=
  ⟨fun ⟨n, h⟩ => ⟨⟨n, h.andR_inv.1⟩, n, h.andR_inv.2⟩, fun ⟨⟨n, h⟩, m, h'⟩ =>
    ⟨_, .andR (h.of_le (n.le_max_left m)) (h'.of_le (n.le_max_right m))⟩⟩

theorem orR₁ (h : Derivable Γ A) : Derivable Γ (A ⋎ B) :=
  let ⟨n, h⟩ := h; ⟨n + 1, h.orR₁⟩

theorem orR₂ (h : Derivable Γ B) : Derivable Γ (A ⋎ B) :=
  let ⟨n, h⟩ := h; ⟨n + 1, h.orR₂⟩

/-- The right rule for implication can be inverted. -/
theorem impR_iff : Derivable Γ (A ⇒ B) ↔ Derivable (A ::ₘ Γ) B :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.impR_inv⟩, fun ⟨n, h⟩ => ⟨n + 1, h.impR⟩⟩

/-- The axiom `A, Γ ⇒ A` for an arbitrary formula `A`. -/
theorem identity (h : A ∈ Γ) : Derivable Γ A := by
  induction A generalizing Γ with
  | atom => exact ⟨0, .ax h⟩
  | bot => exact botL h
  | and A B ihA ihB =>
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem h
    exact andL_iff.2 (andR_iff.2 ⟨ihA (by simp), ihB (by simp)⟩)
  | or A B ihA ihB =>
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem h
    exact orL_iff.2 ⟨orR₁ (ihA (by simp)), orR₂ (ihB (by simp))⟩
  | imp A B ihA ihB =>
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem h
    rw [impR_iff, Multiset.cons_swap]
    exact impL (ihA (by simp)) (ihB (by simp))

/-- The premises of the rules that introduce `A` on the right are derivable. -/
private def Introduced (Γ : Multiset (Formula α)) : Formula α → Prop
  | atom _ | bot => False
  | A ⋏ B => Derivable Γ A ∧ Derivable Γ B
  | A ⋎ B => Derivable Γ A ∨ Derivable Γ B
  | A ⇒ B => Derivable (A ::ₘ Γ) B

/-- The first part of the proof of cut admissibility. The cut is moved up in the left derivation,
until the cut formula is introduced there. -/
private theorem cut_of_introduced
    (H : ∀ {Γ C}, Introduced Γ A → Derivable (A ::ₘ Γ) C → Derivable Γ C)
    (h : G3i n Γ A) (h' : Derivable (A ::ₘ Γ) C) : Derivable Γ C := by
  generalize hD : A = D at h
  induction h with
  | ax h => subst hD; exact h'.mono (Multiset.cons_subset.2 ⟨h, fun _ => id⟩)
  | botL h => exact botL h
  | andL _ ih =>
    rw [Multiset.cons_swap, andL_iff] at h'
    refine andL_iff.2 (ih ?_ hD)
    rwa [Multiset.cons_swap A, Multiset.cons_swap A]
  | orL _ _ ih ih' =>
    rw [Multiset.cons_swap, orL_iff] at h'
    refine orL_iff.2 ⟨ih ?_ hD, ih' ?_ hD⟩ <;> rw [Multiset.cons_swap]
    exacts [h'.1, h'.2]
  | impL h _ _ ih' =>
    refine impL ⟨_, h⟩ (ih' ?_ hD)
    rw [Multiset.cons_swap] at h' ⊢
    exact h'.impL_inv₂
  | andR h₁ h₂ => subst hD; exact H ⟨⟨_, h₁⟩, _, h₂⟩ h'
  | orR₁ h => subst hD; exact H (Or.inl ⟨_, h⟩) h'
  | orR₂ h => subst hD; exact H (Or.inr ⟨_, h⟩) h'
  | impR h => subst hD; exact H ⟨_, h⟩ h'

/-- The second part for an implication. The cut is moved up in the right derivation. -/
private theorem cut_imp (ihA : ∀ {Γ C}, Derivable Γ A → Derivable (A ::ₘ Γ) C → Derivable Γ C)
    (ihB : ∀ {Γ C}, Derivable Γ B → Derivable (B ::ₘ Γ) C → Derivable Γ C)
    (h : Derivable (A ::ₘ Γ) B) (h' : G3i n ((A ⇒ B) ::ₘ Γ) C) : Derivable Γ C := by
  generalize hS : (A ⇒ B) ::ₘ Γ = S at h'
  induction h' generalizing Γ with
  | ax h => subst hS; exact ⟨0, .ax ((Multiset.mem_cons.1 h).resolve_left (by simp))⟩
  | botL h => subst hS; exact botL ((Multiset.mem_cons.1 h).resolve_left (by simp))
  | @andL _ _ D E _ _ ih =>
    obtain ⟨⟨⟩, -⟩ | ⟨-, cs, rfl, rfl⟩ := Multiset.cons_eq_cons.1 hS
    refine andL_iff.2 (ih ?_ ?_)
    · rw [Multiset.cons_swap, andL_iff] at h
      rwa [Multiset.cons_swap A, Multiset.cons_swap A]
    · rw [Multiset.cons_swap _ D, Multiset.cons_swap _ E]
  | orL _ _ ih ih' =>
    obtain ⟨⟨⟩, -⟩ | ⟨-, cs, rfl, rfl⟩ := Multiset.cons_eq_cons.1 hS
    rw [Multiset.cons_swap, orL_iff] at h
    refine orL_iff.2 ⟨ih ?_ (Multiset.cons_swap ..), ih' ?_ (Multiset.cons_swap ..)⟩ <;>
      rw [Multiset.cons_swap]
    exacts [h.1, h.2]
  | andR _ _ ih ih' => exact andR_iff.2 ⟨ih h hS, ih' h hS⟩
  | orR₁ _ ih => exact orR₁ (ih h hS)
  | orR₂ _ ih => exact orR₂ (ih h hS)
  | impR _ ih =>
    refine impR_iff.2 (ih ?_ (by rw [Multiset.cons_swap, hS]))
    rw [Multiset.cons_swap]
    exact h.weaken _
  | @impL _ _ D E _ _ h₂ ih ih' =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨⟨⟩, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact ihB (ihA (ih h rfl) h) ⟨_, h₂⟩
    · refine impL (ih h (Multiset.cons_swap ..)) (ih' ?_ (Multiset.cons_swap ..))
      rw [Multiset.cons_swap] at h ⊢
      exact h.impL_inv₂

/-- **Cut is admissible in G3i.** If `Γ ⇒ A` and `A, Γ ⇒ C` are derivable without cut, then so is
`Γ ⇒ C`. -/
theorem cut (h : Derivable Γ A) (h' : Derivable (A ::ₘ Γ) C) : Derivable Γ C := by
  induction A generalizing Γ C with
  | atom | bot => exact cut_of_introduced (by simp [Introduced]) h.choose_spec h'
  | and A B ihA ihB =>
    refine cut_of_introduced (fun h h' => ?_) h.choose_spec h'
    exact ihB h.2 (ihA (h.1.weaken B) (andL_iff.1 h'))
  | or A B ihA ihB =>
    refine cut_of_introduced (fun h h' => ?_) h.choose_spec h'
    have h' := orL_iff.1 h'
    exact h.elim (ihA · h'.1) (ihB · h'.2)
  | imp A B ihA ihB =>
    refine cut_of_introduced (fun h h' => ?_) h.choose_spec h'
    exact cut_imp ihA ihB h h'.choose_spec

/-- Cut with separate contexts: from `Γ ⇒ A` and `A, Γ' ⇒ C` to `Γ, Γ' ⇒ C`. -/
theorem cut_add (h : Derivable Γ A) (h' : Derivable (A ::ₘ Γ') C) : Derivable (Γ + Γ') C := by
  refine cut (A := A) (h.mono ?_) (h'.mono ?_) <;> intro B hB <;>
    simp only [Multiset.mem_cons, Multiset.mem_add] at * <;> tauto

/-- From derivations of `A ⇒ B` and `A` one gets a derivation of `B`. -/
theorem mp (h : Derivable Γ (A ⇒ B)) (h' : Derivable Γ A) : Derivable Γ B :=
  h'.cut (impR_iff.1 h)

/-- Derivability is closed under substitution of formulas for atoms. -/
theorem subst (h : Derivable Γ C) (σ : α → Formula β) :
    Derivable (Γ.map (Formula.subst σ)) (C.subst σ) := by
  obtain ⟨n, h⟩ := h
  induction h with
  | ax h => exact identity (Multiset.mem_map_of_mem (Formula.subst σ) h)
  | botL h => exact botL (Multiset.mem_map_of_mem (Formula.subst σ) h)
  | andL _ ih => simpa [Formula.subst, andL_iff] using ih
  | andR _ _ ih ih' => exact andR_iff.2 ⟨ih, ih'⟩
  | orL _ _ ih ih' =>
    simp only [Multiset.map_cons, Formula.subst, orL_iff] at *
    exact ⟨ih, ih'⟩
  | orR₁ _ ih => exact orR₁ ih
  | orR₂ _ ih => exact orR₂ ih
  | impL _ _ ih ih' =>
    simp only [Multiset.map_cons, Formula.subst] at *
    exact impL ih ih'
  | impR _ ih => exact impR_iff.2 (by simpa using ih)

/-- What is derivable in the intuitionistic calculus is derivable in the classical one. -/
theorem toG3c (h : Derivable Γ C) : G3c.Derivable Γ {C} := by
  obtain ⟨n, h⟩ := h
  induction h with
  | ax h => exact ⟨0, .ax h (by simp)⟩
  | botL h => exact .botL h
  | andL _ ih => exact G3c.Derivable.andL_iff.2 ih
  | andR _ _ ih ih' => exact G3c.Derivable.andR_iff.2 ⟨ih, ih'⟩
  | orL _ _ ih ih' => exact G3c.Derivable.orL_iff.2 ⟨ih, ih'⟩
  | orR₁ _ ih => exact G3c.Derivable.orR_iff.2 (ih.mono (fun _ => id) (by simp))
  | orR₂ _ ih => exact G3c.Derivable.orR_iff.2 (ih.mono (fun _ => id) (by simp))
  | impL _ _ ih ih' =>
    -- The first premise can be inverted: from `A ⇒ B, Γ ⇒ A` to `Γ ⇒ A, A`.
    refine G3c.Derivable.impL_iff.2 ⟨?_, ih'⟩
    exact (G3c.Derivable.impL_iff.1 ih).1.mono (fun _ => id) (by simp)
  | impR _ ih => exact G3c.Derivable.impR_iff.2 ih

/-- **Consistency.** Falsity is not derivable from nothing. -/
theorem not_bot : ¬ Derivable (0 : Multiset (Formula α)) bot := fun h =>
  G3c.Derivable.not_empty (G3c.Derivable.botR_iff.1 h.toG3c)

end Derivable

/-! ### The disjunction property -/

/-- Harrop formulas: a disjunction occurs in them only to the left of an implication. -/
def _root_.ProofTheory.Formula.IsHarrop : Formula α → Prop
  | atom _ | bot => True
  | A ⋏ B => A.IsHarrop ∧ B.IsHarrop
  | _ ⋎ _ => False
  | _ ⇒ B => B.IsHarrop

/-- **The disjunction property** under Harrop premises: if all formulas in `Γ` are Harrop formulas
and `Γ ⇒ A ⋎ B` is derivable, then `Γ ⇒ A` or `Γ ⇒ B` is derivable. -/
theorem Derivable.or_of_isHarrop (hΓ : ∀ D ∈ Γ, D.IsHarrop) (h : Derivable Γ (A ⋎ B)) :
    Derivable Γ A ∨ Derivable Γ B := by
  obtain ⟨n, h⟩ := h
  generalize hC : A ⋎ B = C at h
  induction h with
  | ax | andR | impR => cases hC
  | botL h => exact .inl (.botL h)
  | andL _ ih =>
    simp only [Derivable.andL_iff]
    refine ih ?_ hC
    simpa [Formula.IsHarrop, and_assoc] using hΓ
  | orL => exact (hΓ _ (Multiset.mem_cons_self ..)).elim
  | impL h _ _ ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, Formula.IsHarrop] at hΓ
    exact (ih' (by simpa using hΓ) hC).imp (.impL ⟨_, h⟩) (.impL ⟨_, h⟩)
  | orR₁ h => cases hC; exact .inl ⟨_, h⟩
  | orR₂ h => cases hC; exact .inr ⟨_, h⟩

/-- **The disjunction property** of intuitionistic logic. -/
theorem Derivable.disjunction_property :
    Derivable 0 (A ⋎ B) ↔ Derivable 0 A ∨ Derivable 0 B :=
  ⟨or_of_isHarrop (by simp), fun h => h.elim orR₁ orR₂⟩

end G3i

end ProofTheory
