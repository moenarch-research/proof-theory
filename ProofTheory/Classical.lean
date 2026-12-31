/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.ZeroCons
public import ProofTheory.Formula

/-!
# The classical sequent calculus G3c

The sequents are `Γ ⇒ Δ` with multisets of formulas on both sides. The calculus has no structural
rules: no weakening, no contraction and no cut. It is the propositional calculus `G3cp` of Negri
and von Plato, which is the propositional part of `G3c` of Troelstra and Schwichtenberg.

* `G3c n Γ Δ`: the sequent `Γ ⇒ Δ` has a derivation of height at most `n`.
* `G3c.Derivable Γ Δ`: it has a derivation.
* `G3c.andL_inv`, `G3c.impL_inv₁` and so on: every rule is invertible, with the same height.
* `G3c.mono`: weakening and contraction are admissible, with the same height.
* `G3c.Derivable.cut`: cut is admissible.

The proof of cut admissibility is syntactic. It transforms derivations and mentions no valuations.
It goes by induction on the cut formula. A compound cut formula is replaced by its parts, because
all rules are invertible. For an atom the cut is moved up in the left derivation.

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

/-- `G3c n Γ Δ`: there is a cut-free derivation of the sequent `Γ ⇒ Δ` of height at most `n` in the
classical calculus. Axioms have height `0`, and every other rule adds `1`. -/
inductive G3c : ℕ → Multiset (Formula α) → Multiset (Formula α) → Prop
  /-- the axiom `p, Γ ⇒ Δ, p` for an atom `p` -/
  | ax {n : ℕ} {Γ Δ : Multiset (Formula α)} {p : α} : atom p ∈ Γ → atom p ∈ Δ → G3c n Γ Δ
  /-- the axiom `⊥, Γ ⇒ Δ` -/
  | botL {n : ℕ} {Γ Δ : Multiset (Formula α)} : bot ∈ Γ → G3c n Γ Δ
  /-- from `A, B, Γ ⇒ Δ` to `A ⋏ B, Γ ⇒ Δ` -/
  | andL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      G3c n (A ::ₘ B ::ₘ Γ) Δ → G3c (n + 1) ((A ⋏ B) ::ₘ Γ) Δ
  /-- from `Γ ⇒ Δ, A` and `Γ ⇒ Δ, B` to `Γ ⇒ Δ, A ⋏ B` -/
  | andR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      G3c n Γ (A ::ₘ Δ) → G3c n Γ (B ::ₘ Δ) → G3c (n + 1) Γ ((A ⋏ B) ::ₘ Δ)
  /-- from `A, Γ ⇒ Δ` and `B, Γ ⇒ Δ` to `A ⋎ B, Γ ⇒ Δ` -/
  | orL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      G3c n (A ::ₘ Γ) Δ → G3c n (B ::ₘ Γ) Δ → G3c (n + 1) ((A ⋎ B) ::ₘ Γ) Δ
  /-- from `Γ ⇒ Δ, A, B` to `Γ ⇒ Δ, A ⋎ B` -/
  | orR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      G3c n Γ (A ::ₘ B ::ₘ Δ) → G3c (n + 1) Γ ((A ⋎ B) ::ₘ Δ)
  /-- from `Γ ⇒ Δ, A` and `B, Γ ⇒ Δ` to `A ⇒ B, Γ ⇒ Δ` -/
  | impL {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      G3c n Γ (A ::ₘ Δ) → G3c n (B ::ₘ Γ) Δ → G3c (n + 1) ((A ⇒ B) ::ₘ Γ) Δ
  /-- from `A, Γ ⇒ Δ, B` to `Γ ⇒ Δ, A ⇒ B` -/
  | impR {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      G3c n (A ::ₘ Γ) (B ::ₘ Δ) → G3c (n + 1) Γ ((A ⇒ B) ::ₘ Δ)

namespace G3c

variable {n m : ℕ} {Γ Γ' Δ Δ' : Multiset (Formula α)} {A B : Formula α} {p : α}

/-- A bound on the height can be raised. -/
theorem of_le (h : G3c n Γ Δ) (hnm : n ≤ m) : G3c m Γ Δ := by
  induction h generalizing m with
  | ax h h' => exact ax h h'
  | botL h => exact botL h
  | andL _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact andL (ih (by omega))
  | orR _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact orR (ih (by omega))
  | impR _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact impR (ih (by omega))
  | andR _ _ ih ih' =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact andR (ih (by omega)) (ih' (by omega))
  | orL _ _ ih ih' =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact orL (ih (by omega)) (ih' (by omega))
  | impL _ _ ih ih' =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hnm; exact impL (ih (by omega)) (ih' (by omega))

/-! ### Inversion -/

/-- The common part of the inversion lemmas for the left side. The compound formula `X` on the left
can be replaced by `P` on the left and `Q` on the right, if this is so where `X` is principal. -/
private theorem replaceL {X : Formula α} {P Q : Multiset (Formula α)}
    (hatom : ∀ p, X ≠ atom p) (hbot : X ≠ bot)
    (hand : ∀ {A B n Γ Δ}, X = A ⋏ B → G3c n (A ::ₘ B ::ₘ Γ) Δ → G3c n (P + Γ) (Q + Δ))
    (hor : ∀ {A B n Γ Δ}, X = A ⋎ B → G3c n (A ::ₘ Γ) Δ → G3c n (B ::ₘ Γ) Δ →
      G3c n (P + Γ) (Q + Δ))
    (himp : ∀ {A B n Γ Δ}, X = (A ⇒ B) → G3c n Γ (A ::ₘ Δ) → G3c n (B ::ₘ Γ) Δ →
      G3c n (P + Γ) (Q + Δ))
    (h : G3c n (X ::ₘ Γ) Δ) : G3c n (P + Γ) (Q + Δ) := by
  generalize hS : X ::ₘ Γ = S at h
  induction h generalizing Γ with
  | ax h h' =>
    subst hS
    refine ax (Multiset.mem_add.2 (.inr ?_)) (Multiset.mem_add.2 (.inr h'))
    exact (Multiset.mem_cons.1 h).resolve_left fun e => hatom _ e.symm
  | botL h =>
    subst hS
    exact botL (Multiset.mem_add.2 (.inr ((Multiset.mem_cons.1 h).resolve_left (Ne.symm hbot))))
  | @andL n Γ' Δ A B h ih =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (hand e h).of_le n.le_succ
    · rw [Multiset.add_cons]
      have := ih (Γ := A ::ₘ B ::ₘ cs) (by rw [Multiset.cons_swap X, Multiset.cons_swap X])
      rw [Multiset.add_cons, Multiset.add_cons] at this
      exact andL this
  | @orL n Γ' Δ A B h h' ih ih' =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (hor e h h').of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Γ := A ::ₘ cs) (Multiset.cons_swap ..)
      have h₂ := ih' (Γ := B ::ₘ cs) (Multiset.cons_swap ..)
      rw [Multiset.add_cons] at h₁ h₂
      exact orL h₁ h₂
  | @impL n Γ' Δ A B h h' ih ih' =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (himp e h h').of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Γ := cs) rfl
      have h₂ := ih' (Γ := B ::ₘ cs) (Multiset.cons_swap ..)
      rw [Multiset.add_cons] at h₁ h₂
      exact impL h₁ h₂
  | andR _ _ ih ih' =>
    have h₁ := ih hS
    have h₂ := ih' hS
    rw [Multiset.add_cons] at h₁ h₂ ⊢
    exact andR h₁ h₂
  | orR _ ih =>
    have h₁ := ih hS
    rw [Multiset.add_cons, Multiset.add_cons] at h₁
    rw [Multiset.add_cons]
    exact orR h₁
  | @impR n Γ' Δ A B _ ih =>
    have h₁ := ih (Γ := A ::ₘ Γ) (by rw [Multiset.cons_swap, hS])
    rw [Multiset.add_cons, Multiset.add_cons] at h₁
    rw [Multiset.add_cons]
    exact impR h₁

/-- The common part of the inversion lemmas for the right side. -/
private theorem replaceR {X : Formula α} {P Q : Multiset (Formula α)}
    (hatom : ∀ p, X ≠ atom p)
    (hand : ∀ {A B n Γ Δ}, X = A ⋏ B → G3c n Γ (A ::ₘ Δ) → G3c n Γ (B ::ₘ Δ) →
      G3c n (P + Γ) (Q + Δ))
    (hor : ∀ {A B n Γ Δ}, X = A ⋎ B → G3c n Γ (A ::ₘ B ::ₘ Δ) → G3c n (P + Γ) (Q + Δ))
    (himp : ∀ {A B n Γ Δ}, X = (A ⇒ B) → G3c n (A ::ₘ Γ) (B ::ₘ Δ) → G3c n (P + Γ) (Q + Δ))
    (h : G3c n Γ (X ::ₘ Δ)) : G3c n (P + Γ) (Q + Δ) := by
  generalize hS : X ::ₘ Δ = S at h
  induction h generalizing Δ with
  | ax h h' =>
    subst hS
    refine ax (Multiset.mem_add.2 (.inr h)) (Multiset.mem_add.2 (.inr ?_))
    exact (Multiset.mem_cons.1 h').resolve_left fun e => hatom _ e.symm
  | botL h => exact botL (Multiset.mem_add.2 (.inr h))
  | andL _ ih =>
    have h₁ := ih hS
    rw [Multiset.add_cons, Multiset.add_cons] at h₁
    rw [Multiset.add_cons]
    exact andL h₁
  | orL _ _ ih ih' =>
    have h₁ := ih hS
    have h₂ := ih' hS
    rw [Multiset.add_cons] at h₁ h₂ ⊢
    exact orL h₁ h₂
  | @impL n Γ Δ' A B _ _ ih ih' =>
    have h₁ := ih (Δ := A ::ₘ Δ) (by rw [Multiset.cons_swap, hS])
    have h₂ := ih' hS
    rw [Multiset.add_cons] at h₁ h₂ ⊢
    exact impL h₁ h₂
  | @andR n Γ Δ' A B h h' ih ih' =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (hand e h h').of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Δ := A ::ₘ cs) (Multiset.cons_swap ..)
      have h₂ := ih' (Δ := B ::ₘ cs) (Multiset.cons_swap ..)
      rw [Multiset.add_cons] at h₁ h₂
      exact andR h₁ h₂
  | @orR n Γ Δ' A B h ih =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (hor e h).of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Δ := A ::ₘ B ::ₘ cs) (by rw [Multiset.cons_swap X, Multiset.cons_swap X])
      rw [Multiset.add_cons, Multiset.add_cons] at h₁
      exact orR h₁
  | @impR n Γ Δ' A B h ih =>
    rcases Multiset.cons_eq_cons.1 hS with ⟨e, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact (himp e h).of_le n.le_succ
    · rw [Multiset.add_cons]
      have h₁ := ih (Δ := B ::ₘ cs) (Multiset.cons_swap ..)
      rw [Multiset.add_cons, Multiset.add_cons] at h₁
      exact impR h₁

/-- The rule for a conjunction on the left is invertible, with the same height. -/
theorem andL_inv (h : G3c n ((A ⋏ B) ::ₘ Γ) Δ) : G3c n (A ::ₘ B ::ₘ Γ) Δ := by
  simpa using replaceL (P := {A, B}) (Q := 0) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h; simpa using h) (by simp) (by simp) h

/-- The rule for a disjunction on the left is invertible: the first premise. -/
theorem orL_inv₁ (h : G3c n ((A ⋎ B) ::ₘ Γ) Δ) : G3c n (A ::ₘ Γ) Δ := by
  simpa using replaceL (P := {A}) (Q := 0) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h _; simpa using h) (by simp) h

/-- The rule for a disjunction on the left is invertible: the second premise. -/
theorem orL_inv₂ (h : G3c n ((A ⋎ B) ::ₘ Γ) Δ) : G3c n (B ::ₘ Γ) Δ := by
  simpa using replaceL (P := {B}) (Q := 0) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ _ h; simpa using h) (by simp) h

/-- The rule for an implication on the left is invertible: the first premise. -/
theorem impL_inv₁ (h : G3c n ((A ⇒ B) ::ₘ Γ) Δ) : G3c n Γ (A ::ₘ Δ) := by
  simpa using replaceL (P := 0) (Q := {A}) (by simp) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h _; simpa using h) h

/-- The rule for an implication on the left is invertible: the second premise. -/
theorem impL_inv₂ (h : G3c n ((A ⇒ B) ::ₘ Γ) Δ) : G3c n (B ::ₘ Γ) Δ := by
  simpa using replaceL (P := {B}) (Q := 0) (by simp) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ _ h; simpa using h) h

/-- The rule for a conjunction on the right is invertible: the first premise. -/
theorem andR_inv₁ (h : G3c n Γ ((A ⋏ B) ::ₘ Δ)) : G3c n Γ (A ::ₘ Δ) := by
  simpa using replaceR (P := 0) (Q := {A}) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h _; simpa using h) (by simp) (by simp) h

/-- The rule for a conjunction on the right is invertible: the second premise. -/
theorem andR_inv₂ (h : G3c n Γ ((A ⋏ B) ::ₘ Δ)) : G3c n Γ (B ::ₘ Δ) := by
  simpa using replaceR (P := 0) (Q := {B}) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ _ h; simpa using h) (by simp) (by simp) h

/-- The rule for a disjunction on the right is invertible. -/
theorem orR_inv (h : G3c n Γ ((A ⋎ B) ::ₘ Δ)) : G3c n Γ (A ::ₘ B ::ₘ Δ) := by
  simpa using replaceR (P := 0) (Q := {A, B}) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h; simpa using h) (by simp) h

/-- The rule for an implication on the right is invertible. -/
theorem impR_inv (h : G3c n Γ ((A ⇒ B) ::ₘ Δ)) : G3c n (A ::ₘ Γ) (B ::ₘ Δ) := by
  simpa using replaceR (P := {A}) (Q := {B}) (by simp) (by simp) (by simp)
    (by rintro _ _ _ _ _ ⟨⟩ h; simpa using h) h

/-- Falsity on the right can be left out, with the same height. -/
theorem botR_inv (h : G3c n Γ (bot ::ₘ Δ)) : G3c n Γ Δ := by
  simpa using replaceR (P := 0) (Q := 0) (by simp) (by simp) (by simp) (by simp) h

/-! ### Weakening and contraction -/

/-- **Weakening and contraction are admissible with the same height.** What counts is only which
formulas occur on a side, not how often: `Γ` and `Δ` can be replaced by multisets that contain
the same formulas and possibly more. -/
theorem mono (h : G3c n Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : G3c n Γ' Δ' := by
  induction n generalizing Γ Δ Γ' Δ' with
  | zero =>
    cases h with
    | ax h h' => exact ax (hΓ h) (hΔ h')
    | botL h => exact botL (hΓ h)
  | succ n ih =>
    cases h with
    | ax h h' => exact ax (hΓ h) (hΔ h')
    | botL h => exact botL (hΓ h)
    | @andL _ _ _ A B h =>
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem (hΓ (Multiset.mem_cons_self ..))
      have hΓ := (Multiset.cons_subset.1 hΓ).2
      refine andL (ih (andL_inv (ih (Γ' := (A ⋏ B) ::ₘ A ::ₘ B ::ₘ Γ') h ?_ hΔ)) ?_
          (fun _ => id)) <;>
        intro C hC <;> have := @hΓ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @orL _ _ _ A B h h' =>
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem (hΓ (Multiset.mem_cons_self ..))
      have hΓ := (Multiset.cons_subset.1 hΓ).2
      refine orL (ih (orL_inv₁ (ih (Γ' := (A ⋎ B) ::ₘ A ::ₘ Γ') h ?_ hΔ)) ?_ (fun _ => id))
        (ih (orL_inv₂ (ih (Γ' := (A ⋎ B) ::ₘ B ::ₘ Γ') h' ?_ hΔ)) ?_ (fun _ => id)) <;>
        intro C hC <;> have := @hΓ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @impL _ _ _ A B h h' =>
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem (hΓ (Multiset.mem_cons_self ..))
      have hΓ := (Multiset.cons_subset.1 hΓ).2
      refine impL (ih (impL_inv₁ (ih h hΓ (Multiset.cons_subset_cons hΔ))) (fun _ => id) ?_)
        (ih (impL_inv₂ (ih (Γ' := (A ⇒ B) ::ₘ B ::ₘ Γ') h' ?_ hΔ)) ?_ (fun _ => id)) <;>
        intro C hC <;> have := @hΓ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @andR _ _ _ A B h h' =>
      obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem (hΔ (Multiset.mem_cons_self ..))
      have hΔ := (Multiset.cons_subset.1 hΔ).2
      refine andR (ih (andR_inv₁ (ih (Δ' := (A ⋏ B) ::ₘ A ::ₘ Δ') h hΓ ?_)) (fun _ => id) ?_)
        (ih (andR_inv₂ (ih (Δ' := (A ⋏ B) ::ₘ B ::ₘ Δ') h' hΓ ?_)) (fun _ => id) ?_) <;>
        intro C hC <;> have := @hΔ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @orR _ _ _ A B h =>
      obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem (hΔ (Multiset.mem_cons_self ..))
      have hΔ := (Multiset.cons_subset.1 hΔ).2
      refine orR (ih (orR_inv (ih (Δ' := (A ⋎ B) ::ₘ A ::ₘ B ::ₘ Δ') h hΓ ?_)) (fun _ => id) ?_) <;>
        intro C hC <;> have := @hΔ C <;> simp only [Multiset.mem_cons] at * <;> tauto
    | @impR _ _ _ A B h =>
      obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem (hΔ (Multiset.mem_cons_self ..))
      have hΔ := (Multiset.cons_subset.1 hΔ).2
      refine impR (ih (impR_inv (ih (Δ' := (A ⇒ B) ::ₘ B ::ₘ Δ') h
        (Multiset.cons_subset_cons hΓ) ?_)) ?_ ?_) <;>
        intro C hC <;> have := @hΔ C <;> simp only [Multiset.mem_cons] at * <;> tauto

/-- Weakening on the left, with the same height. -/
theorem weakenL (A : Formula α) (h : G3c n Γ Δ) : G3c n (A ::ₘ Γ) Δ :=
  h.mono (Multiset.subset_cons ..) fun _ => id

/-- Weakening on the right, with the same height. -/
theorem weakenR (A : Formula α) (h : G3c n Γ Δ) : G3c n Γ (A ::ₘ Δ) :=
  h.mono (fun _ => id) (Multiset.subset_cons ..)

/-- Contraction on the left, with the same height. -/
theorem contractL (h : G3c n (A ::ₘ A ::ₘ Γ) Δ) : G3c n (A ::ₘ Γ) Δ :=
  h.mono (by simp) fun _ => id

/-- Contraction on the right, with the same height. -/
theorem contractR (h : G3c n Γ (A ::ₘ A ::ₘ Δ)) : G3c n Γ (A ::ₘ Δ) :=
  h.mono (fun _ => id) (by simp)

/-! ### Derivability and cut -/

/-- The sequent `Γ ⇒ Δ` is derivable in the classical calculus without cut. -/
def Derivable (Γ Δ : Multiset (Formula α)) : Prop :=
  ∃ n, G3c n Γ Δ

namespace Derivable

/-- Weakening and contraction: a derivable sequent stays derivable if formulas are added on both
sides, and the number of copies does not matter. -/
theorem mono (h : Derivable Γ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : Derivable Γ' Δ' :=
  h.imp fun _ h => h.mono hΓ hΔ

theorem botL (h : bot ∈ Γ) : Derivable Γ Δ := ⟨0, .botL h⟩

/-- The left rule for conjunction can be inverted. -/
theorem andL_iff : Derivable ((A ⋏ B) ::ₘ Γ) Δ ↔ Derivable (A ::ₘ B ::ₘ Γ) Δ :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.andL_inv⟩, fun ⟨n, h⟩ => ⟨n + 1, h.andL⟩⟩

/-- The left rule for disjunction can be inverted. -/
theorem orL_iff :
    Derivable ((A ⋎ B) ::ₘ Γ) Δ ↔ Derivable (A ::ₘ Γ) Δ ∧ Derivable (B ::ₘ Γ) Δ :=
  ⟨fun ⟨n, h⟩ => ⟨⟨n, h.orL_inv₁⟩, n, h.orL_inv₂⟩, fun ⟨⟨n, h⟩, m, h'⟩ =>
    ⟨_, .orL (h.of_le (n.le_max_left m)) (h'.of_le (n.le_max_right m))⟩⟩

/-- The left rule for implication can be inverted. -/
theorem impL_iff :
    Derivable ((A ⇒ B) ::ₘ Γ) Δ ↔ Derivable Γ (A ::ₘ Δ) ∧ Derivable (B ::ₘ Γ) Δ :=
  ⟨fun ⟨n, h⟩ => ⟨⟨n, h.impL_inv₁⟩, n, h.impL_inv₂⟩, fun ⟨⟨n, h⟩, m, h'⟩ =>
    ⟨_, .impL (h.of_le (n.le_max_left m)) (h'.of_le (n.le_max_right m))⟩⟩

/-- The right rule for conjunction can be inverted. -/
theorem andR_iff :
    Derivable Γ ((A ⋏ B) ::ₘ Δ) ↔ Derivable Γ (A ::ₘ Δ) ∧ Derivable Γ (B ::ₘ Δ) :=
  ⟨fun ⟨n, h⟩ => ⟨⟨n, h.andR_inv₁⟩, n, h.andR_inv₂⟩, fun ⟨⟨n, h⟩, m, h'⟩ =>
    ⟨_, .andR (h.of_le (n.le_max_left m)) (h'.of_le (n.le_max_right m))⟩⟩

/-- The right rule for disjunction can be inverted. -/
theorem orR_iff : Derivable Γ ((A ⋎ B) ::ₘ Δ) ↔ Derivable Γ (A ::ₘ B ::ₘ Δ) :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.orR_inv⟩, fun ⟨n, h⟩ => ⟨n + 1, h.orR⟩⟩

/-- The right rule for implication can be inverted. -/
theorem impR_iff : Derivable Γ ((A ⇒ B) ::ₘ Δ) ↔ Derivable (A ::ₘ Γ) (B ::ₘ Δ) :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.impR_inv⟩, fun ⟨n, h⟩ => ⟨n + 1, h.impR⟩⟩

/-- Falsity on the right can be left out. -/
theorem botR_iff : Derivable Γ (bot ::ₘ Δ) ↔ Derivable Γ Δ :=
  ⟨fun ⟨n, h⟩ => ⟨n, h.botR_inv⟩, fun ⟨n, h⟩ => ⟨n, h.weakenR _⟩⟩

/-- The axiom `A, Γ ⇒ Δ, A` for an arbitrary formula `A`. -/
theorem identity (hΓ : A ∈ Γ) (hΔ : A ∈ Δ) : Derivable Γ Δ := by
  induction A generalizing Γ Δ with
  | atom => exact ⟨0, .ax hΓ hΔ⟩
  | bot => exact botL hΓ
  | and A B ihA ihB =>
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem hΓ
    obtain ⟨Δ, rfl⟩ := Multiset.exists_cons_of_mem hΔ
    exact andL_iff.2 (andR_iff.2 ⟨ihA (by simp) (by simp), ihB (by simp) (by simp)⟩)
  | or A B ihA ihB =>
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem hΓ
    obtain ⟨Δ, rfl⟩ := Multiset.exists_cons_of_mem hΔ
    exact orR_iff.2 (orL_iff.2 ⟨ihA (by simp) (by simp), ihB (by simp) (by simp)⟩)
  | imp A B ihA ihB =>
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem hΓ
    obtain ⟨Δ, rfl⟩ := Multiset.exists_cons_of_mem hΔ
    rw [impR_iff, Multiset.cons_swap, impL_iff]
    exact ⟨ihA (by simp) (by simp), ihB (by simp) (by simp)⟩

/-- Cut with an atom, by induction on the height of the left derivation. -/
private theorem cut_atom {n : ℕ} (h : G3c n Γ (atom p ::ₘ Δ)) (h' : Derivable (atom p ::ₘ Γ) Δ) :
    Derivable Γ Δ := by
  generalize hS : atom p ::ₘ Δ = S at h
  induction h generalizing Δ with
  | ax h₁ h₂ =>
    subst hS
    rcases Multiset.mem_cons.1 h₂ with e | h₂
    · rw [e] at h₁
      exact h'.mono (Multiset.cons_subset.2 ⟨h₁, fun _ => id⟩) fun _ => id
    · exact ⟨0, .ax h₁ h₂⟩
  | botL h => exact botL h
  | andL _ ih =>
    rw [Multiset.cons_swap, andL_iff] at h'
    refine andL_iff.2 (ih ?_ hS)
    rwa [Multiset.cons_swap (atom p), Multiset.cons_swap (atom p)]
  | orL _ _ ih ih' =>
    rw [Multiset.cons_swap, orL_iff] at h'
    refine orL_iff.2 ⟨ih ?_ hS, ih' ?_ hS⟩ <;> rw [Multiset.cons_swap]
    exacts [h'.1, h'.2]
  | impL _ _ ih ih' =>
    rw [Multiset.cons_swap, impL_iff] at h'
    refine impL_iff.2 ⟨ih h'.1 (by rw [Multiset.cons_swap, hS]), ih' ?_ hS⟩
    rw [Multiset.cons_swap]
    exact h'.2
  | andR _ _ ih ih' =>
    obtain ⟨⟨⟩, -⟩ | ⟨-, cs, rfl, rfl⟩ := Multiset.cons_eq_cons.1 hS
    rw [andR_iff] at h' ⊢
    exact ⟨ih h'.1 (Multiset.cons_swap ..), ih' h'.2 (Multiset.cons_swap ..)⟩
  | orR _ ih =>
    obtain ⟨⟨⟩, -⟩ | ⟨-, cs, rfl, rfl⟩ := Multiset.cons_eq_cons.1 hS
    rw [orR_iff] at h' ⊢
    exact ih h' (by rw [Multiset.cons_swap (atom p), Multiset.cons_swap (atom p)])
  | impR _ ih =>
    obtain ⟨⟨⟩, -⟩ | ⟨-, cs, rfl, rfl⟩ := Multiset.cons_eq_cons.1 hS
    rw [impR_iff] at h' ⊢
    exact ih (by rwa [Multiset.cons_swap]) (Multiset.cons_swap ..)

/-- **Cut is admissible in G3c.** If `Γ ⇒ Δ, A` and `A, Γ ⇒ Δ` are derivable without cut, then so is
`Γ ⇒ Δ`. -/
theorem cut (h : Derivable Γ (A ::ₘ Δ)) (h' : Derivable (A ::ₘ Γ) Δ) : Derivable Γ Δ := by
  induction A generalizing Γ Δ with
  | atom p => exact cut_atom h.choose_spec h'
  | bot => exact botR_iff.1 h
  | and A B ihA ihB =>
    rw [andR_iff] at h
    rw [andL_iff] at h'
    refine ihB h.2 (ihA (h.1.mono (Multiset.subset_cons ..) fun _ => id) h')
  | or A B ihA ihB =>
    rw [orR_iff] at h
    rw [orL_iff] at h'
    refine ihB (ihA h (h'.1.mono (fun _ => id) (Multiset.subset_cons ..))) h'.2
  | imp A B ihA ihB =>
    rw [impR_iff] at h
    rw [impL_iff] at h'
    refine ihA h'.1 (ihB h (h'.2.mono ?_ fun _ => id))
    exact Multiset.cons_subset_cons (Multiset.subset_cons ..)

/-- Cut with separate contexts: from `Γ ⇒ Δ, A` and `A, Γ' ⇒ Δ'` to `Γ, Γ' ⇒ Δ, Δ'`. -/
theorem cut_add (h : Derivable Γ (A ::ₘ Δ)) (h' : Derivable (A ::ₘ Γ') Δ') :
    Derivable (Γ + Γ') (Δ + Δ') := by
  refine cut (A := A) (h.mono ?_ ?_) (h'.mono ?_ ?_) <;> intro B hB <;>
    simp only [Multiset.mem_cons, Multiset.mem_add] at * <;> tauto

/-- Derivability is closed under substitution of formulas for atoms. -/
theorem subst (h : Derivable Γ Δ) (σ : α → Formula β) :
    Derivable (Γ.map (Formula.subst σ)) (Δ.map (Formula.subst σ)) := by
  obtain ⟨n, h⟩ := h
  induction h with
  | ax h h' => exact identity (Multiset.mem_map_of_mem _ h) (Multiset.mem_map_of_mem _ h')
  | botL h => exact botL (Multiset.mem_map_of_mem (Formula.subst σ) h)
  | andL _ ih => simpa [Formula.subst, andL_iff] using ih
  | andR _ _ ih ih' =>
    simp only [Multiset.map_cons, Formula.subst, andR_iff] at *
    exact ⟨ih, ih'⟩
  | orL _ _ ih ih' =>
    simp only [Multiset.map_cons, Formula.subst, orL_iff] at *
    exact ⟨ih, ih'⟩
  | orR _ ih => simpa [Formula.subst, orR_iff] using ih
  | impL _ _ ih ih' =>
    simp only [Multiset.map_cons, Formula.subst, impL_iff] at *
    exact ⟨ih, ih'⟩
  | impR _ ih => simpa [Formula.subst, impR_iff] using ih

/-- **Soundness.** If all formulas on the left of a derivable sequent are true, then so is one on
the right. -/
theorem sound (h : Derivable Γ Δ) {v : α → Prop} (hΓ : ∀ A ∈ Γ, A.eval v) :
    ∃ B ∈ Δ, B.eval v := by
  obtain ⟨n, h⟩ := h
  induction h with
  | ax h h' => exact ⟨_, h', hΓ _ h⟩
  | botL h => exact (hΓ _ h).elim
  | andL _ ih | orR _ ih => simp_all [eval, or_assoc, and_assoc]
  | andR _ _ ih ih' | orL _ _ ih ih' | impL _ _ ih ih' =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, exists_eq_or_imp, eval] at *
    tauto
  | impR _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, exists_eq_or_imp, eval] at *
    tauto

/-- **Consistency.** The empty sequent is not derivable. -/
theorem not_empty : ¬ Derivable (0 : Multiset (Formula α)) 0 := by
  have key {n : ℕ} {Γ Δ : Multiset (Formula α)} (h : G3c n Γ Δ) : Γ = 0 → Δ ≠ 0 := by
    cases h <;> rintro hΓ hΔ <;> simp_all
  exact fun ⟨n, h⟩ => key h rfl rfl

end Derivable

end G3c

end ProofTheory
