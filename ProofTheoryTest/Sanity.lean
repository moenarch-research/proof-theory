/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProofTheory

/-!
# Checks of the definitions

For each central notion there is an instance and a counterexample, and the hypotheses of the main
theorems are shown to be satisfiable.
-/

namespace ProofTheory.Sanity

open Formula

/-- the atoms -/
abbrev p : Formula ℕ := atom 0
/-- the atoms -/
abbrev q : Formula ℕ := atom 1
/-- the atoms -/
abbrev r : Formula ℕ := atom 2

/-! ## Formulas -/

example : p.Subformula (q ⇒ p ⋏ r) ∧ ¬ (q ⇒ p).Subformula (q ⇒ p ⋏ r) := by
  simp [Subformula]

-- In `(p ⇒ q) ⇒ r` the atom `p` is positive, `q` is negative and `r` is positive.
example : ((p ⇒ q) ⇒ r).signedAtoms true = {0, 2} ∧ ((p ⇒ q) ⇒ r).signedAtoms false = {1} := by
  constructor <;> ext x <;> simp [signedAtoms, or_comm]

-- An atom can have both signs.
example : (0 : ℕ) ∈ (p ⇒ p).signedAtoms true ∩ (p ⇒ p).signedAtoms false := by simp [signedAtoms]

example : (p ⋏ ∼q).connectives = {.and, .imp, .bot} := by
  ext c; cases c <;> simp [connectives]

example : (p ⇒ q).subst (fun n => if n = 0 then q ⋏ r else atom n) = (q ⋏ r ⇒ q) := rfl

example : (p ⇒ q).eval (· = 1) ∧ ¬ (p ⇒ q).eval (· = 0) := by simp [eval]

/-! ## The calculi have no structural rules built in -/

-- The rules act on one occurrence. A height of 0 allows only axioms, and the axioms are for atoms.
example : G3c 0 {p} {p} := .ax (p := 0) (by simp) (by simp)

example : ¬ G3c 0 {p ⋏ q} {p ⋏ q} := by
  intro h
  cases h with
  | ax h => simp at h
  | botL h => simp at h

-- With height 2 it is derivable.
example : G3c 2 {p ⋏ q} {p ⋏ q} :=
  .andL (.andR (.ax (p := 0) (by simp) (by simp)) (.ax (p := 1) (by simp) (by simp)))

-- The height is what an exact count gives: height 1 is not enough.
example : ¬ G3c 1 {p ⋏ q} {p ⋏ q} := by
  intro h
  have key {Γ Δ : Multiset (Formula ℕ)} (h : G3c 0 Γ Δ) :
      (∃ a, atom a ∈ Γ ∧ atom a ∈ Δ) ∨ bot ∈ Γ := by
    cases h with
    | ax h h' => exact .inl ⟨_, h, h'⟩
    | botL h => exact .inr h
  have main {Γ Δ : Multiset (Formula ℕ)} (h : G3c 1 Γ Δ) : Γ = {p ⋏ q} → Δ ≠ {p ⋏ q} := by
    intro hΓ hΔ
    cases h with
    | ax h => subst hΓ; simp at h
    | botL h => subst hΓ; simp at h
    | andL h =>
      obtain ⟨h₁, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 hΓ.symm
      cases h₁
      subst hΔ
      simpa using key h
    | andR h =>
      obtain ⟨h₁, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 hΔ.symm
      subst hΓ
      simpa using key h
    | orL | impL => simpa using (Multiset.singleton_eq_cons_iff _).1 hΓ.symm
    | orR | impR => simpa using (Multiset.singleton_eq_cons_iff _).1 hΔ.symm
  exact main h rfl rfl

/-! ## Both calculi are consistent, and they differ -/

example : ¬ G3c.Derivable (0 : Multiset (Formula ℕ)) 0 := G3c.Derivable.not_empty

example : ¬ G3i.Derivable (0 : Multiset (Formula ℕ)) bot := G3i.Derivable.not_bot

example : G3c.Derivable 0 {p ⋎ ∼p} ∧ ¬ G3i.Derivable 0 (p ⋎ ∼p) := by decide

-- With one formula on the right, `G3i` is not `G3c` restricted: `∼p ⋎ p` needs two of them.
example : G3c.Derivable 0 {∼p, p} ∧ ¬ G3c.Derivable 0 {∼p} ∧ ¬ G3c.Derivable 0 {p} := by decide

/-! ## Inversion in G3i holds exactly where it is claimed -/

-- The first premise of the rule for an implication on the left is not invertible.
example : G3i.Derivable {p ⇒ q} (p ⇒ q) ∧ ¬ G3i.Derivable {p ⇒ q} p := by decide

-- The rules for a disjunction on the right are not invertible.
example : G3i.Derivable {p ⋎ q} (p ⋎ q) ∧ ¬ G3i.Derivable {p ⋎ q} p := by decide

/-! ## The repetition in the left rule for implication is needed -/

/-- The rules of `G3i`, but the left rule for an implication does not repeat the implication. -/
inductive Weak : Multiset (Formula ℕ) → Formula ℕ → Prop
  | ax {Γ : Multiset (Formula ℕ)} {p : ℕ} : atom p ∈ Γ → Weak Γ (atom p)
  | botL {Γ : Multiset (Formula ℕ)} {C : Formula ℕ} : bot ∈ Γ → Weak Γ C
  | andL {Γ : Multiset (Formula ℕ)} {A B C : Formula ℕ} :
      Weak (A ::ₘ B ::ₘ Γ) C → Weak ((A ⋏ B) ::ₘ Γ) C
  | andR {Γ : Multiset (Formula ℕ)} {A B : Formula ℕ} : Weak Γ A → Weak Γ B → Weak Γ (A ⋏ B)
  | orL {Γ : Multiset (Formula ℕ)} {A B C : Formula ℕ} :
      Weak (A ::ₘ Γ) C → Weak (B ::ₘ Γ) C → Weak ((A ⋎ B) ::ₘ Γ) C
  | orR₁ {Γ : Multiset (Formula ℕ)} {A B : Formula ℕ} : Weak Γ A → Weak Γ (A ⋎ B)
  | orR₂ {Γ : Multiset (Formula ℕ)} {A B : Formula ℕ} : Weak Γ B → Weak Γ (A ⋎ B)
  | impL {Γ : Multiset (Formula ℕ)} {A B C : Formula ℕ} :
      Weak Γ A → Weak (B ::ₘ Γ) C → Weak ((A ⇒ B) ::ₘ Γ) C
  | impR {Γ : Multiset (Formula ℕ)} {A B : Formula ℕ} : Weak (A ::ₘ Γ) B → Weak Γ (A ⇒ B)

theorem Weak.toG3i {Γ : Multiset (Formula ℕ)} {C : Formula ℕ} (h : Weak Γ C) :
    G3i.Derivable Γ C := by
  induction h with
  | ax h => exact ⟨0, .ax h⟩
  | botL h => exact .botL h
  | andL _ ih => exact G3i.Derivable.andL_iff.2 ih
  | andR _ _ ih ih' => exact G3i.Derivable.andR_iff.2 ⟨ih, ih'⟩
  | orL _ _ ih ih' => exact G3i.Derivable.orL_iff.2 ⟨ih, ih'⟩
  | orR₁ _ ih => exact ih.orR₁
  | orR₂ _ ih => exact ih.orR₂
  | impL _ _ ih ih' => exact .impL (ih.weaken _) ih'
  | impR _ ih => exact G3i.Derivable.impR_iff.2 ih

-- Two copies of `∼(p ⋎ ∼p)` are contradictory in this calculus, and one copy is not. So contraction
-- fails, and with it something derivable in `G3i` is lost.
example : Weak {∼(p ⋎ ∼p), ∼(p ⋎ ∼p)} bot := by
  refine .impL (.orR₂ (.impR ?_)) (.botL (by simp))
  rw [← Multiset.insert_eq_cons, Multiset.pair_comm]
  exact .impL (.orR₁ (.ax (by simp))) (.botL (by simp))

example : G3i.Derivable {∼(p ⋎ ∼p)} bot := by decide

example : ¬ Weak {∼(p ⋎ ∼p)} bot := by
  intro h
  generalize hΓ : ({∼(p ⋎ ∼p)} : Multiset (Formula ℕ)) = Γ at h
  cases h with
  | botL h => subst hΓ; simp at h
  | andL | orL => simpa using (Multiset.singleton_eq_cons_iff _).1 hΓ
  | impL h =>
    obtain ⟨h₁, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 hΓ
    cases h₁
    exact absurd h.toG3i (by decide)

/-! ## Harrop formulas -/

-- A disjunction is not allowed at the top or on the right of an implication.
example : ¬ (p ⋎ q).IsHarrop ∧ ¬ (r ⇒ p ⋎ q).IsHarrop ∧ ((p ⋎ q) ⇒ r).IsHarrop := by
  simp [IsHarrop]
-- And there the disjunction property does fail.
example : G3i.Derivable {r ⇒ p ⋎ q, r} (p ⋎ q) ∧ ¬ G3i.Derivable {r ⇒ p ⋎ q, r} p ∧
    ¬ G3i.Derivable {r ⇒ p ⋎ q, r} q := by decide

/-! ## Cut -/

-- The hypotheses of the cut theorem hold with a compound cut formula that is no subformula of the
-- end sequent.
example : G3i.Derivable {p ⋏ q} (q ⋎ r) :=
  .cut (A := q ⋏ p) (by decide) (by decide)

example : G3c.Derivable {∼∼p} {p} := .cut (A := p ⋎ ∼p) (by decide) (by decide)

/-! ## Interpolation -/

-- An interpolant has to use common atoms: `p ⋏ q` lies between `p ⋏ q` and `q`, but is none.
example : ¬ G3i.Interpolant (p ⋏ q) {p ⋏ q} 0 q := fun h => by
  have := h.atoms_right true (show 0 ∈ _ by simp [signedAtoms])
  simp [signedAtoms] at this

-- In Beth's theorem the hypothesis fails for a formula that does not define `p`.
example : ¬ G3i.Derivable {p, p ⇒ q, (p ⇒ q).subst (Function.update atom 0 (atom 3))}
    (atom 3) := by
  decide

/-! ## Separation -/

/-- truth values with all atoms true and every conjunction false -/
def readAnd : Formula ℕ → Prop
  | atom _ => True
  | bot | _ ⋏ _ => False
  | A ⋎ B => readAnd A ∨ readAnd B
  | A ⇒ B => readAnd A → readAnd B

-- The axioms for conjunction are really needed for a theorem about conjunction: without them `⋏`
-- can be read as falsity.
example : ¬ Hilbert (intAxioms {.imp}) ∅ (p ⇒ q ⇒ p ⋏ q) := by
  intro h
  have key : ∀ {A : Formula ℕ}, Hilbert (intAxioms {.imp}) ∅ A → readAnd A := by
    intro A h
    induction h with
    | ax h =>
      obtain ⟨_, rfl, h⟩ := h
      cases h with
      | k => exact fun (h : readAnd _) _ => h
      | s => simp only [readAnd]; tauto
    | hyp h => cases h
    | mp _ _ ih ih' => exact ih ih'
  exact key h trivial trivial

/-! ## Natural deduction -/

-- The rule `raa` is available only in the classical version.
example : ¬ NaturalDeduction False {A | A ∈ ({∼∼p} : Multiset (Formula ℕ))} p := by
  rw [naturalDeduction_iff_g3i]; decide

example : NaturalDeduction True {A | A ∈ ({∼∼p} : Multiset (Formula ℕ))} p := by
  rw [naturalDeduction_iff_g3c]; decide

/-! ## Normalisation -/

-- A derivation with a detour below an introduction is not normal, and it has a normal form.
example : ¬ (Term.lam (.app (.lam (.var .zero)) (.var .zero)) : Term [] (p ⇒ p)).IsNormal :=
  fun h => h _ (.lam (.beta ..))

-- A detour can bring in a formula that is no subformula of the end formula. So the subformula
-- property needs a normal derivation.
example : ∃ (t : Term [] (p ⇒ p)) (B : Formula ℕ), B ∈ t.formulas ∧
    ¬ ∃ C ∈ [p ⇒ p], B.Subformula C :=
  ⟨.lam (.app (.lam (.var (.succ .zero))) (.lam (.var .zero) : Term [p] (q ⇒ q))), q ⇒ q,
    by simp [Term.formulas], by simp [Subformula]⟩

end ProofTheory.Sanity
