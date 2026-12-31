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

-- Atoms, falsity and connectives are counted.
example : (p ⋏ ∼q).size = 5 ∧ (bot : Formula ℕ).size = 1 := by decide

example : (p ⋎ (q ⋎ r)).disjuncts = [p, q ⋎ r] ∧ (p ⋏ (q ⋎ r)).disjuncts = [] := by decide

/-! ## Atoms of a multiset of formulas -/

-- In `p ⇒ q, r` the atom `p` is negative, and the other two are positive.
example : signedAtomsOf true {p ⇒ q, r} = {1, 2} ∧ signedAtomsOf false {p ⇒ q, r} = {0} ∧
    atomsOf {p ⇒ q, r} = {0, 1, 2} := by
  refine ⟨by ext x; simp [signedAtomsOf, signedAtoms], by ext x; simp [signedAtomsOf, signedAtoms],
    ?_⟩
  ext x
  simp only [atomsOf, atoms, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff, or_assoc]

-- The atoms are those with one of the two signs, and those of the single formulas.
example (Γ : Multiset (Formula ℕ)) :
    atomsOf Γ = signedAtomsOf true Γ ∪ signedAtomsOf false Γ ∧ atomsOf Γ = ⋃ A ∈ Γ, A.atoms := by
  constructor <;> ext x <;> simp [atomsOf, signedAtomsOf, atoms_eq, and_or_left, exists_or]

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

/-! ## Derivation trees of the classical calculus -/

section Trees

/-- A tree with two branches, for `p ⋎ q ⇒ q ⋎ p`. -/
def orTree : G3c.Tree {p ⋎ q} {q ⋎ p} :=
  .orL (Γ := 0) (.orR (.ax (p := 0) (by simp) (by simp))) (.orR (.ax (p := 1) (by simp) (by simp)))

/-- The same with the implication introduced below one more branch, so that the branches have
different heights: `p ⋎ q ⇒ q ⋎ p` and `∼⊥`. -/
def unevenTree : G3c.Tree 0 {(p ⋎ q ⇒ q ⋎ p) ⋏ ∼(bot : Formula ℕ)} :=
  .andR (Δ := 0) (.impR orTree) (.impR (.botL (by simp)))

-- The higher branch counts. The other one has height 1.
example : orTree.height = 2 ∧ unevenTree.height = 4 := by decide

example : G3c 4 0 {(p ⋎ q ⇒ q ⋎ p) ⋏ ∼(bot : Formula ℕ)} :=
  G3c.iff_exists_tree.2 ⟨unevenTree, le_rfl⟩

-- The five sequents of the first tree.
example : orTree.sequents = {({p ⋎ q}, {q ⋎ p}), ({p}, {q ⋎ p}), ({p}, {q, p}), ({q}, {q ⋎ p}),
    ({q}, {q, p})} := by
  ext s
  simp only [orTree, G3c.Tree.sequents, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
  exact or_congr_right or_assoc

-- The end sequent is among the sequents, and all of them are derivable.
theorem sequents_derivable {Γ Δ : Multiset (Formula ℕ)} (t : G3c.Tree Γ Δ) :
    (Γ, Δ) ∈ t.sequents ∧ ∀ s ∈ t.sequents, G3c.Derivable s.1 s.2 := by
  refine ⟨by cases t <;> simp [G3c.Tree.sequents], ?_⟩
  induction t with
  | ax h h' => rintro _ rfl; exact G3c.derivable_iff_nonempty_tree.2 ⟨.ax h h'⟩
  | botL h => rintro _ rfl; exact G3c.derivable_iff_nonempty_tree.2 ⟨.botL h⟩
  | andL t ih =>
    rintro _ (rfl | hs)
    exacts [G3c.derivable_iff_nonempty_tree.2 ⟨.andL t⟩, ih _ hs]
  | orR t ih =>
    rintro _ (rfl | hs)
    exacts [G3c.derivable_iff_nonempty_tree.2 ⟨.orR t⟩, ih _ hs]
  | impR t ih =>
    rintro _ (rfl | hs)
    exacts [G3c.derivable_iff_nonempty_tree.2 ⟨.impR t⟩, ih _ hs]
  | andR t t' ih ih' =>
    rintro _ (rfl | hs | hs)
    exacts [G3c.derivable_iff_nonempty_tree.2 ⟨.andR t t'⟩, ih _ hs, ih' _ hs]
  | orL t t' ih ih' =>
    rintro _ (rfl | hs | hs)
    exacts [G3c.derivable_iff_nonempty_tree.2 ⟨.orL t t'⟩, ih _ hs, ih' _ hs]
  | impL t t' ih ih' =>
    rintro _ (rfl | hs | hs)
    exacts [G3c.derivable_iff_nonempty_tree.2 ⟨.impL t t'⟩, ih _ hs, ih' _ hs]

end Trees

/-! ## The parts of the proof searches -/

-- Each element is taken out once, and the rest keeps its order.
example : splits [1, 2, 3] = [(1, [2, 3]), (2, [1, 3]), (3, [1, 2])] ∧
    splits ([] : List ℕ) = [] := by
  decide

example : G3c.listSize [p ⋏ q, r] = 4 ∧ G3i.listWeight [p ⋏ q, r] = 8 ∧
    G3i.weight (p ⋎ q) = 5 ∧ G3i.weight (p ⇒ q) = 5 := by decide

-- The last two arguments are the atoms on the left and on the right that are done with. The atom
-- `p` on the left closes the sequent if it is on the right, and otherwise joins the countermodel.
example : G3c.refuteAux 3 [p] [] [1] [0] = none ∧ G3c.refuteAux 3 [p] [] [1] [2] = some [0, 1] := by
  decide

-- Too small a bound says nothing: with it `p` alone on the right seems to be derivable, and in the
-- intuitionistic search `p ⇒ p` does not.
example : G3c.refuteAux 0 [] [p] [] [] = none ∧ G3c.refute [] [p] = some [] ∧
    G3i.searchAux 1 [] (p ⇒ p) = false ∧ G3i.search [] (p ⇒ p) = true := by decide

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

-- For two sided sequents: `∼p` is an interpolant for `p ⇒ p` if the `p` on the right belongs to the
-- first part and the `p` on the left to the second. The atom `p` itself is none, and `p ⋏ q` is
-- none between `p ⋏ q` and `q`.
example : G3c.Interpolant (∼p) 0 {p} {p} 0 ∧ ¬ G3c.Interpolant p 0 {p} {p} 0 ∧
    ¬ G3c.Interpolant (p ⋏ q) {p ⋏ q} 0 0 {q} := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, fun h => absurd h.right (by decide), fun h => ?_⟩
  · intro b; cases b <;> simp [signedAtoms]
  · intro b; cases b <;> simp [signedAtoms]
  · have := h.atoms_right true (show 0 ∈ _ by simp [signedAtoms])
    simp [signedAtoms] at this

/-! ## Separation -/

-- Every axiom scheme contains its connective and an implication, and no other connectives of its
-- own. All instances are intuitionistic laws.
example {c : Connective} {A : Formula ℕ} (h : IntAxiom c A) :
    c ∈ A.connectives ∧ .imp ∈ A.connectives ∧ G3i.Derivable 0 A := by
  refine ⟨by cases h <;> simp [connectives], by cases h <;> simp [connectives], ?_⟩
  have := NaturalDeduction.of_intAxiom (cl := False) (Γ := {A | A ∈ (0 : Multiset (Formula ℕ))}) h
  exact naturalDeduction_iff_g3i.1 this

example : IntAxiom .and (p ⋏ q ⇒ p) ∧ ¬ IntAxiom .imp (p ⋏ q ⇒ p) ∧ ¬ IntAxiom .and (p ⇒ p ⋏ p) :=
  ⟨.andE₁ p q, nofun, nofun⟩

-- Peirce's law with compound formulas, and a formula that only looks like it.
example : (((p ⋏ q) ⇒ r) ⇒ (p ⋏ q)) ⇒ (p ⋏ q) ∈ peirceAxioms ∧
    ((p ⇒ r) ⇒ q) ⇒ q ∉ peirceAxioms := by
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  rintro ⟨A, B, h⟩
  simp only [imp.injEq] at h
  exact absurd (h.1.1.1.trans h.2.symm) (by decide)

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

-- Renaming shifts the open assumption and leaves the discharged one alone.
example : (Term.lam (.app (.var (.succ .zero)) (.var .zero)) : Term [p ⇒ q] (p ⇒ q)).rename
      (Δ := [r, p ⇒ q]) (fun _ => .succ) =
    .lam (.app (.var (.succ (.succ .zero))) (.var .zero)) := rfl

-- `inst` replaces the first assumption, and the second one becomes the first.
example (s : Term [p] (p ⇒ q)) :
    (Term.app (.var .zero) (.var (.succ .zero)) : Term [p ⇒ q, p] q).inst s =
      .app s (.var .zero) := rfl

-- A substitution does not capture: the open assumption `q` that is put in below an introduction
-- does not become the assumption that is discharged there.
example : let result := (Term.lam (.var (.succ .zero)) : Term [q, q] (q ⇒ q)).inst (.var .zero)
    result = .lam (.var (.succ .zero)) ∧ result ≠ .lam (.var .zero) :=
  ⟨rfl, nofun⟩

-- The two parts of a detour under an introduction, as `Step.subst` needs it: first substitute and
-- then remove the detour, or the other way round.
example (t : Term [p, q] r) (s : Term [q] p) (u : Term [] q) :
    (t.inst s).inst u =
      (t.subst (Term.Sub.lift (Term.Sub.cons u fun _ => .var))).inst (s.inst u) := by
  rw [Term.inst_subst_lift, Term.inst, Term.inst, Term.subst_subst]
  congr 1
  funext _ x
  cases x <;> rfl

example (t : Term [p] q) (s : Term [p] (p ⇒ q)) : (Term.var .zero : Term [p] p).IsNeutral ∧
    (s.app (.var .zero)).IsNeutral ∧ ¬ t.lam.IsNeutral := ⟨trivial, trivial, id⟩

-- The notion from the proof of strong normalisation: in the end every derivation is reducible.
example : ∀ (A : Formula ℕ) {Γ : List (Formula ℕ)} (t : Term Γ A), Term.Reducible A t := by
  intro A
  induction A with
  | atom | bot | and | or => exact fun t => t.stronglyNormalizing
  | imp A B _ ih => exact fun t Δ ρ s _ => ih _

end ProofTheory.Sanity
