/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import ProofTheory.Intuitionistic

/-!
# Interpolation

An interpolant is found by Maehara's method: the formulas of the end sequent of a cut-free
derivation are divided into two parts, and an interpolant for the division is built by induction on
the derivation. The method keeps track of the signs of the atoms, so it gives the stronger theorem
of Lyndon, for classical and for intuitionistic logic.

* `signedAtomsOf b Γ`: the atoms that occur in a formula of `Γ` with the sign `b`.
* `G3c.Derivable.maehara`, `G3i.Derivable.maehara`: interpolants for divided sequents.
* `G3c.lyndon`, `G3i.lyndon`: if `A ⇒ B` is derivable, there is a `C` with `A ⇒ C` and `C ⇒ B`
  derivable, such that every atom that occurs in `C` positively does so in `A` and in `B`, and the
  same for negative occurrences.
* `G3c.craig`, `G3i.craig`: the atoms of `C` occur in `A` and in `B`.
* `G3c.beth`, `G3i.beth`: an atom that a formula defines implicitly is defined explicitly.

## References

* W. Craig, *Three uses of the Herbrand–Gentzen theorem in relating model theory and proof theory*,
  Journal of Symbolic Logic 22 (1957)
* R. C. Lyndon, *An interpolation theorem in the predicate calculus*, Pacific Journal of
  Mathematics 9 (1959)
* A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd edition, Cambridge University
  Press, 2000
-/

@[expose] public section

namespace ProofTheory

open Formula

universe u

variable {α : Type u}

/-- The atoms that occur positively (`b = true`) or negatively (`b = false`) in a formula of
`Γ`. -/
def signedAtomsOf (b : Bool) (Γ : Multiset (Formula α)) : Set α :=
  {p | ∃ A ∈ Γ, p ∈ A.signedAtoms b}

/-- The atoms that occur in a formula of `Γ`. -/
def atomsOf (Γ : Multiset (Formula α)) : Set α :=
  {p | ∃ A ∈ Γ, p ∈ A.atoms}

section

variable {b : Bool} {A B : Formula α} {Γ Δ : Multiset (Formula α)} {p : α}

@[simp]
theorem signedAtomsOf_zero : signedAtomsOf b (0 : Multiset (Formula α)) = ∅ := by
  simp [signedAtomsOf]

@[simp]
theorem signedAtomsOf_cons :
    signedAtomsOf b (A ::ₘ Γ) = A.signedAtoms b ∪ signedAtomsOf b Γ := by
  ext p; simp [signedAtomsOf]

@[simp]
theorem signedAtomsOf_singleton : signedAtomsOf b {A} = A.signedAtoms b := by
  ext p; simp [signedAtomsOf]

@[simp]
theorem atomsOf_zero : atomsOf (0 : Multiset (Formula α)) = ∅ := by
  simp [atomsOf]

@[simp]
theorem atomsOf_cons : atomsOf (A ::ₘ Γ) = A.atoms ∪ atomsOf Γ := by
  ext p; simp [atomsOf]

@[simp]
theorem atomsOf_singleton : atomsOf {A} = A.atoms := by
  ext p; simp [atomsOf]

end

/-- A formula in a sum of multisets can be taken out of one of them. -/
private theorem add_eq_cons {A : Formula α} {Γ₁ Γ₂ Γ : Multiset (Formula α)}
    (h : Γ₁ + Γ₂ = A ::ₘ Γ) : (∃ Γ', Γ₁ = A ::ₘ Γ' ∧ Γ = Γ' + Γ₂) ∨
      ∃ Γ', Γ₂ = A ::ₘ Γ' ∧ Γ = Γ₁ + Γ' := by
  have hA : A ∈ Γ₁ + Γ₂ := h ▸ Multiset.mem_cons_self ..
  rcases Multiset.mem_add.1 hA with hA | hA <;> obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hA
  · exact .inl ⟨Γ', rfl, by simpa using h.symm⟩
  · exact .inr ⟨Γ', rfl, by simpa using h.symm⟩

/-- Proves an inclusion of multisets that are written with `::ₘ` and `+`. -/
local macro "subset_tac" : tactic =>
  `(tactic| (intro D hD; simp only [Multiset.mem_cons, Multiset.mem_add] at hD ⊢; tauto))

/-- Proves an inclusion of sets of atoms from the inclusions `hs` for a sign `b`. -/
local macro "atoms_tac" : tactic =>
  `(tactic| (
    simp only [signedAtomsOf_cons, signedAtoms, Set.subset_def, Set.mem_union, Bool.forall_bool,
      Bool.not_true, Bool.not_false] at *
    grind))

private theorem atoms_subset {A B C : Formula α} {b : Bool}
    (h : C.signedAtoms b ⊆ A.signedAtoms b ∩ B.signedAtoms b) :
    C.signedAtoms b ⊆ A.atoms ∩ B.atoms :=
  h.trans (Set.inter_subset_inter (signedAtoms_subset_atoms ..) (signedAtoms_subset_atoms ..))

section Beth

variable [DecidableEq α] {A C : Formula α} {p q : α}

/-- A substitution for an atom that does not occur in a formula does not change the formula. -/
theorem subst_update_self {B : Formula α} (hq : q ∉ C.atoms) :
    C.subst (Function.update atom q B) = C := by
  conv_rhs => rw [← subst_atom C]
  exact subst_congr fun r hr => Function.update_of_ne (by rintro rfl; exact hq hr) ..

/-- Renaming `p` to a new atom `q` and back does not change a formula. -/
private theorem subst_back (hpq : p ≠ q) (hq : q ∉ A.atoms) :
    (A.subst (Function.update atom p (atom q))).subst (Function.update atom q (atom p)) = A := by
  rw [subst_subst]
  conv_rhs => rw [← subst_atom A]
  refine subst_congr fun r hr => ?_
  by_cases hrp : r = p
  · subst hrp; simp [Formula.subst]
  · have hrq : r ≠ q := by rintro rfl; exact hq hr
    simp [Formula.subst, hrp, hrq]

/-- The interpolant in the proof of Beth's theorem contains only atoms of `A`, and not `p`. -/
private theorem atoms_beth (hpq : p ≠ q)
    (hl : ∀ b, C.signedAtoms b ⊆ (atom p).signedAtoms b ∪ A.signedAtoms b)
    (hr : ∀ b, C.signedAtoms b ⊆
      (A.subst (Function.update atom p (atom q))).signedAtoms (!b) ∪ (atom q).signedAtoms b) :
    C.atoms ⊆ A.atoms \ {p} := by
  intro r hr'
  rw [atoms_eq] at hr'
  obtain ⟨b, hb⟩ : ∃ b, r ∈ C.signedAtoms b := hr'.elim (⟨_, ·⟩) (⟨_, ·⟩)
  have hrp : r ≠ p := by
    rintro rfl
    rcases hr b hb with h | h
    · obtain ⟨s, hs, h⟩ := mem_atoms_subst.1 (signedAtoms_subset_atoms _ _ h)
      by_cases hsr : s = r
      · subst hsr; exact hpq (by simpa [atoms] using h)
      · exact hsr (Eq.symm (by simpa [atoms, hsr] using h))
    · exact hpq (signedAtoms_subset_atoms _ _ h)
  refine ⟨?_, hrp⟩
  rcases hl b hb with h | h
  exacts [(hrp (signedAtoms_subset_atoms _ _ h)).elim, signedAtoms_subset_atoms _ _ h]

end Beth

/-! ### Classical logic -/

namespace G3c

variable {A B : Formula α} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)}

/-- `C` is an interpolant for the sequent `Γ₁, Γ₂ ⇒ Δ₁, Δ₂` with the first part `Γ₁ ⇒ Δ₁` and the
second part `Γ₂ ⇒ Δ₂`. It follows from the first part and makes the second part true. An atom with
a sign in `C` occurs in the first part and in the second part with fitting signs. -/
structure Interpolant (C : Formula α) (Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (Formula α)) : Prop where
  /-- the first part proves the interpolant -/
  left : Derivable Γ₁ (C ::ₘ Δ₁)
  /-- the interpolant proves the second part -/
  right : Derivable (C ::ₘ Γ₂) Δ₂
  /-- the atoms of the interpolant come from the first part -/
  atoms_left (b : Bool) : C.signedAtoms b ⊆ signedAtomsOf b Γ₁ ∪ signedAtomsOf (!b) Δ₁
  /-- the atoms of the interpolant come from the second part -/
  atoms_right (b : Bool) : C.signedAtoms b ⊆ signedAtomsOf (!b) Γ₂ ∪ signedAtomsOf b Δ₂

/-- **Maehara's lemma** for classical logic. Every division of a derivable sequent into two parts
has an interpolant. -/
theorem Derivable.maehara (h : Derivable (Γ₁ + Γ₂) (Δ₁ + Δ₂)) :
    ∃ C, Interpolant C Γ₁ Δ₁ Γ₂ Δ₂ := by
  obtain ⟨n, h⟩ := h
  generalize hΓ : Γ₁ + Γ₂ = Γ, hΔ : Δ₁ + Δ₂ = Δ at h
  induction h generalizing Γ₁ Γ₂ Δ₁ Δ₂ with
  | @ax _ _ _ p h h' =>
    subst hΓ hΔ
    rcases Multiset.mem_add.1 h with h | h <;> rcases Multiset.mem_add.1 h' with h' | h'
    · exact ⟨bot, ⟨⟨0, .ax h (by simp [h'])⟩, .botL (by simp), by simp [signedAtoms],
        by simp [signedAtoms]⟩⟩
    · refine ⟨atom p, ⟨⟨0, .ax h (by simp)⟩, ⟨0, .ax (by simp) h'⟩, ?_, ?_⟩⟩ <;>
        rintro (_ | _) q hq <;> cases hq
      exacts [.inl ⟨_, h, rfl⟩, .inr ⟨_, h', rfl⟩]
    · refine ⟨∼(atom p), ⟨.impR_iff.2 ⟨0, .ax (p := p) (by simp) (by simp [h'])⟩,
        .impL_iff.2 ⟨⟨0, .ax h (by simp)⟩, .botL (by simp)⟩, ?_, ?_⟩⟩ <;>
        rintro (_ | _) q (hq | hq) <;> cases hq
      exacts [.inr ⟨_, h', rfl⟩, .inl ⟨_, h, rfl⟩]
    · exact ⟨∼bot, ⟨.impR_iff.2 (.botL (by simp)), ⟨0, .ax (by simp [h]) h'⟩,
        by simp [signedAtoms], by simp [signedAtoms]⟩⟩
  | botL h =>
    subst hΓ
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨bot, ⟨.botL h, .botL (by simp), by simp [signedAtoms], by simp [signedAtoms]⟩⟩
    · exact ⟨∼bot, ⟨.impR_iff.2 (.botL (by simp)), .botL (by simp [h]), by simp [signedAtoms],
        by simp [signedAtoms]⟩⟩
  | @andL _ _ _ A B _ ih =>
    rcases add_eq_cons hΓ with ⟨Γ', rfl, rfl⟩ | ⟨Γ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := A ::ₘ B ::ₘ Γ') (by simp) hΔ
      exact ⟨C, andL_iff.2 hl, hr, by atoms_tac, by atoms_tac⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₁ := Γ₁) (Γ₂ := A ::ₘ B ::ₘ Γ') (by simp) hΔ
      refine ⟨C, hl, ?_, by atoms_tac, by atoms_tac⟩
      rw [Multiset.cons_swap]
      exact andL_iff.2 (hr.mono (by subset_tac) fun _ => id)
  | @orR _ _ _ A B _ ih =>
    rcases add_eq_cons hΔ with ⟨Δ', rfl, rfl⟩ | ⟨Δ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Γ₂ := Γ₂) (Γ₁ := Γ₁) (Δ₁ := A ::ₘ B ::ₘ Δ') hΓ (by simp)
      refine ⟨C, ?_, hr, by atoms_tac, by atoms_tac⟩
      rw [Multiset.cons_swap]
      exact orR_iff.2 (hl.mono (fun _ => id) (by subset_tac))
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := Γ₁) (Δ₂ := A ::ₘ B ::ₘ Δ') hΓ (by simp)
      exact ⟨C, hl, orR_iff.2 hr, by atoms_tac, by atoms_tac⟩
  | @impR _ _ _ A B _ ih =>
    rcases add_eq_cons hΔ with ⟨Δ', rfl, rfl⟩ | ⟨Δ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Γ₂ := Γ₂) (Γ₁ := A ::ₘ Γ₁) (Δ₁ := B ::ₘ Δ') (by simp [hΓ]) (by simp)
      refine ⟨C, ?_, hr, by atoms_tac, by atoms_tac⟩
      rw [Multiset.cons_swap]
      exact impR_iff.2 (hl.mono (fun _ => id) (by subset_tac))
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₁ := Δ₁) (Γ₁ := Γ₁) (Γ₂ := A ::ₘ Γ₂) (Δ₂ := B ::ₘ Δ') (by simp [hΓ]) (by simp)
      refine ⟨C, hl, impR_iff.2 (hr.mono (by subset_tac) fun _ => id), by atoms_tac, by atoms_tac⟩
  | @andR _ _ _ A B _ _ ih ih' =>
    rcases add_eq_cons hΔ with ⟨Δ', rfl, rfl⟩ | ⟨Δ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Γ₂ := Γ₂) (Γ₁ := Γ₁) (Δ₁ := A ::ₘ Δ') hΓ (by simp)
      obtain ⟨D, hl', hr', al', ar'⟩ := ih'
        (Δ₂ := Δ₂) (Γ₂ := Γ₂) (Γ₁ := Γ₁) (Δ₁ := B ::ₘ Δ') hΓ (by simp)
      refine ⟨C ⋎ D, orR_iff.2 ?_, orL_iff.2 ⟨hr, hr'⟩, by atoms_tac, by atoms_tac⟩
      refine (andR_iff (A := A) (B := B) (Δ := C ::ₘ D ::ₘ Δ')).2 ⟨hl.mono (fun _ => id)
        (by subset_tac), hl'.mono (fun _ => id) (by subset_tac)⟩ |>.mono (fun _ => id)
        (by subset_tac)
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := Γ₁) (Δ₂ := A ::ₘ Δ') hΓ (by simp)
      obtain ⟨D, hl', hr', al', ar'⟩ := ih'
        (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := Γ₁) (Δ₂ := B ::ₘ Δ') hΓ (by simp)
      exact ⟨C ⋏ D, andR_iff.2 ⟨hl, hl'⟩, andL_iff.2 (andR_iff.2
        ⟨hr.mono (by subset_tac) fun _ => id, hr'.mono (by subset_tac) fun _ => id⟩),
        by atoms_tac, by atoms_tac⟩
  | @orL _ _ _ A B _ _ ih ih' =>
    rcases add_eq_cons hΓ with ⟨Γ', rfl, rfl⟩ | ⟨Γ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := A ::ₘ Γ') (by simp) hΔ
      obtain ⟨D, hl', hr', al', ar'⟩ := ih'
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := B ::ₘ Γ') (by simp) hΔ
      exact ⟨C ⋎ D, orR_iff.2 (orL_iff.2 ⟨hl.mono (fun _ => id) (by subset_tac),
        hl'.mono (fun _ => id) (by subset_tac)⟩), orL_iff.2 ⟨hr, hr'⟩, by atoms_tac, by atoms_tac⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₁ := Γ₁) (Γ₂ := A ::ₘ Γ') (by simp) hΔ
      obtain ⟨D, hl', hr', al', ar'⟩ := ih'
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₁ := Γ₁) (Γ₂ := B ::ₘ Γ') (by simp) hΔ
      refine ⟨C ⋏ D, andR_iff.2 ⟨hl, hl'⟩, andL_iff.2 ?_, by atoms_tac, by atoms_tac⟩
      refine (orL_iff (A := A) (B := B) (Γ := C ::ₘ D ::ₘ Γ')).2 ⟨hr.mono (by subset_tac)
        fun _ => id, hr'.mono (by subset_tac) fun _ => id⟩ |>.mono (by subset_tac) fun _ => id
  | @impL _ _ _ A B _ _ ih ih' =>
    rcases add_eq_cons hΓ with ⟨Γ', rfl, rfl⟩ | ⟨Γ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₂ := Δ₂) (Γ₂ := Γ₂) (Γ₁ := Γ') (Δ₁ := A ::ₘ Δ₁) rfl (by simp [hΔ])
      obtain ⟨D, hl', hr', al', ar'⟩ := ih'
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₂ := Γ₂) (Γ₁ := B ::ₘ Γ') (by simp) hΔ
      exact ⟨C ⋎ D, orR_iff.2 (impL_iff.2 ⟨hl.mono (fun _ => id) (by subset_tac),
        hl'.mono (fun _ => id) (by subset_tac)⟩), orL_iff.2 ⟨hr, hr'⟩, by atoms_tac, by atoms_tac⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih
        (Δ₁ := Δ₁) (Γ₁ := Γ₁) (Γ₂ := Γ') (Δ₂ := A ::ₘ Δ₂) rfl (by simp [hΔ])
      obtain ⟨D, hl', hr', al', ar'⟩ := ih'
        (Δ₂ := Δ₂) (Δ₁ := Δ₁) (Γ₁ := Γ₁) (Γ₂ := B ::ₘ Γ') (by simp) hΔ
      refine ⟨C ⋏ D, andR_iff.2 ⟨hl, hl'⟩, andL_iff.2 ?_, by atoms_tac, by atoms_tac⟩
      refine (impL_iff (A := A) (B := B) (Γ := C ::ₘ D ::ₘ Γ')).2 ⟨hr.mono (by subset_tac)
        fun _ => id, hr'.mono (by subset_tac) fun _ => id⟩ |>.mono (by subset_tac) fun _ => id

/-- **Lyndon's interpolation theorem** for classical propositional logic. If `A ⇒ B` is derivable,
then there is a formula `C` between `A` and `B` such that every atom that occurs positively in `C`
occurs positively in `A` and in `B`, and every atom that occurs negatively in `C` occurs negatively
in `A` and in `B`. -/
theorem lyndon (h : Derivable {A} {B}) : ∃ C, Derivable {A} {C} ∧ Derivable {C} {B} ∧
    ∀ b, C.signedAtoms b ⊆ A.signedAtoms b ∩ B.signedAtoms b := by
  obtain ⟨C, hl, hr, al, ar⟩ :=
    Derivable.maehara (Γ₁ := {A}) (Γ₂ := 0) (Δ₁ := 0) (Δ₂ := {B}) (by simpa using h)
  exact ⟨C, hl, hr, fun b => Set.subset_inter (by simpa using al b) (by simpa using ar b)⟩

/-- **Craig's interpolation theorem** for classical propositional logic. If `A ⇒ B` is derivable,
then there is a formula `C` between `A` and `B` whose atoms occur in `A` and in `B`. -/
theorem craig (h : Derivable {A} {B}) :
    ∃ C, Derivable {A} {C} ∧ Derivable {C} {B} ∧ C.atoms ⊆ A.atoms ∩ B.atoms := by
  obtain ⟨C, hl, hr, hC⟩ := lyndon h
  refine ⟨C, hl, hr, ?_⟩
  rw [atoms_eq C]
  exact Set.union_subset (atoms_subset (hC _)) (atoms_subset (hC _))

/-- **Beth's definability theorem** for classical propositional logic. Let `q` be an atom that does
not occur in `A`. If `A`, together with `A` for `q` in place of `p`, proves that `p` implies `q`,
then `A` proves that `p` is equivalent to a formula `C` built from the other atoms of `A`. -/
theorem beth [DecidableEq α] {p q : α} (hpq : p ≠ q) (hq : q ∉ A.atoms)
    (h : Derivable {atom p, A, A.subst (Function.update atom p (atom q))} {atom q}) :
    ∃ C, C.atoms ⊆ A.atoms \ {p} ∧ Derivable {A} {atom p ⇒ C} ∧ Derivable {A} {C ⇒ atom p} := by
  obtain ⟨C, hl, hr, al, ar⟩ := Derivable.maehara (Γ₁ := {atom p, A})
    (Γ₂ := {A.subst (Function.update atom p (atom q))}) (Δ₁ := 0) (Δ₂ := {atom q})
    (h.mono (by simp) (by simp))
  have hC : C.atoms ⊆ A.atoms \ {p} := atoms_beth hpq
    (fun b => by simpa [Multiset.insert_eq_cons] using al b) (fun b => by simpa using ar b)
  refine ⟨C, hC, Derivable.impR_iff.2 hl, Derivable.impR_iff.2 ?_⟩
  have hr := hr.subst (Function.update atom q (atom p))
  simp only [Multiset.map_cons, Multiset.map_singleton, Formula.subst, Function.update_self,
    subst_back hpq hq, subst_update_self fun hqC => hq (hC hqC).1] at hr
  exact hr

end G3c

/-! ### Intuitionistic logic -/

namespace G3i

variable {A B D : Formula α} {Γ₁ Γ₂ : Multiset (Formula α)}

/-- `C` is an interpolant for the sequent `Γ₁, Γ₂ ⇒ D` with the parts `Γ₁` and `Γ₂ ⇒ D`. -/
structure Interpolant (C : Formula α) (Γ₁ Γ₂ : Multiset (Formula α)) (D : Formula α) : Prop where
  /-- the first part proves the interpolant -/
  left : Derivable Γ₁ C
  /-- the interpolant proves the second part -/
  right : Derivable (C ::ₘ Γ₂) D
  /-- the atoms of the interpolant come from the first part -/
  atoms_left (b : Bool) : C.signedAtoms b ⊆ signedAtomsOf b Γ₁
  /-- the atoms of the interpolant come from the second part -/
  atoms_right (b : Bool) : C.signedAtoms b ⊆ signedAtomsOf (!b) Γ₂ ∪ D.signedAtoms b

/-- **Maehara's lemma** for intuitionistic logic. Every division of the left side of a derivable
sequent has an interpolant. -/
theorem Derivable.maehara (h : Derivable (Γ₁ + Γ₂) D) : ∃ C, Interpolant C Γ₁ Γ₂ D := by
  obtain ⟨n, h⟩ := h
  generalize hΓ : Γ₁ + Γ₂ = Γ at h
  induction h generalizing Γ₁ Γ₂ with
  | @ax _ _ p h =>
    subst hΓ
    rcases Multiset.mem_add.1 h with h | h
    · refine ⟨atom p, ⟨⟨0, .ax h⟩, ⟨0, .ax (by simp)⟩, ?_, fun _ => Set.subset_union_right⟩⟩
      rintro (_ | _) q hq <;> cases hq
      exact ⟨_, h, rfl⟩
    · exact ⟨∼bot, ⟨.impR_iff.2 (.botL (by simp)), ⟨0, .ax (by simp [h])⟩,
        by simp [signedAtoms], by simp [signedAtoms]⟩⟩
  | botL h =>
    subst hΓ
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨bot, ⟨.botL h, .botL (by simp), by simp [signedAtoms], by simp [signedAtoms]⟩⟩
    · exact ⟨∼bot, ⟨.impR_iff.2 (.botL (by simp)), .botL (by simp [h]), by simp [signedAtoms],
        by simp [signedAtoms]⟩⟩
  | @andL _ _ A B _ _ ih =>
    rcases add_eq_cons hΓ with ⟨Γ', rfl, rfl⟩ | ⟨Γ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := A ::ₘ B ::ₘ Γ') (Γ₂ := Γ₂) (by simp)
      exact ⟨C, andL_iff.2 hl, hr, by atoms_tac, by atoms_tac⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := Γ₁) (Γ₂ := A ::ₘ B ::ₘ Γ') (by simp)
      refine ⟨C, hl, ?_, by atoms_tac, by atoms_tac⟩
      rw [Multiset.cons_swap]
      exact andL_iff.2 (hr.mono (by subset_tac))
  | andR _ _ ih ih' =>
    obtain ⟨C, hl, hr, al, ar⟩ := ih hΓ
    obtain ⟨D, hl', hr', al', ar'⟩ := ih' hΓ
    exact ⟨C ⋏ D, andR_iff.2 ⟨hl, hl'⟩, andL_iff.2 (andR_iff.2 ⟨hr.mono (by subset_tac),
      hr'.mono (by subset_tac)⟩), by atoms_tac, by atoms_tac⟩
  | orR₁ _ ih =>
    obtain ⟨C, hl, hr, al, ar⟩ := ih hΓ
    exact ⟨C, hl, hr.orR₁, by atoms_tac, by atoms_tac⟩
  | orR₂ _ ih =>
    obtain ⟨C, hl, hr, al, ar⟩ := ih hΓ
    exact ⟨C, hl, hr.orR₂, by atoms_tac, by atoms_tac⟩
  | @impR _ _ A B _ ih =>
    obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := Γ₁) (Γ₂ := A ::ₘ Γ₂) (by simp [hΓ])
    exact ⟨C, hl, impR_iff.2 (hr.mono (by subset_tac)), by atoms_tac, by atoms_tac⟩
  | @orL _ _ A B _ _ _ ih ih' =>
    rcases add_eq_cons hΓ with ⟨Γ', rfl, rfl⟩ | ⟨Γ', rfl, rfl⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := A ::ₘ Γ') (Γ₂ := Γ₂) (by simp)
      obtain ⟨D, hl', hr', al', ar'⟩ := ih' (Γ₁ := B ::ₘ Γ') (Γ₂ := Γ₂) (by simp)
      exact ⟨C ⋎ D, orL_iff.2 ⟨hl.orR₁, hl'.orR₂⟩, orL_iff.2 ⟨hr, hr'⟩, by atoms_tac,
        by atoms_tac⟩
    · obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := Γ₁) (Γ₂ := A ::ₘ Γ') (by simp)
      obtain ⟨D, hl', hr', al', ar'⟩ := ih' (Γ₁ := Γ₁) (Γ₂ := B ::ₘ Γ') (by simp)
      refine ⟨C ⋏ D, andR_iff.2 ⟨hl, hl'⟩, andL_iff.2 ?_, by atoms_tac, by atoms_tac⟩
      exact (orL_iff (A := A) (B := B) (Γ := C ::ₘ D ::ₘ Γ')).2 ⟨hr.mono (by subset_tac),
        hr'.mono (by subset_tac)⟩ |>.mono (by subset_tac)
  | @impL _ _ A B _ _ _ ih ih' =>
    rcases add_eq_cons hΓ with ⟨Γ', rfl, rfl⟩ | ⟨Γ', rfl, rfl⟩
    · -- For the first premise the two parts change their roles.
      obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := Γ₂) (Γ₂ := (A ⇒ B) ::ₘ Γ')
        (by rw [Multiset.add_cons, Multiset.add_comm])
      obtain ⟨D, hl', hr', al', ar'⟩ := ih' (Γ₁ := B ::ₘ Γ') (Γ₂ := Γ₂) (by simp)
      refine ⟨C ⇒ D, impR_iff.2 ?_, impL (hl.weaken _) hr', by atoms_tac, by atoms_tac⟩
      rw [Multiset.cons_swap] at hr ⊢
      exact impL hr (hl'.mono (by subset_tac))
    · obtain ⟨C, hl, hr, al, ar⟩ := ih (Γ₁ := Γ₁) (Γ₂ := (A ⇒ B) ::ₘ Γ') (by simp)
      obtain ⟨D, hl', hr', al', ar'⟩ := ih' (Γ₁ := Γ₁) (Γ₂ := B ::ₘ Γ') (by simp)
      refine ⟨C ⋏ D, andR_iff.2 ⟨hl, hl'⟩, andL_iff.2 ?_, by atoms_tac, by atoms_tac⟩
      exact (impL (A := A) (B := B) (Γ := C ::ₘ D ::ₘ Γ') (hr.mono (by subset_tac))
        (hr'.mono (by subset_tac))).mono (by subset_tac)

/-- **Lyndon's interpolation theorem** for intuitionistic propositional logic. The conditions on the
atoms are the same as in `G3c.lyndon`. -/
theorem lyndon (h : Derivable {A} B) : ∃ C, Derivable {A} C ∧ Derivable {C} B ∧
    ∀ b, C.signedAtoms b ⊆ A.signedAtoms b ∩ B.signedAtoms b := by
  obtain ⟨C, hl, hr, al, ar⟩ := Derivable.maehara (Γ₁ := {A}) (Γ₂ := 0) (by simpa using h)
  exact ⟨C, hl, hr, fun b => Set.subset_inter (by simpa using al b) (by simpa using ar b)⟩

/-- **Craig's interpolation theorem** for intuitionistic propositional logic. If `A ⇒ B` is
derivable, then there is a formula `C` between `A` and `B` whose atoms occur in `A` and in `B`. -/
theorem craig (h : Derivable {A} B) :
    ∃ C, Derivable {A} C ∧ Derivable {C} B ∧ C.atoms ⊆ A.atoms ∩ B.atoms := by
  obtain ⟨C, hl, hr, hC⟩ := lyndon h
  refine ⟨C, hl, hr, ?_⟩
  rw [atoms_eq C]
  exact Set.union_subset (atoms_subset (hC _)) (atoms_subset (hC _))

/-- **Beth's definability theorem** for intuitionistic propositional logic. The hypotheses are read
as in `G3c.beth`. -/
theorem beth [DecidableEq α] {p q : α} (hpq : p ≠ q) (hq : q ∉ A.atoms)
    (h : Derivable {atom p, A, A.subst (Function.update atom p (atom q))} (atom q)) :
    ∃ C, C.atoms ⊆ A.atoms \ {p} ∧ Derivable {A} (atom p ⇒ C) ∧ Derivable {A} (C ⇒ atom p) := by
  obtain ⟨C, hl, hr, al, ar⟩ := Derivable.maehara (Γ₁ := {atom p, A})
    (Γ₂ := {A.subst (Function.update atom p (atom q))}) (h.mono (by simp))
  have hC : C.atoms ⊆ A.atoms \ {p} := atoms_beth hpq
    (fun b => by simpa [Multiset.insert_eq_cons] using al b) (fun b => by simpa using ar b)
  refine ⟨C, hC, Derivable.impR_iff.2 hl, Derivable.impR_iff.2 ?_⟩
  have hr := hr.subst (Function.update atom q (atom p))
  simp only [Multiset.map_cons, Multiset.map_singleton, Formula.subst, Function.update_self,
    subst_back hpq hq, subst_update_self fun hqC => hq (hC hqC).1] at hr
  exact hr

end G3i

end ProofTheory
