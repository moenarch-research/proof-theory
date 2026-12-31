/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProofTheory

/-!
# Where are my keys?

“My keys are at home, or they are not at home.” That is certainly true, and nobody has to look for
the keys to say so. “My keys are at home, or they are in the car.” To be sure of this one I need to
know something. The usual way is to know where they are.

Must a proof of “A or B” tell us which of the two holds? In **classical** logic it need not. In
**intuitionistic** logic it must, and then the first sentence has no proof. To compare the two we
have to say exactly what a proof is. Proof theory does this. It treats proofs as objects with a
shape, a height and parts, and it proves theorems about them.

The formulas here are built from **atoms**, which stand for sentences, and falsity `⊥`. The
connectives are `⋏` (and), `⋎` (or) and `⇒` (if … then). “Not A” is short for `A ⇒ ⊥` and is
written `∼A`.
-/

namespace ProofTheoryTest.Tour

open ProofTheory Formula

/-- The keys are at home. -/
abbrev home : Formula ℕ := atom 0

/-- The keys are in the car. -/
abbrev car : Formula ℕ := atom 1

/-- I need my coat. -/
abbrev coat : Formula ℕ := atom 2

/-!
# A proof is a tree

A **sequent** `Γ ⊢ C` says that the conclusion `C` follows from the premises in the list `Γ`. A
calculus gives rules for sequents. Read them as advice for somebody who looks for a proof:

| to show | it is enough to show |
| --- | --- |
| `Γ ⊢ A ⋏ B` | `Γ ⊢ A` and `Γ ⊢ B` |
| `Γ ⊢ A ⋎ B` | `Γ ⊢ A`, or else `Γ ⊢ B` |
| `Γ ⊢ A ⇒ B` | `A, Γ ⊢ B` |
| `A ⋏ B, Γ ⊢ C` | `A, B, Γ ⊢ C` |
| `A ⋎ B, Γ ⊢ C` | `A, Γ ⊢ C` and `B, Γ ⊢ C` |
| `A ⇒ B, Γ ⊢ C` | `A ⇒ B, Γ ⊢ A` and `B, Γ ⊢ C` |

One is done with a sequent if its conclusion is an atom that is also a premise, or if `⊥` is a
premise. These are the rules of the intuitionistic calculus `G3i`. Here is a proof with them. The
keys are at home or in the car. They are not at home. So they are in the car.

![A derivation of car from “home or car” and “not home”](docs/keys.svg)

Read it from the bottom to the top. The step for “not” is the last rule of the table, since `∼home`
is `home ⇒ ⊥`. The **height** is 2: there are two steps on the longest branch. `G3i n Γ C` says that
`Γ ⊢ C` has a derivation of height at most `n`. The order of the premises does not matter, so `Γ` is
a multiset.
-/

/-- The derivation in the picture. The first line exchanges two premises. -/
example : G3i 2 {home ⋎ car, ∼home} car :=
  have left : G3i 1 {home, ∼home} car := Multiset.pair_comm (∼home) home ▸
    .impL (.ax (by simp)) (.botL (by simp))
  .orL left (.ax (by simp))

/-!
In the classical calculus `G3c` there may be several formulas on the right, and the sequent says
that one of them holds. This small change is enough for the first sentence about the keys. The rule
for `⋎` on the right keeps both parts, `⊢ home, ∼home`. The rule for “not” leads to
`home ⊢ home, ⊥`, and there the same atom is on both sides.
-/

example : G3c 2 0 {home ⋎ ∼home} :=
  have both : G3c 1 0 (home ::ₘ ∼home ::ₘ 0) := Multiset.cons_swap (∼home) home 0 ▸
    .impR (.ax (p := 0) (by simp) (by simp))
  .orR both

/-!
# A lemma can always be avoided

Mathematicians prove lemmas. If the keys are in the car, I need my coat. So first I show that they
are in the car, and then that I need my coat. The step that puts a lemma `A` and its use together is
called **cut**. It is not among the rules above, and it need not be: whatever can be proved with a
lemma can be proved without it. Gentzen found this in the 1930s. The library proves it for both
calculi, by a transformation of derivations.
-/

example {Γ : Multiset (Formula ℕ)} {A C : Formula ℕ}
    (lemma_ : G3i.Derivable Γ A) (use : G3i.Derivable (A ::ₘ Γ) C) :
    G3i.Derivable Γ C :=
  lemma_.cut use

/-- The coat, with the lemma that the keys are in the car. -/
example : G3i.Derivable {home ⋎ car, ∼home, car ⇒ coat} coat :=
  .cut (A := car) (by decide) (by decide)

/-!
Why does this matter? A lemma can be about anything, and nobody can try all lemmas. In a derivation
without cut every formula is a part of the premises or of the conclusion. This is the **subformula
property**. Look at the picture again: nothing in it is new.

In Lean, `G3i.Tree Γ C` is the type of derivation trees, and `OccursIn B S` says that `B` is a
subformula of a formula in `S`.
-/

example {Γ : Multiset (Formula ℕ)} {C : Formula ℕ} (t : G3i.Tree Γ C)
    {s : Multiset (Formula ℕ) × Formula ℕ} (hs : s ∈ t.sequents)
    {B : Formula ℕ} (hB : B ∈ s.2 ::ₘ s.1) : OccursIn B (C ::ₘ Γ) :=
  t.subformula_property hs hB

/-- The calculus is consistent: no rule leads to `⊥` if there are no premises. -/
example : ¬ G3i.Derivable (0 : Multiset (Formula ℕ)) bot := G3i.Derivable.not_bot

/-!
# Who says “or” must say which

Suppose that `A ⋎ B` has an intuitionistic proof without premises. What was the last rule? There is
nothing on the left, so it must be the rule for `⋎` on the right. Above it stands a proof of `A` or
a proof of `B`. This is the **disjunction property**.
-/

example {A B : Formula ℕ} :
    G3i.Derivable 0 (A ⋎ B) ↔ G3i.Derivable 0 A ∨ G3i.Derivable 0 B :=
  G3i.Derivable.disjunction_property

/-- So the first sentence about the keys has no proof, since neither of its parts has one. -/
example : ¬ G3i.Derivable 0 (home ⋎ ∼home) := by
  rw [G3i.Derivable.disjunction_property]
  decide

/-!
With premises one has to be careful. From `home ⋎ car` one can prove `home ⋎ car`, but neither
`home` nor `car`. The library proves the property for premises that are **Harrop formulas**. These
have no `⋎`, except on the left of an `⇒`.

Excluded middle is not the only law that is lost. The table shows some classical laws and what
remains of them.

| law | classical | intuitionistic |
| --- | --- | --- |
| `A ⋎ ∼A` (excluded middle) | yes | no |
| `∼∼A ⇒ A` (double negation) | yes | no |
| `((A ⇒ B) ⇒ A) ⇒ A` (Peirce’s law) | yes | no |
| `A ⇒ ∼∼A` | yes | yes |
| `∼∼(A ⋎ ∼A)` | yes | yes |

Peirce’s law is a surprise, because it speaks only about “if … then”.
-/

example : ∀ A ∈ [home ⋎ ∼home, ∼∼home ⇒ home, ((home ⇒ car) ⇒ home) ⇒ home],
    G3c.Derivable 0 {A} ∧ ¬ G3i.Derivable 0 A := by decide

example : G3i.Derivable 0 (home ⇒ ∼∼home) ∧ G3i.Derivable 0 (∼∼(home ⋎ ∼home)) := by
  decide

/-!
# The search for a proof comes to an end

The word `decide` asks Lean to find out by itself. This works because both calculi come with a
program that looks for a proof, and with a theorem that the program is right.

For classical logic one applies the rules backwards until only atoms are left. If some branch cannot
be closed, one can read off a **countermodel**: a list of atoms such that everything on the left is
true and everything on the right is false when these atoms are true and all others false. From “at
home or in the car” it does not follow that the keys are at home, since they may be in the car,
which is atom 1.
-/

/-- info: some [1] -/
#guard_msgs in
#eval G3c.refute [home ⋎ car] [home]

/-- info: none -/
#guard_msgs in
#eval G3c.refute [home ⋎ car, ∼home] [car]

/-- No countermodel is found exactly if there is a derivation. -/
example {Γ Δ : List (Formula ℕ)} :
    G3c.refute Γ Δ = none ↔ G3c.Derivable (Γ : Multiset (Formula ℕ)) Δ :=
  G3c.refute_eq_none_iff

/-!
For intuitionistic logic the same method can run in circles, because the last rule in the table
above keeps `A ⇒ B`. The repetition cannot be left out: otherwise `∼∼(home ⋎ ∼home)` would have no
proof. The search uses other rules, found by Dyckhoff, in which every step makes the sequent
smaller. It answers yes or no, and gives no countermodel.
-/

/-- info: [false, true] -/
#guard_msgs in
#eval [home ⋎ ∼home, ∼∼(home ⋎ ∼home)].map (G3i.search [])

example {Γ : List (Formula ℕ)} {C : Formula ℕ} :
    G3i.search Γ C = true ↔ G3i.Derivable (Γ : Multiset (Formula ℕ)) C :=
  G3i.search_iff

/-!
# What two sentences have in common

“The keys are in the car, and I need my coat.” So “the keys are at home or in the car”. The coat
plays no part in the conclusion, and home plays no part in the premise. What does the work is the
part in between: `car`. Such a formula is called an **interpolant**. It follows from the premise,
the conclusion follows from it, and its atoms occur in both.

Craig proved that there is always one. Lyndon added that the signs agree too. An occurrence of an
atom is negative if it is on the left of an odd number of `⇒`, and positive otherwise. In
`signedAtoms b` the value `b` is `true` for the positive ones. The proof reads the interpolant off a
derivation without cut, for both logics.
-/

example {A B : Formula ℕ} (h : G3i.Derivable {A} B) :
    ∃ C, G3i.Derivable {A} C ∧ G3i.Derivable {C} B ∧
      ∀ b, C.signedAtoms b ⊆ A.signedAtoms b ∩ B.signedAtoms b :=
  G3i.lyndon h

example : G3i.Derivable {car ⋏ coat} car ∧ G3i.Derivable {car} (home ⋎ car) := by decide

/-!
# Every detour can be removed

There are other ways to write proofs. In **natural deduction** one assumes `A`, proves `B`, and
concludes `A ⇒ B`. Suppose that one then proves `A` and uses `A ⇒ B` to get `B`. That is a detour:
one could have put the proof of `A` where `A` was assumed.

For the two rules of `⇒` such proofs are the terms of the simply typed lambda calculus. The
assumption of `A` is a variable, `lam` discharges it, and `app` uses an implication. A
**step** removes one detour.
-/

/-- With the assumption `car`: assume `car`, get `car ⇒ car`, and apply this to `car`. -/
def detour : Term [car] car := .app (.lam (.var .zero)) (.var .zero)

/-- One step leaves only the assumption. -/
example : detour.Step (.var .zero) := .beta ..

/-!
A step can make a proof longer, since `A` may have been used many times. Still the steps come to an
end, in whatever order one makes them. This is **strong normalisation**, proved here for the terms
above, so for implication only.
-/

example {Γ : List (Formula ℕ)} {A : Formula ℕ} (t : Term Γ A) : t.StronglyNormalizing :=
  t.stronglyNormalizing

/-!
The library also has natural deduction for all connectives, and Hilbert systems, which have axioms
and only one rule. They derive the same formulas as the calculi above (`naturalDeduction_iff_g3i`,
`hilbert_iff_g3i`, and the same for classical logic). In a Hilbert system a theorem in which “and”
does not occur can be proved without the axioms for “and”, and the same holds for “or” and `⊥`. Only
the axioms for `⇒` are always allowed. This is the **separation theorem**, `hilbert_separation`.
-/

end ProofTheoryTest.Tour
