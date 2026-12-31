/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ProofTheory

/-!
# Exhaustive checks of the two proof searches

All formulas over two atoms and falsity with at most three connectives are run through both
searches.

* The classical search is compared with truth tables.
* The intuitionistic search is compared with truth in finite Kripke models, and the number of
  derivable formulas with that of a separate program, a different search written in Python.

The checks with `decide` are done by the kernel. The checks with `#guard` are larger: they are
evaluated, and the kernel does not check them.
-/

namespace ProofTheory.Exhaustive

open Formula

/-- All conjunctions, disjunctions and implications with parts from two lists. -/
def pairs (l l' : List (Formula ℕ)) : List (Formula ℕ) :=
  l.flatMap fun A => l'.flatMap fun B => [A ⋏ B, A ⋎ B, A ⇒ B]

/-- The formulas over the atoms `0`, `1` and falsity without connectives. -/
def formulas0 : List (Formula ℕ) := [atom 0, atom 1, bot]

/-- The formulas over the atoms `0`, `1` and falsity with one connective. -/
def formulas1 : List (Formula ℕ) := pairs formulas0 formulas0

/-- The formulas over the atoms `0`, `1` and falsity with two connectives. -/
def formulas2 : List (Formula ℕ) := pairs formulas0 formulas1 ++ pairs formulas1 formulas0

/-- The formulas over the atoms `0`, `1` and falsity with three connectives. -/
def formulas3 : List (Formula ℕ) :=
  pairs formulas0 formulas2 ++ pairs formulas1 formulas1 ++ pairs formulas2 formulas0

/-- The truth value of a formula for given values of the atoms `0` and `1`. -/
def value (x y : Bool) : Formula ℕ → Bool
  | atom p => if p = 0 then x else y
  | bot => false
  | A ⋏ B => value x y A && value x y B
  | A ⋎ B => value x y A || value x y B
  | A ⇒ B => !value x y A || value x y B

/-- Truth under all four valuations. -/
def tautology (A : Formula ℕ) : Bool :=
  value true true A && value true false A && value false true A && value false false A

/-- A finite Kripke model: `up i` are the worlds above `i`, with `i` itself, and `v i p` says that
the atom `p` is true at `i`. -/
structure Model where
  /-- the worlds above a world -/
  up : List (List ℕ)
  /-- the atoms that are true at a world -/
  v : List (List ℕ)

/-- Truth at a world of a Kripke model. -/
def Model.holds (M : Model) : ℕ → Formula ℕ → Bool
  | i, atom p => (M.v.getD i []).contains p
  | _, bot => false
  | i, A ⋏ B => M.holds i A && M.holds i B
  | i, A ⋎ B => M.holds i A || M.holds i B
  | i, A ⇒ B => (M.up.getD i []).all fun j => !M.holds j A || M.holds j B

/-- The atoms stay true above a world. -/
def Model.persistent (M : Model) : Bool :=
  (M.up.zip M.v).all fun x => x.1.all fun j => x.2.all fun p => (M.v.getD j []).contains p

/-- All lists of length `n` with members from `l`. -/
def words {β : Type} (l : List β) : ℕ → List (List β)
  | 0 => [[]]
  | n + 1 => l.flatMap fun b => (words l n).map (b :: ·)

/-- All persistent models for the atoms `0` and `1` on some frames with a least world `0`: a point,
a chain of two, a chain of three, a fork, a fork with a longer branch, and a fork with three
branches. -/
def models : List Model :=
  [[[0]], [[0, 1], [1]], [[0, 1, 2], [1, 2], [2]], [[0, 1, 2], [1], [2]],
    [[0, 1, 2, 3], [1], [2, 3], [3]], [[0, 1, 2, 3], [1], [2], [3]]].flatMap fun up =>
      ((words [[], [0], [1], [0, 1]] up.length).map (Model.mk up)).filter Model.persistent

/-- Truth at the least world of all these models. -/
def kripkeValid (A : Formula ℕ) : Bool := models.all fun M => M.holds 0 A

/-! ## Checked by the kernel -/

-- For the 30 formulas with at most one connective the classical calculus derives the tautologies.
example : ∀ A ∈ formulas0 ++ formulas1, G3c.Derivable 0 {A} ↔ tautology A = true := by decide

-- For these formulas both calculi agree.
example : ∀ A ∈ formulas0 ++ formulas1, G3i.Derivable 0 A ↔ G3c.Derivable 0 {A} := by decide

-- Double negation: the two calculi derive the same negated formulas (Glivenko).
example : ∀ A ∈ formulas1, G3i.Derivable 0 (∼∼A) ↔ G3c.Derivable 0 {A} := by decide

/-! ## Evaluated -/

#guard formulas2.length = 486
#guard formulas3.length = 10935

-- The classical search agrees with truth tables, and its countermodels are countermodels.
#guard (formulas2 ++ formulas3).all fun A =>
  match G3c.refute [] [A] with
  | none => tautology A
  | some v => !value (v.contains 0) (v.contains 1) A

-- The intuitionistic search agrees with truth in the Kripke models above.
#guard (formulas2 ++ formulas3).all fun A => G3i.search [] A = kripkeValid A

-- A step of the search without a choice, for a formula on the left with at most two connectives.
-- All premises are smaller in the weight, and all are derivable exactly if the sequent is.
#guard (formulas0 ++ formulas1 ++ formulas2).all fun A =>
  [[], [atom 0], [atom 1 ⇒ atom 0]].all fun Γ => formulas0.all fun G =>
    match G3i.reduce G Γ A with
    | none => true
    | some Γs => Γs.all (fun Γ' => G3i.listWeight Γ' < G3i.listWeight (A :: Γ)) &&
        Γs.all (fun Γ' => kripkeValid (Γ'.foldr imp G)) == kripkeValid ((A :: Γ).foldr imp G)

-- There is a step for every formula but an atom that is not the goal, an implication from an atom
-- that is not there, and an implication from an implication.
#guard (formulas0 ++ formulas1 ++ formulas2).all fun A => formulas0.all fun G =>
  (G3i.reduce G [atom 1] A).isNone ==
    match A with
    | atom p => atom p != G
    | atom p ⇒ _ => p != 1
    | (_ ⇒ _) ⇒ _ => true
    | _ => false

-- The number of derivable formulas, as counted by the separate program.
#guard formulas1.countP (G3i.search []) = 5
#guard formulas2.countP (G3i.search []) = 111
#guard formulas3.countP (G3i.search []) = 2734
#guard formulas2.countP (fun A => (G3c.refute [] [A]).isNone) = 119
#guard formulas3.countP (fun A => (G3c.refute [] [A]).isNone) = 2992

-- Glivenko's theorem on all formulas with two connectives.
#guard formulas2.all fun A => G3i.search [] (∼∼A) = (G3c.refute [] [A]).isNone

end ProofTheory.Exhaustive
