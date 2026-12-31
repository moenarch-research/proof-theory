/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProofTheory.Intuitionistic

/-!
# Proof search

Both calculi are decidable. The two procedures here are programs, and they are proved correct. They
can be run with `#eval` and used with `decide`.

* `G3c.refute`: applies the rules of `G3c` backwards until only atoms are left. The result is `none`
  if the sequent is derivable, and otherwise a list of atoms. The valuation that makes these atoms
  true and all others false makes everything on the left true and everything on the right false.
* `G3c.derivable_iff_valid`: soundness and completeness of `G3c` for classical valuations.
* `G3i.search`: decides derivability in `G3i`. Applied backwards, the rules of `G3i` need not come
  to an end, because the rule for an implication on the left repeats it. The search uses the rules
  of Dyckhoff's calculus without contraction instead, where an implication on the left is
  treated according to the form of its antecedent. Every premise of such a rule is smaller than
  its conclusion. Two details differ from Dyckhoff's rules: the premise `⊥ ⇒ B` is dropped, and
  for `(A₁ ⇒ A₂) ⇒ B` the first premise has `A₁` on the left and `A₂` on the right.
* `G3i.search_iff`: the search answers `true` if and only if the sequent is derivable in `G3i`.

## References

* R. Dyckhoff, *Contraction-free sequent calculi for intuitionistic logic*, Journal of Symbolic
  Logic 57 (1992)
* S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001
-/

@[expose] public section

namespace ProofTheory

open Formula

universe u

variable {α : Type u}

/-! ### Classical logic -/

namespace G3c

/-- The sum of the sizes of the formulas in a list. -/
def listSize (Γ : List (Formula α)) : ℕ :=
  (Γ.map size).sum

/-- Proof search in the classical calculus for `Γ, P ⇒ Δ, Q`, where `P` and `Q` are lists of atoms.
The first argument bounds the number of steps. The result is `none` if the sequent is derivable,
and otherwise the list of the atoms that are true in a countermodel. -/
def refuteAux [DecidableEq α] :
    ℕ → List (Formula α) → List (Formula α) → List α → List α → Option (List α)
  | 0, _, _, _, _ => none
  | n + 1, atom p :: Γ, Δ, P, Q => if p ∈ Q then none else refuteAux n Γ Δ (p :: P) Q
  | _ + 1, bot :: _, _, _, _ => none
  | n + 1, (A ⋏ B) :: Γ, Δ, P, Q => refuteAux n (A :: B :: Γ) Δ P Q
  | n + 1, (A ⋎ B) :: Γ, Δ, P, Q =>
    (refuteAux n (A :: Γ) Δ P Q).or (refuteAux n (B :: Γ) Δ P Q)
  | n + 1, (A ⇒ B) :: Γ, Δ, P, Q =>
    (refuteAux n Γ (A :: Δ) P Q).or (refuteAux n (B :: Γ) Δ P Q)
  | n + 1, [], atom p :: Δ, P, Q => if p ∈ P then none else refuteAux n [] Δ P (p :: Q)
  | n + 1, [], bot :: Δ, P, Q => refuteAux n [] Δ P Q
  | n + 1, [], (A ⋏ B) :: Δ, P, Q =>
    (refuteAux n [] (A :: Δ) P Q).or (refuteAux n [] (B :: Δ) P Q)
  | n + 1, [], (A ⋎ B) :: Δ, P, Q => refuteAux n [] (A :: B :: Δ) P Q
  | n + 1, [], (A ⇒ B) :: Δ, P, Q => refuteAux n [A] (B :: Δ) P Q
  | _ + 1, [], [], P, _ => some P

/-- Proof search in the classical calculus. The result is `none` if the sequent `Γ ⇒ Δ` is
derivable, and otherwise the list of the atoms that are true in a countermodel. -/
def refute [DecidableEq α] (Γ Δ : List (Formula α)) : Option (List α) :=
  refuteAux (listSize Γ + listSize Δ + 1) Γ Δ [] []

variable [DecidableEq α] {Γ Δ : List (Formula α)} {P Q v : List α} {n : ℕ}

private theorem refuteAux_none (hn : listSize Γ + listSize Δ < n) :
    refuteAux n Γ Δ P Q = none →
      Derivable ((Γ ++ P.map atom : List (Formula α)) : Multiset (Formula α))
        ((Δ ++ Q.map atom : List (Formula α)) : Multiset (Formula α)) := by
  fun_induction refuteAux n Γ Δ P Q with
  | case1 => omega
  | case2 n p Γ Δ P Q hp =>
    intro h
    exact ⟨0, .ax (p := p) (by simp) (by simp [hp])⟩
  | case3 n p Γ Δ P Q hp ih =>
    intro h
    refine (ih (by simp [listSize, size] at hn ⊢; omega) h).mono ?_ fun _ => id
    intro A hA
    simp at hA ⊢
    tauto
  | case4 => exact fun _ => .botL (by simp)
  | case5 n A B Γ Δ P Q ih =>
    intro h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ⊢
    exact Derivable.andL_iff.2 (ih (by simp [listSize, size] at hn ⊢; omega) h)
  | case6 n A B Γ Δ P Q ih ih' =>
    intro h
    rw [Option.or_eq_none_iff] at h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ih' ⊢
    exact Derivable.orL_iff.2 ⟨ih (by simp [listSize, size] at hn ⊢; omega) h.1,
      ih' (by simp [listSize, size] at hn ⊢; omega) h.2⟩
  | case7 n A B Γ Δ P Q ih ih' =>
    intro h
    rw [Option.or_eq_none_iff] at h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ih' ⊢
    exact Derivable.impL_iff.2 ⟨ih (by simp [listSize, size] at hn ⊢; omega) h.1,
      ih' (by simp [listSize, size] at hn ⊢; omega) h.2⟩
  | case8 n p Δ P Q hp => exact fun _ => ⟨0, .ax (p := p) (by simp [hp]) (by simp)⟩
  | case9 n p Δ P Q hp ih =>
    intro h
    refine (ih (by simp [listSize, size] at hn ⊢; omega) h).mono (fun _ => id) ?_
    intro A hA
    simp at hA ⊢
    tauto
  | case10 n Δ P Q ih =>
    intro h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ⊢
    exact Derivable.botR_iff.2 (ih (by simp [listSize, size] at hn ⊢; omega) h)
  | case11 n A B Δ P Q ih ih' =>
    intro h
    rw [Option.or_eq_none_iff] at h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ih' ⊢
    exact Derivable.andR_iff.2 ⟨ih (by simp [listSize, size] at hn ⊢; omega) h.1,
      ih' (by simp [listSize, size] at hn ⊢; omega) h.2⟩
  | case12 n A B Δ P Q ih =>
    intro h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ⊢
    exact Derivable.orR_iff.2 (ih (by simp [listSize, size] at hn ⊢; omega) h)
  | case13 n A B Δ P Q ih =>
    intro h
    simp only [List.cons_append, ← Multiset.cons_coe] at ih ⊢
    exact Derivable.impR_iff.2 (ih (by simp [listSize, size] at hn ⊢; omega) h)
  | case14 => simp

private theorem refuteAux_some (hPQ : ∀ p ∈ P, p ∉ Q) : refuteAux n Γ Δ P Q = some v →
    (∀ A ∈ Γ, A.eval (· ∈ v)) ∧ (∀ A ∈ Δ, ¬ A.eval (· ∈ v)) ∧ (∀ p ∈ P, p ∈ v) ∧
      ∀ p ∈ Q, p ∉ v := by
  fun_induction refuteAux n Γ Δ P Q with
  | case1 | case2 | case4 | case8 => simp
  | case3 _ _ _ _ _ _ _ ih =>
    intro h
    have := ih (by simpa [*] using hPQ) h
    simp_all [eval]
  | case9 n p Δ P Q hp ih =>
    intro h
    have := ih (fun q hq => by have := hPQ q hq; simp; grind) h
    simp_all [eval]
  | case5 _ _ _ _ _ _ _ ih | case10 _ _ _ _ ih | case12 _ _ _ _ _ _ ih
  | case13 _ _ _ _ _ _ ih =>
    intro h
    have := ih hPQ h
    simp_all [eval]
  | case6 _ _ _ _ _ _ _ ih ih' | case7 _ _ _ _ _ _ _ ih ih' | case11 _ _ _ _ _ _ ih ih' =>
    intro h
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · have := ih hPQ h
      simp_all [eval]
    · have := ih' hPQ h
      simp_all [eval]
  | case14 =>
    intro h
    cases h
    exact ⟨by simp, by simp, fun _ => id, fun p hq hp => hPQ p hp hq⟩

/-- If the search finds a list `v` of atoms, then the valuation that makes exactly these atoms true
is a countermodel. -/
theorem refute_eq_some (h : refute Γ Δ = some v) :
    (∀ A ∈ Γ, A.eval (· ∈ v)) ∧ ∀ A ∈ Δ, ¬ A.eval (· ∈ v) := by
  have := refuteAux_some (P := []) (Q := []) (by simp) h
  exact ⟨this.1, this.2.1⟩

/-- The search finds no countermodel iff the sequent is derivable. -/
theorem refute_eq_none_iff :
    refute Γ Δ = none ↔ Derivable (Γ : Multiset (Formula α)) (Δ : Multiset (Formula α)) := by
  refine ⟨fun h => by
    simpa using refuteAux_none (P := []) (Q := []) (Nat.lt_succ_self _) h, fun h => ?_⟩
  rw [Option.eq_none_iff_forall_ne_some]
  intro v hv
  obtain ⟨hΓ, hΔ⟩ := refute_eq_some hv
  obtain ⟨B, hB, hBv⟩ := h.sound hΓ
  exact hΔ B hB hBv

/-- It is decidable whether a sequent is derivable in the classical calculus. -/
instance decidableDerivable (Γ Δ : Multiset (Formula α)) : Decidable (Derivable Γ Δ) :=
  Quotient.recOnSubsingleton₂ Γ Δ fun _ _ => decidable_of_iff _ refute_eq_none_iff

omit [DecidableEq α] in
/-- **Soundness and completeness** of the cut-free classical calculus. A sequent is derivable iff
every valuation that makes all formulas on the left true makes a formula on the right true. -/
theorem derivable_iff_valid {Γ Δ : Multiset (Formula α)} : Derivable Γ Δ ↔
    ∀ v : α → Prop, (∀ A ∈ Γ, A.eval v) → ∃ B ∈ Δ, B.eval v := by
  refine ⟨fun h v hΓ => h.sound hΓ, fun h => ?_⟩
  classical
  induction Γ, Δ using Quotient.inductionOn₂ with | _ Γ Δ
  refine refute_eq_none_iff.1 (Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_)
  obtain ⟨hΓ, hΔ⟩ := refute_eq_some hv
  obtain ⟨B, hB, hBv⟩ := h _ hΓ
  exact hΔ B hB hBv

end G3c

/-! ### Intuitionistic logic -/

/-- All ways to take one element out of a list, together with the rest. -/
def splits {β : Type*} : List β → List (β × List β)
  | [] => []
  | b :: l => (b, l) :: (splits l).map fun x => (x.1, b :: x.2)

theorem coe_eq_cons_of_mem_splits {β : Type*} {l : List β} {x : β × List β} (h : x ∈ splits l) :
    (l : Multiset β) = x.1 ::ₘ (x.2 : Multiset β) := by
  induction l generalizing x with
  | nil => simp [splits] at h
  | cons b l ih =>
    rw [splits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · rfl
    · rw [← Multiset.cons_coe, ih hy, Multiset.cons_swap, Multiset.cons_coe]

theorem exists_mem_splits {β : Type*} {l : List β} {b : β} (h : b ∈ l) :
    ∃ l', (b, l') ∈ splits l := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨l, by simp [splits]⟩
    · obtain ⟨l', hl'⟩ := ih h
      exact ⟨c :: l', by simp [splits, hl']⟩

namespace G3i

/-- A weight for formulas. It is chosen so that every step of the proof search makes the sum of the
weights in a sequent smaller. -/
def weight : Formula α → ℕ
  | atom _ | bot => 2
  | A ⋏ B => weight A * weight B + weight A
  | A ⋎ B => weight A + weight B + 1
  | A ⇒ B => weight A * weight B + 1

theorem two_le_weight (A : Formula α) : 2 ≤ weight A := by
  induction A with
  | atom | bot => simp [weight]
  | and A B ihA ihB => simp only [weight]; nlinarith
  | or A B ihA ihB => simp only [weight]; omega
  | imp A B ihA ihB => simp only [weight]; nlinarith

/-- The sum of the weights of the formulas in a list. -/
def listWeight (Γ : List (Formula α)) : ℕ :=
  (Γ.map weight).sum

theorem listWeight_of_mem_splits {Γ : List (Formula α)} {x : Formula α × List (Formula α)}
    (h : x ∈ splits Γ) : listWeight Γ = weight x.1 + listWeight x.2 := by
  induction Γ generalizing x with
  | nil => simp [splits] at h
  | cons B Γ ih =>
    rw [splits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · simp [listWeight]
    · have := ih hy
      simp only [listWeight, List.map_cons, List.sum_cons] at this ⊢
      omega

private theorem weight_imp_imp (A B C : Formula α) :
    weight A + weight (B ⇒ C) + weight B ≤ weight ((A ⇒ B) ⇒ C) ∧
      weight C < weight ((A ⇒ B) ⇒ C) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (two_le_weight A)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (two_le_weight B)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (two_le_weight C)
  simp only [weight, ha, hb, hc]
  constructor <;> ring_nf <;>
    nlinarith [Nat.zero_le (a * b * c), Nat.zero_le (a * b), Nat.zero_le (a * c),
      Nat.zero_le (b * c)]

/-- The steps of the proof search for a formula `A` on the left that need no choice: `Γ` is the
rest of the left side and `G` the right side. The result are the left sides of the premises, or
`none` if there is no such step for `A`. -/
def reduce [DecidableEq α] (G : Formula α) (Γ : List (Formula α)) :
    Formula α → Option (List (List (Formula α)))
  | atom p => if G = atom p then some [] else none
  | bot => some []
  | A ⋏ B => some [A :: B :: Γ]
  | A ⋎ B => some [A :: Γ, B :: Γ]
  | atom p ⇒ B => if atom p ∈ Γ then some [B :: Γ] else none
  | bot ⇒ _ => some [Γ]
  | (A ⋏ B) ⇒ C => some [(A ⇒ B ⇒ C) :: Γ]
  | (A ⋎ B) ⇒ C => some [(A ⇒ C) :: (B ⇒ C) :: Γ]
  | (_ ⇒ _) ⇒ _ => none

/-- The two parts of a disjunction. For every other formula the list is empty. -/
def _root_.ProofTheory.Formula.disjuncts : Formula α → List (Formula α)
  | A ⋎ B => [A, B]
  | _ => []

/-- Proof search in intuitionistic logic for the sequent `Γ ⇒ G`. The first argument bounds the
depth. The steps without a choice come first. If there are none, then a part of a disjunction on the
right has to be chosen, or an implication `(A ⇒ B) ⇒ C` on the left. -/
def searchAux [DecidableEq α] : ℕ → List (Formula α) → Formula α → Bool
  | 0, _, _ => false
  | n + 1, Γ, A ⋏ B => searchAux n Γ A && searchAux n Γ B
  | n + 1, Γ, A ⇒ B => searchAux n (A :: Γ) B
  | n + 1, Γ, G =>
    match (splits Γ).findSome? fun x => reduce G x.2 x.1 with
    | some Γs => Γs.all fun Γ' => searchAux n Γ' G
    | none =>
      G.disjuncts.any (searchAux n Γ) ||
      (splits Γ).any fun x =>
        match x.1 with
        | (A ⇒ B) ⇒ C => searchAux n (A :: (B ⇒ C) :: x.2) B && searchAux n (C :: x.2) G
        | _ => false

/-- Proof search in intuitionistic logic: decides whether the sequent `Γ ⇒ G` is derivable. -/
def search [DecidableEq α] (Γ : List (Formula α)) (G : Formula α) : Bool :=
  searchAux (listWeight Γ + weight G + 1) Γ G

/-! #### The steps are correct for G3i -/

section Steps

variable {Γ : Multiset (Formula α)} {A B C D G : Formula α} {p : α}

namespace Derivable

/-- A formula on the left can be replaced by an equivalent one. -/
private theorem congr (h : Derivable {A} B) (h' : Derivable {B} A) :
    Derivable (A ::ₘ Γ) G ↔ Derivable (B ::ₘ Γ) G := by
  have key {A B : Formula α} (h : Derivable {A} B) (hG : Derivable (B ::ₘ Γ) G) :
      Derivable (A ::ₘ Γ) G :=
    (h.mono (by simp)).cut (hG.mono (Multiset.cons_subset_cons (Multiset.subset_cons ..)))
  exact ⟨key h', key h⟩

private theorem impL_atom (hp : atom p ∈ Γ) :
    Derivable ((atom p ⇒ B) ::ₘ Γ) G ↔ Derivable (B ::ₘ Γ) G :=
  ⟨impL_inv₂, impL (.identity (by simp [hp]))⟩

private theorem impL_bot : Derivable ((bot ⇒ B) ::ₘ Γ) G ↔ Derivable Γ G :=
  ⟨cut (impR_iff.2 (.botL (by simp))), .weaken _⟩

private theorem impL_and :
    Derivable (((A ⋏ B) ⇒ C) ::ₘ Γ) G ↔ Derivable ((A ⇒ B ⇒ C) ::ₘ Γ) G := by
  refine congr (impR_iff.2 (impR_iff.2 ?_)) (impR_iff.2 (andL_iff.2 ?_))
  · exact mp (A := A ⋏ B) (.identity (by simp))
      (andR_iff.2 ⟨.identity (by simp), .identity (by simp)⟩)
  · exact mp (A := B) (mp (A := A) (.identity (by simp)) (.identity (by simp)))
      (.identity (by simp))

private theorem impL_or :
    Derivable (((A ⋎ B) ⇒ C) ::ₘ Γ) G ↔ Derivable ((A ⇒ C) ::ₘ (B ⇒ C) ::ₘ Γ) G := by
  rw [← andL_iff]
  refine congr (andR_iff.2 ⟨impR_iff.2 ?_, impR_iff.2 ?_⟩) (impR_iff.2 (orL_iff.2 ⟨?_, ?_⟩))
  · exact mp (A := A ⋎ B) (.identity (by simp)) (orR₁ (.identity (by simp)))
  · exact mp (A := A ⋎ B) (.identity (by simp)) (orR₂ (.identity (by simp)))
  · refine mono (Γ := ((A ⇒ C) ⋏ (B ⇒ C)) ::ₘ {A}) (andL_iff.2 ?_) (by simp)
    exact mp (A := A) (.identity (by simp)) (.identity (by simp))
  · refine mono (Γ := ((A ⇒ C) ⋏ (B ⇒ C)) ::ₘ {B}) (andL_iff.2 ?_) (by simp)
    exact mp (A := B) (.identity (by simp)) (.identity (by simp))

private theorem impL_imp : Derivable (((A ⇒ B) ⇒ C) ::ₘ Γ) (A ⇒ B) ↔
    Derivable (A ::ₘ (B ⇒ C) ::ₘ Γ) B := by
  rw [impR_iff]
  constructor <;> intro h
  · refine cut (A := (A ⇒ B) ⇒ C) (impR_iff.2 ?_) (h.mono ?_)
    · exact mp (A := B) (.identity (by simp))
        (mp (A := A) (.identity (by simp)) (.identity (by simp)))
    · intro D; simp only [Multiset.mem_cons]; tauto
  · refine cut (A := B ⇒ C) (impR_iff.2 ?_) (h.mono ?_)
    · exact mp (A := A ⇒ B) (.identity (by simp)) (impR_iff.2 (.identity (by simp)))
    · intro D; simp only [Multiset.mem_cons]; tauto

end Derivable

/-- The steps that need no choice are correct, and their premises are smaller. -/
private theorem reduce_spec [DecidableEq α] {Γ : List (Formula α)} {Γs : List (List (Formula α))}
    (h : reduce G Γ A = some Γs) :
    (Derivable (A ::ₘ (Γ : Multiset (Formula α))) G ↔
      ∀ Γ' ∈ Γs, Derivable (Γ' : Multiset (Formula α)) G) ∧
      ∀ Γ' ∈ Γs, listWeight Γ' < weight A + listWeight Γ := by
  have hw := @two_le_weight α
  match A with
  | atom p =>
    simp only [reduce] at h
    split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst_vars
    exact ⟨by simpa using ⟨0, .ax (by simp)⟩, by simp⟩
  | bot => cases h; exact ⟨by simpa using .botL (by simp), by simp⟩
  | A ⋏ B =>
    cases h
    refine ⟨by simpa [← Multiset.cons_coe] using Derivable.andL_iff, ?_⟩
    simp only [List.mem_singleton, forall_eq, listWeight, List.map_cons, List.sum_cons, weight]
    nlinarith [hw A, hw B]
  | A ⋎ B =>
    cases h
    refine ⟨by simpa [← Multiset.cons_coe] using Derivable.orL_iff, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, listWeight,
      List.map_cons, List.sum_cons, weight]
    exact ⟨by linarith [hw B], by linarith [hw A]⟩
  | atom p ⇒ B =>
    simp only [reduce] at h
    split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    refine ⟨by
      simpa [← Multiset.cons_coe] using Derivable.impL_atom (Multiset.mem_coe.2 ‹_›), ?_⟩
    simp only [List.mem_singleton, forall_eq, listWeight, List.map_cons, List.sum_cons, weight]
    omega
  | bot ⇒ B =>
    cases h
    refine ⟨by simpa [← Multiset.cons_coe] using Derivable.impL_bot, ?_⟩
    simp only [List.mem_singleton, forall_eq, listWeight, weight]
    omega
  | (A ⋏ B) ⇒ C =>
    cases h
    refine ⟨by simpa [← Multiset.cons_coe] using Derivable.impL_and, ?_⟩
    simp only [List.mem_singleton, forall_eq, listWeight, List.map_cons, List.sum_cons, weight]
    nlinarith [hw A, hw C]
  | (A ⋎ B) ⇒ C =>
    cases h
    refine ⟨by simpa [← Multiset.cons_coe] using Derivable.impL_or, ?_⟩
    simp only [List.mem_singleton, forall_eq, listWeight, List.map_cons, List.sum_cons, weight]
    nlinarith [hw A, hw B, hw C]
  | (_ ⇒ _) ⇒ _ => simp [reduce] at h

/-- No formula in `Γ` allows a step without a choice, except perhaps an atom. -/
private structure Irreducible (Γ : Multiset (Formula α)) : Prop where
  bot : bot ∉ Γ
  and : ∀ A B, A ⋏ B ∉ Γ
  or : ∀ A B, A ⋎ B ∉ Γ
  atom_imp : ∀ p B, (atom p ⇒ B) ∈ Γ → atom p ∉ Γ
  bot_imp : ∀ B, (Formula.bot ⇒ B) ∉ Γ
  and_imp : ∀ A B C, ((A ⋏ B) ⇒ C) ∉ Γ
  or_imp : ∀ A B C, ((A ⋎ B) ⇒ C) ∉ Γ

/-- If there is no step without a choice, then a derivation ends with the choice of a part of a
disjunction, or uses an implication `(A ⇒ B) ⇒ C` whose antecedent is derivable. -/
private theorem choice_of_irreducible {n : ℕ} (h : G3i n Γ G) (hΓ : Irreducible Γ)
    (hatom : ∀ q, G = atom q → atom q ∉ Γ) (hand : ∀ A B, G ≠ A ⋏ B)
    (himp : ∀ A B, G ≠ (A ⇒ B)) :
    (∃ A B, G = A ⋎ B ∧ (Derivable Γ A ∨ Derivable Γ B)) ∨
      ∃ A B C, ((A ⇒ B) ⇒ C) ∈ Γ ∧ Derivable Γ (A ⇒ B) := by
  induction h with
  | ax h => exact (hatom _ rfl h).elim
  | botL h => exact (hΓ.bot h).elim
  | andL => exact (hΓ.and _ _ (Multiset.mem_cons_self ..)).elim
  | orL => exact (hΓ.or _ _ (Multiset.mem_cons_self ..)).elim
  | andR => exact (hand _ _ rfl).elim
  | impR => exact (himp _ _ rfl).elim
  | orR₁ h => exact .inl ⟨_, _, rfl, .inl ⟨_, h⟩⟩
  | orR₂ h => exact .inl ⟨_, _, rfl, .inr ⟨_, h⟩⟩
  | @impL _ Γ A B _ h _ ih _ =>
    have hmem : (A ⇒ B) ∈ (A ⇒ B) ::ₘ Γ := Multiset.mem_cons_self ..
    match A with
    | atom p =>
      have hp := hΓ.atom_imp _ _ hmem
      rcases ih hΓ (fun q hq => by cases hq; exact hp) nofun nofun with ⟨_, _, ⟨⟩, _⟩ | h
      exact .inr h
    | bot => exact (hΓ.bot_imp _ hmem).elim
    | A ⋏ B => exact (hΓ.and_imp _ _ _ hmem).elim
    | A ⋎ B => exact (hΓ.or_imp _ _ _ hmem).elim
    | A ⇒ B => exact .inr ⟨_, _, _, hmem, _, h⟩

private theorem irreducible_of_reduce [DecidableEq α] {Γ : List (Formula α)}
    (h : ∀ x ∈ splits Γ, reduce G x.2 x.1 = none) :
    Irreducible (Γ : Multiset (Formula α)) ∧ ∀ q, G = atom q → atom q ∉ Γ := by
  have key {A : Formula α} (hA : A ∈ Γ) : ∃ Γ' : List (Formula α),
      (Γ : Multiset (Formula α)) = A ::ₘ Γ' ∧ reduce G Γ' A = none := by
    obtain ⟨Γ', hΓ'⟩ := exists_mem_splits hA
    exact ⟨Γ', coe_eq_cons_of_mem_splits hΓ', h _ hΓ'⟩
  refine ⟨⟨fun hA => ?_, fun A B hA => ?_, fun A B hA => ?_, fun p B hA hp => ?_, fun B hA => ?_,
    fun A B C hA => ?_, fun A B C hA => ?_⟩, fun q hq hA => ?_⟩ <;>
    obtain ⟨Γ', hΓ, hr⟩ := key hA <;> simp only [reduce, reduceCtorEq] at hr
  · rw [hΓ] at hp
    simp only [Multiset.mem_cons, reduceCtorEq, Multiset.mem_coe, false_or] at hp
    simp [hp] at hr
  · simp [hq] at hr

/-- With enough depth the proof search decides derivability. -/
private theorem searchAux_iff [DecidableEq α] {n : ℕ} {Γ : List (Formula α)}
    (hn : listWeight Γ + weight G < n) :
    searchAux n Γ G = true ↔ Derivable (Γ : Multiset (Formula α)) G := by
  induction n generalizing Γ G with
  | zero => omega
  | succ n ih =>
    have hw := @two_le_weight α
    have hcons (A : Formula α) (Γ) : listWeight (A :: Γ) = weight A + listWeight Γ := by
      simp [listWeight]
    by_cases hand : ∃ A B, G = A ⋏ B
    · obtain ⟨A, B, rfl⟩ := hand
      have : weight A + weight B < weight (A ⋏ B) := by
        simp only [weight]; nlinarith [hw A, hw B]
      rw [searchAux, Bool.and_eq_true, ih (by omega), ih (by omega), Derivable.andR_iff]
    by_cases himp : ∃ A B, G = (A ⇒ B)
    · obtain ⟨A, B, rfl⟩ := himp
      have : weight A + weight B < weight (A ⇒ B) := by
        simp only [weight]; nlinarith [hw A, hw B]
      rw [searchAux, ih (by rw [hcons]; omega), Derivable.impR_iff, Multiset.cons_coe]
    have hand' : ∀ A B, G ≠ A ⋏ B := fun A B h => hand ⟨A, B, h⟩
    have himp' : ∀ A B, G ≠ (A ⇒ B) := fun A B h => himp ⟨A, B, h⟩
    rw [searchAux]
    rotate_left
    · exact hand'
    · exact himp'
    split
    · -- There is a step without a choice.
      rename_i Γs hΓs
      obtain ⟨x, hx, hr⟩ := List.exists_of_findSome?_eq_some hΓs
      have hΓ := coe_eq_cons_of_mem_splits hx
      have hwΓ := listWeight_of_mem_splits hx
      obtain ⟨h₁, h₂⟩ := reduce_spec hr
      rw [hΓ, h₁, List.all_eq_true]
      exact forall₂_congr fun Γ' hΓ' => ih (by have := h₂ Γ' hΓ'; omega)
    · -- A choice is necessary.
      rename_i hnone
      rw [List.findSome?_eq_none_iff] at hnone
      obtain ⟨hirr, hatom⟩ := irreducible_of_reduce hnone
      have hchoice (A B C : Formula α) (Γ' : List (Formula α))
          (h : (((A ⇒ B) ⇒ C), Γ') ∈ splits Γ) :
          (searchAux n (A :: (B ⇒ C) :: Γ') B = true ↔
            Derivable (Γ : Multiset (Formula α)) (A ⇒ B)) ∧
          (searchAux n (C :: Γ') G = true ↔ Derivable (C ::ₘ (Γ' : Multiset (Formula α))) G) := by
        have hΓ := coe_eq_cons_of_mem_splits h
        have hwΓ := listWeight_of_mem_splits h
        dsimp only at hwΓ
        have := weight_imp_imp A B C
        rw [hΓ, Derivable.impL_imp, ih, ih, Multiset.cons_coe, Multiset.cons_coe, Multiset.cons_coe]
        · exact ⟨.rfl, .rfl⟩
        · rw [hcons]; omega
        · rw [hcons, hcons]; have := hw G; omega
      simp only [Bool.or_eq_true, List.any_eq_true]
      constructor
      · rintro (⟨D, hD, h⟩ | ⟨⟨D, Γ'⟩, hx, h⟩)
        · unfold Formula.disjuncts at hD
          split at hD
          · simp only [weight] at hn
            rcases List.mem_pair.1 hD with rfl | rfl
            exacts [.orR₁ ((ih (by omega)).1 h), .orR₂ ((ih (by omega)).1 h)]
          · cases hD
        · split at h
          · rename_i A B C hD
            cases hD
            rw [Bool.and_eq_true, (hchoice _ _ _ _ hx).1, (hchoice _ _ _ _ hx).2] at h
            rw [coe_eq_cons_of_mem_splits hx] at h ⊢
            exact Derivable.cut (A := C) (.mp (.identity (by simp)) h.1)
              (h.2.mono (Multiset.cons_subset_cons (Multiset.subset_cons ..)))
          · cases h
      · rintro ⟨m, h⟩
        rcases choice_of_irreducible h hirr hatom hand' himp' with
          ⟨A, B, rfl, h'⟩ | ⟨A, B, C, hmem, h'⟩
        · simp only [weight] at hn
          left
          simp only [Formula.disjuncts, List.mem_pair, exists_eq_or_imp, exists_eq_left]
          rwa [ih (by omega), ih (by omega)]
        · obtain ⟨Γ', hΓ'⟩ := exists_mem_splits hmem
          refine .inr ⟨_, hΓ', ?_⟩
          have hΓ := coe_eq_cons_of_mem_splits hΓ'
          simp only [Bool.and_eq_true]
          rw [(hchoice _ _ _ _ hΓ').1, (hchoice _ _ _ _ hΓ').2]
          exact ⟨h', Derivable.impL_inv₂ ⟨m, hΓ ▸ h⟩⟩

/-- **The proof search decides derivability** in the intuitionistic calculus. -/
theorem search_iff [DecidableEq α] {Γ : List (Formula α)} :
    search Γ G = true ↔ Derivable (Γ : Multiset (Formula α)) G :=
  searchAux_iff (Nat.lt_succ_self _)

/-- It is decidable whether a sequent is derivable in the intuitionistic calculus. -/
instance decidableDerivable [DecidableEq α] (Γ : Multiset (Formula α)) (G : Formula α) :
    Decidable (Derivable Γ G) :=
  Quotient.recOnSubsingleton Γ fun _ => decidable_of_iff _ search_iff

end Steps

end G3i

end ProofTheory
