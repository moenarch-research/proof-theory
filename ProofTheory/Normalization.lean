/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Logic.Relation
public import ProofTheory.Hilbert

/-!
# Normalisation for the implicational fragment

The natural deductions that use only the two rules for implication are written as terms of the
simply typed lambda calculus. The formulas are the types. A formula that is not an implication
counts as a base type: there are no rules for it here.

* `Term Γ A`: derivations of `A` from the open assumptions `Γ`, without variable names. An
  assumption is given by its position in the list `Γ`.
* `Term.Step`: one step of reduction. It removes a detour, an introduction of an implication that is
  followed at once by its elimination, at any place in the derivation.
* `Term.stronglyNormalizing`: every sequence of steps comes to an end. The proof is Tait's, with
  sets of reducible terms.
* `Term.exists_normal`: every derivation can be reduced to a normal one.
* `Term.IsNormal.subformula_property`: in a normal derivation of `A` from `Γ` only subformulas of
  `A` and of formulas in `Γ` occur.
* `nonempty_term_iff_hilbert`, `nonempty_term_iff_g3i`: what the terms derive.

## References

* W. W. Tait, *Intensional interpretations of functionals of finite type I*, Journal of Symbolic
  Logic 32 (1967)
* J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989
-/

@[expose] public section

namespace ProofTheory

open Formula

universe u

variable {α : Type u}

/-- The positions in the list `Γ` at which the formula `A` stands. -/
inductive Var : List (Formula α) → Formula α → Type u
  /-- the first position -/
  | zero {Γ : List (Formula α)} {A : Formula α} : Var (A :: Γ) A
  /-- a position in the rest of the list -/
  | succ {Γ : List (Formula α)} {A B : Formula α} : Var Γ A → Var (B :: Γ) A

theorem Var.mem {Γ : List (Formula α)} {A : Formula α} (x : Var Γ A) : A ∈ Γ := by
  induction x with
  | zero => exact List.mem_cons_self
  | succ _ ih => exact List.mem_cons_of_mem _ ih

/-- There is a position for `A` in `Γ` iff `A` belongs to `Γ`. -/
theorem nonempty_var_iff {Γ : List (Formula α)} {A : Formula α} : Nonempty (Var Γ A) ↔ A ∈ Γ := by
  refine ⟨fun ⟨x⟩ => x.mem, fun h => ?_⟩
  induction Γ with
  | nil => cases h
  | cons B Γ ih =>
    rcases List.mem_cons.1 h with rfl | h
    exacts [⟨.zero⟩, (ih h).map .succ]

/-- Derivations of the formula `A` from the open assumptions `Γ` with the rules for implication. -/
inductive Term : List (Formula α) → Formula α → Type u
  /-- an open assumption -/
  | var {Γ : List (Formula α)} {A : Formula α} : Var Γ A → Term Γ A
  /-- introduction of an implication: the first assumption is discharged -/
  | lam {Γ : List (Formula α)} {A B : Formula α} : Term (A :: Γ) B → Term Γ (A ⇒ B)
  /-- elimination of an implication: modus ponens -/
  | app {Γ : List (Formula α)} {A B : Formula α} : Term Γ (A ⇒ B) → Term Γ A → Term Γ B

namespace Term

variable {Γ Δ Θ : List (Formula α)} {A B C : Formula α}

/-! ### Renaming and substitution -/

/-- A renaming sends every position in `Γ` to a position in `Δ` with the same formula. -/
abbrev Ren (Γ Δ : List (Formula α)) : Type u := ∀ ⦃A⦄, Var Γ A → Var Δ A

/-- A substitution gives a derivation from `Δ` for every assumption in `Γ`. -/
abbrev Sub (Γ Δ : List (Formula α)) : Type u := ∀ ⦃A⦄, Var Γ A → Term Δ A

/-- A renaming under a discharged assumption. -/
def Ren.lift (ρ : Ren Γ Δ) : Ren (B :: Γ) (B :: Δ)
  | _, .zero => .zero
  | _, .succ x => .succ (ρ x)

/-- Renames the open assumptions of a derivation. -/
def rename : {Γ Δ : List (Formula α)} → {A : Formula α} → Ren Γ Δ → Term Γ A → Term Δ A
  | _, _, _, ρ, var x => var (ρ x)
  | _, _, _, ρ, lam t => lam (t.rename ρ.lift)
  | _, _, _, ρ, app t s => app (t.rename ρ) (s.rename ρ)

/-- A substitution under a discharged assumption. -/
def Sub.lift (σ : Sub Γ Δ) : Sub (B :: Γ) (B :: Δ)
  | _, .zero => var .zero
  | _, .succ x => (σ x).rename fun _ => .succ

/-- Puts derivations in the place of the open assumptions. -/
def subst : {Γ Δ : List (Formula α)} → {A : Formula α} → Sub Γ Δ → Term Γ A → Term Δ A
  | _, _, _, σ, var x => σ x
  | _, _, _, σ, lam t => lam (t.subst σ.lift)
  | _, _, _, σ, app t s => app (t.subst σ) (s.subst σ)

/-- A substitution with a derivation for one more assumption. -/
def Sub.cons (s : Term Δ B) (σ : Sub Γ Δ) : Sub (B :: Γ) Δ
  | _, .zero => s
  | _, .succ x => σ x

/-- Puts the derivation `s` in the place of the first assumption of `t`. -/
def inst (t : Term (B :: Γ) A) (s : Term Γ B) : Term Γ A :=
  t.subst (Sub.cons s fun _ => var)

theorem rename_rename (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (t : Term Γ A) :
    (t.rename ρ).rename ρ' = t.rename fun _ x => ρ' (ρ x) := by
  induction t generalizing Δ Θ with
  | var => rfl
  | lam t ih =>
    simp only [rename, ih]
    congr 2
    funext _ x
    cases x <;> rfl
  | app _ _ ih ih' => simp only [rename, ih, ih']

theorem subst_rename (ρ : Ren Γ Δ) (σ : Sub Δ Θ) (t : Term Γ A) :
    (t.rename ρ).subst σ = t.subst fun _ x => σ (ρ x) := by
  induction t generalizing Δ Θ with
  | var => rfl
  | lam t ih =>
    simp only [rename, subst, ih]
    congr 2
    funext _ x
    cases x <;> rfl
  | app _ _ ih ih' => simp only [rename, subst, ih, ih']

theorem rename_subst (σ : Sub Γ Δ) (ρ : Ren Δ Θ) (t : Term Γ A) :
    (t.subst σ).rename ρ = t.subst fun _ x => (σ x).rename ρ := by
  induction t generalizing Δ Θ with
  | var => rfl
  | lam t ih =>
    simp only [rename, subst, ih]
    congr 2
    funext _ x
    cases x with
    | zero => rfl
    | succ x => simp only [Sub.lift, rename_rename]; rfl
  | app _ _ ih ih' => simp only [rename, subst, ih, ih']

/-- Two substitutions one after the other are one substitution. -/
theorem subst_subst (σ : Sub Γ Δ) (τ : Sub Δ Θ) (t : Term Γ A) :
    (t.subst σ).subst τ = t.subst fun _ x => (σ x).subst τ := by
  induction t generalizing Δ Θ with
  | var => rfl
  | lam t ih =>
    simp only [subst, ih]
    congr 2
    funext _ x
    cases x with
    | zero => rfl
    | succ x => simp only [Sub.lift, subst_rename, rename_subst]
  | app _ _ ih ih' => simp only [subst, ih, ih']

/-- To put every assumption in its own place changes nothing. -/
theorem subst_var (t : Term Γ A) : t.subst (fun _ => var) = t := by
  induction t with
  | var => rfl
  | lam t ih =>
    simp only [subst]
    conv_rhs => rw [← ih]
    congr 2
    funext _ x
    cases x <;> rfl
  | app _ _ ih ih' => simp only [subst, ih, ih']

theorem rename_inst (ρ : Ren Γ Δ) (t : Term (B :: Γ) A) (s : Term Γ B) :
    (t.inst s).rename ρ = (t.rename ρ.lift).inst (s.rename ρ) := by
  simp only [inst, rename_subst, subst_rename]
  congr 1
  funext _ x
  cases x <;> rfl

theorem inst_subst_lift (σ : Sub Γ Δ) (t : Term (B :: Γ) A) (s : Term Δ B) :
    (t.subst σ.lift).inst s = t.subst (Sub.cons s σ) := by
  simp only [inst, subst_subst]
  congr 1
  funext _ x
  cases x with
  | zero => rfl
  | succ x => exact (subst_rename ..).trans (subst_var _)

/-! ### Reduction -/

/-- `Step t s`: the derivation `s` comes from `t` by the removal of one detour. -/
inductive Step : {Γ : List (Formula α)} → {A : Formula α} → Term Γ A → Term Γ A → Prop
  /-- an implication is introduced and then eliminated: put the derivation of `A` in the place of
  the discharged assumption -/
  | beta {Γ : List (Formula α)} {A B : Formula α} (t : Term (A :: Γ) B) (s : Term Γ A) :
      Step (app (lam t) s) (t.inst s)
  /-- a step under an introduction -/
  | lam {Γ : List (Formula α)} {A B : Formula α} {t t' : Term (A :: Γ) B} :
      Step t t' → Step (lam t) (lam t')
  /-- a step in the derivation of the implication -/
  | appL {Γ : List (Formula α)} {A B : Formula α} {t t' : Term Γ (A ⇒ B)} (s : Term Γ A) :
      Step t t' → Step (app t s) (app t' s)
  /-- a step in the derivation of the antecedent -/
  | appR {Γ : List (Formula α)} {A B : Formula α} (t : Term Γ (A ⇒ B)) {s s' : Term Γ A} :
      Step s s' → Step (app t s) (app t s')

/-- A derivation is normal if no step is possible. -/
def IsNormal (t : Term Γ A) : Prop := ∀ s, ¬ Step t s

/-- A derivation is strongly normalising if every sequence of steps from it comes to an end. -/
def StronglyNormalizing (t : Term Γ A) : Prop := Acc (fun s t => Step t s) t

/-- A step stays a step when the assumptions are renamed. -/
theorem Step.rename (ρ : Ren Γ Δ) {t s : Term Γ A} (h : Step t s) :
    Step (t.rename ρ) (s.rename ρ) := by
  induction h generalizing Δ with
  | beta t s => rw [rename_inst]; exact .beta ..
  | lam _ ih => exact .lam (ih _)
  | appL _ _ ih => exact .appL _ (ih _)
  | appR _ _ ih => exact .appR _ (ih _)

/-- A step stays a step when derivations are put in the place of the assumptions. -/
theorem Step.subst (σ : Sub Γ Δ) {t s : Term Γ A} (h : Step t s) :
    Step (t.subst σ) (s.subst σ) := by
  induction h generalizing Δ with
  | beta t s =>
    have : (t.inst s).subst σ = (t.subst σ.lift).inst (s.subst σ) := by
      rw [inst_subst_lift, inst, subst_subst]
      congr 1
      funext _ x
      cases x <;> rfl
    rw [this]
    exact .beta ..
  | lam _ ih => exact .lam (ih _)
  | appL _ _ ih => exact .appL _ (ih _)
  | appR _ _ ih => exact .appR _ (ih _)

/-- A step of a renamed derivation comes from a step of the derivation. -/
theorem Step.of_rename (ρ : Ren Γ Δ) {t : Term Γ A} {s : Term Δ A} (h : Step (t.rename ρ) s) :
    ∃ t', Step t t' ∧ s = t'.rename ρ := by
  induction t generalizing Δ with
  | var => cases h
  | lam t ih =>
    cases h with
    | lam h => obtain ⟨t', h', rfl⟩ := ih _ h; exact ⟨_, .lam h', rfl⟩
  | app t s ih ih' =>
    generalize ht : t.rename ρ = u at h
    simp only [Term.rename, ht] at h
    cases h with
    | beta u _ =>
      cases t with
      | var => cases ht
      | app => cases ht
      | lam t => cases ht; exact ⟨_, .beta .., (rename_inst ..).symm⟩
    | appL _ h => subst ht; obtain ⟨t', h', rfl⟩ := ih _ h; exact ⟨_, .appL _ h', rfl⟩
    | appR _ h => subst ht; obtain ⟨t', h', rfl⟩ := ih' _ h; exact ⟨_, .appR _ h', rfl⟩

theorem StronglyNormalizing.of_rename (ρ : Ren Γ Δ) {t : Term Γ A}
    (h : StronglyNormalizing (t.rename ρ)) : StronglyNormalizing t := by
  generalize hs : t.rename ρ = s at h
  induction h generalizing t with
  | intro s _ ih => subst hs; exact ⟨_, fun t' h => ih _ (h.rename ρ) rfl⟩

/-- Renaming the assumptions keeps strong normalisation. -/
theorem StronglyNormalizing.rename (ρ : Ren Γ Δ) {t : Term Γ A} (h : StronglyNormalizing t) :
    StronglyNormalizing (t.rename ρ) := by
  induction h with
  | intro t _ ih =>
    refine ⟨_, fun s hs => ?_⟩
    obtain ⟨t', hs', rfl⟩ := hs.of_rename
    exact ih _ hs'

theorem StronglyNormalizing.of_app {t : Term Γ (A ⇒ B)} {s : Term Γ A}
    (h : StronglyNormalizing (app t s)) : StronglyNormalizing t := by
  generalize hu : app t s = u at h
  induction h generalizing t with
  | intro u _ ih => subst hu; exact ⟨_, fun t' h => ih _ (.appL _ h) rfl⟩

/-! ### Reducible derivations -/

/-- The reducible derivations, by recursion on the formula. A derivation of an implication is
reducible if it gives reducible results for reducible arguments, also under more assumptions. For
all other formulas reducible means strongly normalising. -/
def Reducible : (A : Formula α) → {Γ : List (Formula α)} → Term Γ A → Prop
  | A ⇒ B, Γ, t => ∀ ⦃Δ⦄ (ρ : Ren Γ Δ) (s : Term Δ A), Reducible A s →
      Reducible B (app (t.rename ρ) s)
  | atom _, _, t | bot, _, t | _ ⋏ _, _, t | _ ⋎ _, _, t => StronglyNormalizing t

/-- A derivation is neutral if it does not end with an introduction. -/
def IsNeutral : {Γ : List (Formula α)} → {A : Formula α} → Term Γ A → Prop
  | _, _, lam _ => False
  | _, _, var _ | _, _, app _ _ => True

theorem IsNeutral.rename (ρ : Ren Γ Δ) {t : Term Γ A} (h : t.IsNeutral) :
    (t.rename ρ).IsNeutral := by
  cases t <;> trivial

/-- The three properties of reducible derivations: they are strongly normalising, they are closed
under steps, and a neutral derivation is reducible if all its results are. -/
private theorem reducible_properties (A : Formula α) :
    (∀ {Γ} {t : Term Γ A}, Reducible A t → StronglyNormalizing t) ∧
      (∀ {Γ} {t s : Term Γ A}, Reducible A t → Step t s → Reducible A s) ∧
      ∀ {Γ} {t : Term Γ A}, t.IsNeutral → (∀ s, Step t s → Reducible A s) → Reducible A t := by
  induction A with
  | atom | bot | and | or => exact ⟨id, fun h h' => h.inv h', fun _ h => ⟨_, h⟩⟩
  | imp A B ihA ihB =>
    refine ⟨fun {Γ t} h => ?_, fun h hs Δ ρ u hu => ?_, fun {Γ t} hn h Δ ρ u hu => ?_⟩
    · have hv : Reducible A (var .zero : Term (A :: Γ) A) := ihA.2.2 trivial nofun
      exact ((ihB.1 (h (fun _ => .succ) _ hv)).of_app).of_rename
    · exact ihB.2.1 (h ρ u hu) (.appL _ (hs.rename ρ))
    · have hu' := ihA.1 hu
      induction hu' with
      | intro u _ ih =>
        refine ihB.2.2 trivial fun s hs => ?_
        generalize ht : t.rename ρ = t' at hs
        cases hs with
        | beta =>
          have := hn.rename ρ
          rw [ht] at this
          exact this.elim
        | appL _ hs =>
          subst ht
          obtain ⟨t', hs', rfl⟩ := hs.of_rename
          exact h _ hs' ρ u hu
        | appR _ hs => subst ht; exact ih _ hs (ihA.2.1 hu hs)

private theorem Reducible.rename (ρ : Ren Γ Δ) {t : Term Γ A} (h : Reducible A t) :
    Reducible A (t.rename ρ) := by
  match A with
  | A ⇒ B =>
    intro Θ ρ' s hs
    rw [rename_rename]
    exact h _ s hs
  | atom _ | bot | _ ⋏ _ | _ ⋎ _ => exact StronglyNormalizing.rename ρ h

/-- An introduction is reducible if its body is reducible for all reducible arguments. -/
private theorem reducible_beta {t : Term (A :: Γ) B} {s : Term Γ A} (hs : Reducible A s)
    (ht : ∀ s, Reducible A s → Reducible B (t.inst s)) (hSN : StronglyNormalizing t) :
    Reducible B (app (lam t) s) := by
  obtain ⟨sA, cA, -⟩ := reducible_properties A
  obtain ⟨sB, cB, nB⟩ := reducible_properties B
  induction hSN generalizing s with
  | intro t _ iht =>
    have hs' := sA hs
    induction hs' with
    | intro s _ ihs =>
      refine nB trivial fun u hu => ?_
      cases hu with
      | beta => exact ht s hs
      | appL _ h =>
        cases h with
        | lam h => exact iht _ h hs fun s hs => cB (ht s hs) (h.subst _)
      | appR _ h => exact ihs _ h (cA hs h)

/-- Under a substitution with reducible derivations every derivation becomes reducible. -/
private theorem reducible_subst (t : Term Γ A) (σ : Sub Γ Δ)
    (hσ : ∀ ⦃B⦄ (x : Var Γ B), Reducible B (σ x)) : Reducible A (t.subst σ) := by
  induction t generalizing Δ with
  | var x => exact hσ x
  | app t s ih ih' =>
    have := ih σ hσ (fun _ x => x) _ (ih' σ hσ)
    rwa [show (t.subst σ).rename (fun _ x => x) = t.subst σ by
      rw [← subst_var ((t.subst σ).rename _), subst_rename, subst_var]] at this
  | @lam Γ A B t ih =>
    intro Θ ρ s hs
    have h : ((t.subst σ.lift).rename ρ.lift) =
        t.subst (Sub.lift fun _ x => (σ x).rename ρ) := by
      rw [rename_subst]
      congr 1
      funext _ x
      cases x with
      | zero => rfl
      | succ x => simp only [Sub.lift, rename_rename]; rfl
    simp only [subst, Term.rename, h]
    have hσ' ⦃B⦄ (x : Var Γ B) : Reducible B ((σ x).rename ρ) := (hσ x).rename ρ
    refine reducible_beta hs (fun s hs => ?_) ((reducible_properties B).1 (ih _ fun C x => ?_))
    · rw [inst_subst_lift]
      refine ih _ fun C x => ?_
      cases x with
      | zero => exact hs
      | succ x => exact hσ' x
    · cases x with
      | zero => exact (reducible_properties _).2.2 trivial nofun
      | succ x => exact (hσ' x).rename _

/-- **Strong normalisation.** Every sequence of reduction steps comes to an end. -/
theorem stronglyNormalizing (t : Term Γ A) : t.StronglyNormalizing := by
  rw [← t.subst_var]
  exact (reducible_properties A).1
    (reducible_subst t _ fun _ _ => (reducible_properties _).2.2 trivial nofun)

/-- **Normalisation.** Every derivation can be reduced to a normal one. -/
theorem exists_normal (t : Term Γ A) : ∃ s, Relation.ReflTransGen Step t s ∧ s.IsNormal := by
  induction t.stronglyNormalizing with
  | intro t _ ih =>
    by_cases h : t.IsNormal
    · exact ⟨t, .refl, h⟩
    · simp only [IsNormal, not_forall, not_not] at h
      obtain ⟨s, hs⟩ := h
      obtain ⟨u, hu, hn⟩ := ih s hs
      exact ⟨u, .head hs hu, hn⟩

/-! ### Normal derivations -/

/-- The formulas that are derived somewhere in a derivation. -/
def formulas : {Γ : List (Formula α)} → {A : Formula α} → Term Γ A → Set (Formula α)
  | _, A, var _ => {A}
  | _, _, lam (A := A) (B := B) t => insert (A ⇒ B) t.formulas
  | _, B, app t s => insert B (t.formulas ∪ s.formulas)

/-- What occurs in a normal derivation. If it is neutral, it uses only subformulas of the
assumptions. -/
private theorem IsNormal.key {t : Term Γ A} (h : t.IsNormal) :
    (∀ B ∈ t.formulas, ∃ C ∈ A :: Γ, B.Subformula C) ∧
      (t.IsNeutral → (∃ C ∈ Γ, A.Subformula C) ∧ ∀ B ∈ t.formulas, ∃ C ∈ Γ, B.Subformula C) := by
  induction t with
  | @var Γ A x =>
    have : ∃ C ∈ Γ, A.Subformula C := ⟨A, x.mem, .refl A⟩
    exact ⟨by simpa [formulas] using .inl (.refl A), fun _ => ⟨this, by simpa [formulas]⟩⟩
  | @lam Γ A B t ih =>
    refine ⟨?_, False.elim⟩
    have ih := (ih fun s hs => h _ (.lam hs)).1
    simp only [formulas, Set.mem_insert_iff, forall_eq_or_imp, List.mem_cons, exists_eq_or_imp,
      Subformula, true_or, true_and] at ih ⊢
    intro C hC
    rcases ih C hC with h | h | h
    exacts [.inl (.inr (.inr h)), .inl (.inr (.inl h)), .inr h]
  | @app Γ A B t s ih ih' =>
    have hn : t.IsNeutral := by
      cases t with
      | var | app => trivial
      | lam t => exact h _ (.beta ..)
    obtain ⟨⟨C, hC, hAB⟩, ht⟩ := (ih fun u hu => h _ (.appL _ hu)).2 hn
    have hs := (ih' fun u hu => h _ (.appR _ hu)).1
    have hA : A.Subformula C := Subformula.trans (B := A ⇒ B) (Or.inr (.inl (.refl A))) hAB
    have hB : B.Subformula C := Subformula.trans (B := A ⇒ B) (Or.inr (.inr (.refl B))) hAB
    have key : ∀ D ∈ (app t s).formulas, ∃ C ∈ Γ, D.Subformula C := by
      rintro D (rfl | hD | hD)
      · exact ⟨C, hC, hB⟩
      · exact ht D hD
      · obtain ⟨E, hE, hDE⟩ := hs D hD
        rcases List.mem_cons.1 hE with rfl | hE
        exacts [⟨C, hC, hDE.trans hA⟩, ⟨E, hE, hDE⟩]
    exact ⟨fun D hD => (key D hD).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩,
      fun _ => ⟨⟨C, hC, hB⟩, key⟩⟩

/-- **Subformula property** of normal derivations. Every formula in a normal derivation of `A` from
`Γ` is a subformula of `A` or of a formula in `Γ`. -/
theorem IsNormal.subformula_property {t : Term Γ A} (h : t.IsNormal) {B : Formula α}
    (hB : B ∈ t.formulas) : ∃ C ∈ A :: Γ, B.Subformula C :=
  h.key.1 B hB

/-- A normal derivation without open assumptions ends with an introduction. -/
theorem IsNormal.not_isNeutral {t : Term [] A} (h : t.IsNormal) : ¬ t.IsNeutral := fun hn => by
  obtain ⟨⟨_, hC, _⟩, -⟩ := h.key.2 hn
  cases hC

/-- **Consistency.** Without assumptions only implications can be derived. -/
theorem exists_eq_imp (t : Term [] A) : ∃ B C, A = (B ⇒ C) := by
  obtain ⟨s, -, hs⟩ := t.exists_normal
  cases s with
  | lam => exact ⟨_, _, rfl⟩
  | var x => cases x
  | app => exact (hs.not_isNeutral trivial).elim

end Term

/-! ### What the terms derive -/

section Derives

variable {Γ : List (Formula α)} {A : Formula α}

/-- The terms derive the same as the Hilbert system with the two schemes for implication. -/
theorem nonempty_term_iff_hilbert :
    Nonempty (Term Γ A) ↔ Hilbert (intAxioms {.imp}) {B | B ∈ Γ} A := by
  constructor
  · rintro ⟨t⟩
    induction t with
    | var x => exact .hyp x.mem
    | lam t ih => exact .deduction subset_rfl (ih.mono subset_rfl fun B hB => by simpa using hB)
    | app _ _ ih ih' => exact .mp ih ih'
  · intro h
    induction h with
    | ax h =>
      obtain ⟨_, rfl, h⟩ := h
      cases h with
      | k => exact ⟨.lam (.lam (.var (.succ .zero)))⟩
      | s => exact ⟨.lam (.lam (.lam (.app (.app (.var (.succ (.succ .zero))) (.var .zero))
          (.app (.var (.succ .zero)) (.var .zero)))))⟩
    | hyp h => exact (nonempty_var_iff.2 h).map .var
    | mp _ _ ih ih' => exact ih.elim fun t => ih'.elim fun s => ⟨.app t s⟩

/-- For formulas that are built from atoms with implication alone, the terms derive the same as the
whole intuitionistic calculus. This is a case of the separation theorem. -/
theorem nonempty_term_iff_g3i (hA : A.connectives ⊆ {.imp})
    (hΓ : ∀ B ∈ Γ, B.connectives ⊆ {.imp}) :
    Nonempty (Term Γ A) ↔ G3i.Derivable (Γ : Multiset (Formula α)) A := by
  rw [nonempty_term_iff_hilbert]
  refine ⟨fun h => hilbert_iff_g3i.1 (h.mono (intAxioms_mono (Set.subset_univ _)) subset_rfl),
    fun h => ?_⟩
  refine (hilbert_separation (hilbert_iff_g3i.2 h)).mono (intAxioms_mono ?_) subset_rfl
  refine Set.insert_subset rfl (Set.union_subset hA (Set.iUnion₂_subset fun B hB => ?_))
  exact hΓ B hB

end Derives

end ProofTheory
