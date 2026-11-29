import Mathlib

/-!
# Verification criterion for Smith remoteness

Source: https://arxiv.org/abs/2611.27343, Lemma 2.1, by Raúl Sánchez Galán and Yijie Xu.

At a winning position, remoteness is one plus the least even
option value. At a losing nonterminal position, it is one plus
the greatest option value. A candidate agrees with remoteness if
its parity, local bounds, and an attaining option verify these rules.
-/

namespace OMA.S_arxiv_2611_27343

def values {X : Type} (move : X → X → Prop) (f : X → ℕ) (x : X) : Set ℕ :=
  {v | ∃ y, move x y ∧ f y = v}

def evenValues {X : Type} (move : X → X → Prop) (f : X → ℕ) (x : X) : Set ℕ :=
  {v | v ∈ values move f x ∧ Even v}

def Remoteness {X : Type} (move : X → X → Prop) (r : X → ℕ) : Prop :=
  ∀ x,
    ((values move r x).Nonempty → ¬ (evenValues move r x).Nonempty →
      ∃ v, IsGreatest (values move r x) v ∧ r x = v + 1) ∧
    ((evenValues move r x).Nonempty →
      ∃ v, IsLeast (evenValues move r x) v ∧ r x = v + 1) ∧
    (¬ (values move r x).Nonempty → r x = 0)

def Verification {X : Type} (move : X → X → Prop) (f : X → ℕ) : Prop :=
  ∀ x,
    ((∀ y, ¬ move x y) → f x = 0) ∧
    ((∃ y, move x y) →
      (Even (f x) →
        (∀ y, move x y → Odd (f y) ∧ f y ≤ f x - 1) ∧
        ∃ y, move x y ∧ f y = f x - 1) ∧
      (Odd (f x) →
        (∃ y, move x y ∧ f y = f x - 1) ∧
        ∀ y, move x y → Even (f y) → f x - 1 ≤ f y))

theorem main :
    ∀ (X : Type) (move : X → X → Prop) (f r : X → ℕ),
      WellFounded (fun y x => move x y) →
      Remoteness move r → Verification move f → f = r := by
  sorry

end OMA.S_arxiv_2611_27343