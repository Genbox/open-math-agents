import Mathlib

/-!
# Connected components of structure graphs of associative rings

Source: https://arxiv.org/abs/2611.07521, Lemma 5.1
Authors: Andrey M. Chernev and Nikolay A. Chernev.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The structure graph has the step (x,y) ↦ (x+y,xy). If a point of
x ↦ x-x² has exact period m > 1, the point (-1,a) has exact period 2m
in the structure graph. Exact period includes minimality, so the conclusion
is a cycle of the stated length.
-/
namespace OMA.S_arxiv_2611_07521

def step {R : Type} [Ring R] (p : R × R) : R × R := (p.1+p.2,p.1*p.2)
def g {R : Type} [Ring R] (a : R) : R := a-a^2
def exactPeriod {α : Type} (f : α → α) (x : α) (m : ℕ) : Prop :=
  (f^[m]) x = x ∧ ∀ j, 0 < j → j < m → (f^[j]) x ≠ x

theorem main : ∀ (R : Type) [Ring R] (a : R) (m : ℕ),
    1 < m → exactPeriod g a m → exactPeriod step ((-1 : R),a) (2*m) := by
  sorry
end OMA.S_arxiv_2611_07521