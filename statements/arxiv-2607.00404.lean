import Mathlib

/-!
# Sums of units in finite rings and applications to Cayley graphs

Source: https://arxiv.org/abs/2607.00404, Proposition 2.9 (left action)
Authors: Ján Mináč, Tung T. Nguyen, and Nguyễn Duy Tân.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In a ring where every element is a sum of two units, the sum of any finite
set stable under left multiplication by units is zero. This is the left-action
case of Proposition 2.9, stated for arbitrary rings and finite sets; the paper
states it for finite rings and also gives the analogous right-action result.
-/
namespace OMA.S_arxiv_2607_00404

theorem main : ∀ (R : Type) [Ring R] (s : Finset R),
    (∀ x : R, ∃ u v : Rˣ, x = (u : R) + (v : R)) →
    (∀ (u : Rˣ) x, x ∈ s → (u : R) * x ∈ s) →
    (∑ x ∈ s, x) = 0 := by
  sorry
end OMA.S_arxiv_2607_00404