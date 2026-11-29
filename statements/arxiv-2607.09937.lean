import Mathlib

/-!
# Multiplicatively closed sequences disjoint from their sumset

Source: https://arxiv.org/abs/2607.09937, Theorem 5, V₂ case
Authors: Georgi Demirov and Ognian Trifonov.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The sequence V₂ is the set of positive odd integers. It is closed under
multiplication and disjoint from its pairwise sumset, and no larger set of
positive integers has both properties. The other cases of Theorem 5 are not
included.
-/
namespace OMA.S_arxiv_2607_09937

def odds : Set ℕ := {n | n % 2 = 1}
def gd (S : Set ℕ) : Prop :=
  (∀ x ∈ S, 0 < x) ∧ (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) ∧
    (∀ x ∈ S, ∀ y ∈ S, x+y ∉ S)

theorem main : gd odds ∧ ∀ S : Set ℕ, gd S → odds ⊆ S → S = odds := by
  sorry
end OMA.S_arxiv_2607_09937