import Mathlib

/-!
# On algebraic and arithmetic properties of monoids of product-K sequences

Source: https://arxiv.org/abs/2607.03020, Lemma 2.4
Authors: Jun Seok Oh and Doniyor Yazdonov.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A product in a normal subgroup remains in that subgroup after any cyclic
shift. The two lists represent the two blocks separated by the shift.
-/
namespace OMA.S_arxiv_2607_03020

theorem main : ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal]
    (l r : List G), (l ++ r).prod ∈ K → (r ++ l).prod ∈ K := by
  sorry
end OMA.S_arxiv_2607_03020