import Mathlib

/-!
# On Support Enumerators of Polymatroids
Source: https://arxiv.org/abs/2611.35499, Lemma 6.7
Author: Warut Thawinrak
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This establishes the set-theoretic conclusion for any family of least
sets containing each point: membership is equivalent to inclusion, and
the induced relation is a preorder. Existence of least tight sets for a
polymatroid is assumed through their defining properties.
-/

namespace OMA.S_arxiv_2611_35499

theorem main :
    ∀ {X : Type} (T : Set (Set X)) (C : X → Set X),
      (∀ i, i ∈ C i ∧ C i ∈ T ∧ ∀ U ∈ T, i ∈ U → C i ⊆ U) →
      (∀ i j, i ∈ C j ↔ C i ⊆ C j) ∧
      (∀ i, i ∈ C i) ∧
      (∀ i j k, i ∈ C j → j ∈ C k → i ∈ C k) := by
  sorry

end OMA.S_arxiv_2611_35499