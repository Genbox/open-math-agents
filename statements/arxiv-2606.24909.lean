import Mathlib

/-!
# Closure atlases and local-to-global obstructions

Source: https://arxiv.org/abs/2606.24909, Lemma 8.3
Author: Jaehwan Kim
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For an overlap-compatible family of local theories, the union restricts
to each chart as the corresponding theory. The proof needs no finiteness
or closure assumptions, so arbitrary index types and sets are allowed.
-/
namespace OMA.S_arxiv_2606_24909

theorem main : ∀ (I X : Type) (chart theory : I → Set X),
    (∀ i, theory i ⊆ chart i) →
    (∀ i j, theory i ∩ chart j = theory j ∩ chart i) →
    ∀ j, (⋃ i, theory i) ∩ chart j = theory j := by
  sorry
end OMA.S_arxiv_2606_24909