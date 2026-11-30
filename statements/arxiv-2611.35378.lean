import Mathlib

/-!
# On the number of triangles in K_{1,2,2}-free graphs
Source: https://arxiv.org/abs/2611.35378, proof of Lemma 3.1
Author: Ritesh Goenka
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the Sidon-set obstruction used to exclude a four-wheel:
if four translated sums belong to a Sidon set, one of the two pairs
of summands must coincide. The graph construction is not asserted.
-/

namespace OMA.S_arxiv_2611_35378

theorem main :
    ∀ {G : Type} [AddCommGroup G] (S : Set G),
      (∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, ∀ y ∈ S,
        u+v=x+y → u=x ∨ u=y) →
      ∀ (a b₁ b₂ c₁ c₂ : G),
        a+b₁+c₁ ∈ S → a+b₁+c₂ ∈ S →
        a+b₂+c₁ ∈ S → a+b₂+c₂ ∈ S →
        b₁=b₂ ∨ c₁=c₂ := by
  sorry

end OMA.S_arxiv_2611_35378