import Mathlib

/-!
# Reduction of integer tiles via CRT and base-p digits
Source: https://arxiv.org/abs/2609.14026, Lemma 3.2
Authors: Chunlin Li, Jie Wu, Wenchuan Hu, Chao Wang, Erxiao Wang, Fuhai Zhu
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The first assertion of the binary matrix lemma: if every 2 by 2
rectangle has equal diagonal sums, either every row or every column
is constant. The additional cyclic sum conclusion is not included.
-/
namespace OMA.S_arxiv_2609_14026

theorem main : ∀ (I J : Type*) (u : I → J → ℕ),
    (∀ i j, u i j ≤ 1) →
    (∀ i i' j j', u i j + u i' j' = u i j' + u i' j) →
    (∀ i j j', u i j = u i j') ∨ (∀ j i i', u i j = u i' j) := by
  sorry

end OMA.S_arxiv_2609_14026