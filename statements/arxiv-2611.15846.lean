import Mathlib

/-!
# Extension of majority constraints

Source: https://arxiv.org/abs/2611.15846, Lemma 22 (existence).
Authors: Subrahmanyam Kalyanasundaram and Subodh Kumar.

A partial Boolean coloring extends to a coloring satisfying every majority
equation at the unfixed vertices. A set represents the vertices colored one.
The result also holds for infinite vertex sets. The linear-time algorithm
for finite sets is not formalized.
-/

namespace OMA.S_arxiv_2611_15846

theorem main : ∀ {V : Type} (fixed ones : Set V) (a b c : V → V),
    ∃ A : Set V,
      (∀ v ∈ fixed, v ∈ A ↔ v ∈ ones) ∧
      (∀ v ∉ fixed, v ∈ A ↔
        (a v ∈ A ∧ b v ∈ A) ∨ (a v ∈ A ∧ c v ∈ A) ∨
        (b v ∈ A ∧ c v ∈ A)) := by
  sorry

end OMA.S_arxiv_2611_15846