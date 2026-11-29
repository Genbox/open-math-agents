import Mathlib

/-!
# Triameter, distance packings, and vertex connectivity

Source: https://arxiv.org/abs/2611.17259, Proposition 2.1.
Authors: Artem Hak and Sergiy Kozerenko.

For a finite connected graph, its triameter, the maximum sum of the three pairwise distances of a triple, lies between twice and three times its diameter. Triples may repeat vertices, as in the paper.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_17259

open Finset

noncomputable def diameter {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  univ.sup fun u => univ.sup fun v => G.dist u v

noncomputable def triameter {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  univ.sup fun u => univ.sup fun v => univ.sup fun w =>
    G.dist u v + G.dist u w + G.dist v w

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    2 * diameter G ≤ triameter G ∧ triameter G ≤ 3 * diameter G := by
  sorry

end OMA.S_arxiv_2611_17259