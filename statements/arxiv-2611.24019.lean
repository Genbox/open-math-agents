import Mathlib

open scoped BigOperators

/-!
# Odd cuts in dense regular graphs

Source: https://arxiv.org/abs/2611.24019, Lemma 4.2, by Jingchao Lai,
Danyi Li and Weigen Yan.

In a simple regular graph on an even number of vertices, if the degree
is at least half the order, every odd cut has at least that many edges.
-/

namespace OMA.S_arxiv_2611_24019

def cutSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ := ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n r : ℕ), Fintype.card V = 2 * n → n ≤ r → (∀ u, G.degree u = r) →
    ∀ S : Finset V, Odd S.card → r ≤ cutSize G S := by
  sorry

end OMA.S_arxiv_2611_24019