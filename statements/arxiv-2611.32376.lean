import Mathlib

/-!
# The spectral lower bound on edge boundaries

Source: https://arxiv.org/abs/2611.32376, Lemma 2.1.
Authors: Guang Li and Wenqian Zhang. The lemma is cited there from Fiedler.

The edge boundary of a vertex subset X in an N-vertex graph has size at least
μ₂ |X| (N - |X|) / N, and hence at least μ₂ min(|X|, N - |X|) / 2.
We use the Rayleigh quotient definition of the Laplacian gap μ₂,
with value zero when no nonzero mean-zero vector exists.
-/

namespace OMA.S_arxiv_2611_32376

open scoped BigOperators

noncomputable def cutSize {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  ∑ v : V, ∑ w : V, if v ∈ X ∧ w ∉ X ∧ G.Adj v w then 1 else 0

noncomputable def energy {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  (∑ v : V, ∑ w : V, if G.Adj v w then (f v - f w) ^ 2 else 0) / 2

def rayleighValues {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ :=
  {x | ∃ f : V → ℝ, (∑ v : V, f v) = 0 ∧
    (∑ v : V, f v ^ 2) ≠ 0 ∧ x = energy G f / (∑ v : V, f v ^ 2)}

noncomputable def laplacianGap {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf (rayleighValues G)

theorem main :
    ∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V),
    let N := (Fintype.card V : ℝ)
    let x := (X.card : ℝ)
    laplacianGap G * (x * (N - x) / N) ≤ cutSize G X ∧
      laplacianGap G * (min x (N - x) / 2) ≤ cutSize G X := by
  sorry

end OMA.S_arxiv_2611_32376