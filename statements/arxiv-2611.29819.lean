import Mathlib

/-!
# Metric dimension of diameter-two graphs

Source: https://arxiv.org/abs/2611.29819, Theorem 2.3, by Ákos Beke.

Vertices outside a resolving set have distances one or two to its
members. The distinct distance profiles of these vertices imply the
strict logarithmic lower bound on the size of a smallest resolving set.
-/

namespace OMA.S_arxiv_2611_29819

def Resolves {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, (∀ s ∈ S, G.edist u s = G.edist v s) → u = v

noncomputable def metricDimension {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ Resolves G S}

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ u v, G.edist u v ≤ 2) → (∃ u v, G.edist u v = 2) →
      Real.log (Fintype.card V : ℝ) / Real.log 2 - 1 < (metricDimension G : ℝ) := by
  sorry

end OMA.S_arxiv_2611_29819