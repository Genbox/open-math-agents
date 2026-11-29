import Mathlib

/-!
# A note on Finiteness and Boundedness in Cartesian Products of Discrete and Well-Ordered Sets

Source: https://arxiv.org/abs/2610.16764, Theorem 3.1.
Author: Gérard Memmi.

Every compact discrete topological space is finite. The formulation applies the result to any compact subset of a discrete ambient space.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_16764

theorem main : ∀ (X : Type) [TopologicalSpace X] [DiscreteTopology X] (s : Set X),
    IsCompact s → s.Finite := by
  sorry

end OMA.S_arxiv_2610_16764