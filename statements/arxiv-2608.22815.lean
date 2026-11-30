import Mathlib

/-!
# Spans after projection onto a complement

Source: https://arxiv.org/abs/2608.22815, Proposition 2.
Authors: Soobin Choi, Salar Fattahi, Shaoning Han, Andrés Gómez, and Leonardo Lozano.

Adjoining a family of vectors to a subspace gives the same span as adjoining
their residuals after subtracting their components in that subspace. This
formulation applies to arbitrary choices of components in the subspace.
-/

namespace OMA.S_arxiv_2608_22815

theorem main : ∀ {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Submodule ℝ V) (f p : I → V), (∀ i, p i ∈ L) →
    L ⊔ Submodule.span ℝ (Set.range f) =
      L ⊔ Submodule.span ℝ (Set.range fun i => f i - p i) := by
  sorry

end OMA.S_arxiv_2608_22815