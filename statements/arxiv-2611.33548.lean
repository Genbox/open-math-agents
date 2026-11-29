import Mathlib

/-!
# Free facets of maximal simplices in a clique-Helly complex

Source: https://arxiv.org/abs/2611.33548, Lemma 3.3.
Authors: Martín Blufstein, Jérémie Chalopin, and Victor Chepoi.

In a finite simplicial complex with the clique-Helly property, each maximal
simplex on at least three vertices has a codimension-one face contained in no
other maximal simplex. Such a free facet is a face of the boundary by definition.
-/

namespace OMA.S_arxiv_2611_33548

def MaximalSimplex {V : Type} (K : AbstractSimplicialComplex V) (s : Finset V) : Prop :=
  s ∈ K.faces ∧ ∀ t ∈ K.faces, s ⊆ t → t = s

def CliqueHelly {V : Type} (K : AbstractSimplicialComplex V) : Prop :=
  ∀ F : Set (Finset V), F.Nonempty →
    (∀ s ∈ F, MaximalSimplex K s) →
    (∀ s ∈ F, ∀ t ∈ F, ∃ v, v ∈ s ∧ v ∈ t) →
    ∃ v, ∀ s ∈ F, v ∈ s

theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V),
    CliqueHelly K → ∀ s, MaximalSimplex K s → 3 ≤ s.card →
    ∃ v ∈ s, ∀ t, MaximalSimplex K t → s.erase v ⊆ t → t = s := by
  sorry

end OMA.S_arxiv_2611_33548