import Mathlib

/-!
# Determinants of disjoint unions of graphs

Source: https://arxiv.org/abs/2611.34794, Lemma 1.3, by Daniel Pinzon,
Daniel Pragel, Joshua Roberts, Zack Marshall, and Olivia Strain.

The adjacency determinant of a disjoint union is the product of the
adjacency determinants of the graphs in the union. Vertices in the
union are tagged by their component.
-/

namespace OMA.S_arxiv_2611_34794

/-- The adjacency matrix on the disjoint union of the vertex types. -/
noncomputable def disjointAdjacency {ι : Type} {V : ι → Type}
    (G : ∀ i, SimpleGraph (V i)) : Matrix (Σ i, V i) (Σ i, V i) ℤ := by
  classical
  exact Matrix.blockDiagonal' (fun i => (G i).adjMatrix ℤ)

theorem main :
    ∀ (k : ℕ) (V : Fin k → Type)
      [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i)),
      (disjointAdjacency G).det =
        ∏ i, (letI : DecidableRel (G i).Adj := Classical.decRel _
              (G i).adjMatrix ℤ).det := by
  sorry

end OMA.S_arxiv_2611_34794