import OMAStatements.S_arxiv_2611_32528
import Mathlib

open OMA.S_arxiv_2611_32528

private lemma one_bound {V : Type} {G : SimpleGraph V} {a x : V}
    (h : ClosedNeighbor G a x) : G.edist a x ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  rcases h with h | h
  · exact Or.inr h.symm
  · exact Or.inl h

private lemma two_bound {V : Type} {G : SimpleGraph V} {a x y : V}
    (hx : ClosedNeighbor G a x) (hy : ClosedNeighbor G a y) : G.edist x y ≤ 2 := by
  have h₁ : G.edist x a ≤ 1 := by rw [G.edist_comm]; exact one_bound hx
  have h₂ : G.edist a y ≤ 1 := one_bound hy
  calc
    G.edist x y ≤ G.edist x a + G.edist a y := G.edist_triangle
    _ ≤ 1 + 1 := add_le_add h₁ h₂
    _ = 2 := by norm_num

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32528.main := by
  intro V G i j x y hij hix hjy hxy
  constructor
  · intro h
    by_cases hiy : ClosedNeighbor G i y
    · exact two_bound hix hiy
    by_cases hjx : ClosedNeighbor G j x
    · exact two_bound hjx hjy
    exact (h ⟨⟨hix, hjx⟩, ⟨hjy, hiy⟩⟩).elim
  · intro _ _
    have h₁ : G.edist x i ≤ 1 := by rw [G.edist_comm]; exact one_bound hix
    have h₂ : G.edist i j = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hij
    have h₃ : G.edist j y ≤ 1 := one_bound hjy
    have hthree : G.edist x y ≤ 3 := by
      calc
        G.edist x y ≤ G.edist x i + G.edist i y := G.edist_triangle
        _ ≤ G.edist x i + (G.edist i j + G.edist j y) :=
          add_le_add_right G.edist_triangle _
        _ ≤ 1 + (1 + 1) := add_le_add h₁ (add_le_add h₂.le h₃)
        _ = 3 := by norm_num
    refine ⟨G.edist_eq_one_iff_adj, ?_, ?_⟩
    · simp [G.edist_eq_two_iff, hxy]
    · constructor
      · intro h
        have ht : 2 < G.edist x y := by rw [h]; decide
        exact (G.two_lt_edist_iff.mp ht).2
      · rintro ⟨hna, hcn⟩
        have ht : 2 < G.edist x y := G.two_lt_edist_iff.mpr ⟨hxy, hna, hcn⟩
        have hge : 3 ≤ G.edist x y := by
          simpa only [show (2 : ℕ∞) + 1 = 3 by decide] using Order.add_one_le_of_lt ht
        exact le_antisymm hthree hge