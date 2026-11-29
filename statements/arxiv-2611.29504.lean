import Mathlib

/-!
# End sets for a deleted edge in a bipartite graph

Source: https://arxiv.org/abs/2611.29504, Lemma 3.1.
Author: Xiaoling He.

The end sets of the distinguished edge have precisely that edge between
them, have total size `|A| - k + 1`, and attain equality in both Hall
expansion inequalities. The hypotheses are given in the form used by the
proof: the two Hall characterizations of extendability and failure of the
left-hand Hall inequality after deleting the distinguished edge.
Edges have their own index type so that parallel edges are allowed.
-/

namespace OMA.S_arxiv_2611_29504

structure BipartiteGraph (A B E : Type) where
  left : E → A
  right : E → B

def adjacent {A B E : Type} (G : BipartiteGraph A B E) (a : A) (b : B) : Prop :=
  ∃ e, G.left e = a ∧ G.right e = b

def afterDeletion {A B E : Type} (G : BipartiteGraph A B E) (e₀ : E) (a : A) (b : B) : Prop :=
  ∃ e, e ≠ e₀ ∧ G.left e = a ∧ G.right e = b

noncomputable def neighbors {A B : Type} [Fintype B] (R : A → B → Prop)
    (S : Finset A) : Finset B := by
  classical
  exact Finset.univ.filter fun b => ∃ a ∈ S, R a b

def HallExpansion {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) (k : ℕ) : Prop :=
  ∀ S : Finset A, 1 ≤ S.card → S.card ≤ Fintype.card A - k →
    S.card + k ≤ (neighbors R S).card

theorem main :
    ∀ {A B E : Type} [Fintype A] [Fintype B] (G : BipartiteGraph A B E) (e₀ : E) (k : ℕ),
    1 ≤ k → Fintype.card A = Fintype.card B →
    HallExpansion (adjacent G) k → HallExpansion (Function.swap (adjacent G)) k →
    ¬ HallExpansion (afterDeletion G e₀) k →
    ∃ (S : Finset A) (T : Finset B),
      1 ≤ S.card ∧ S.card ≤ Fintype.card A - k ∧
      1 ≤ T.card ∧ T.card ≤ Fintype.card A - k ∧
      {e | G.left e ∈ S ∧ G.right e ∈ T} = ({e₀} : Set E) ∧
      S.card + T.card = Fintype.card A - k + 1 ∧
      (neighbors (adjacent G) S).card = S.card + k ∧
      (neighbors (Function.swap (adjacent G)) T).card = T.card + k := by
  sorry

end OMA.S_arxiv_2611_29504