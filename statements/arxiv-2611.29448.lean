import Mathlib

/-!
# Complementary graceful labelings

Source: https://arxiv.org/abs/2611.29448, Lemma 1.
Rafael Rofa proves that complementing a graceful labeling of a graph with
q edges, by replacing each label x with q - x, yields another graceful labeling.
The edge weights are collected using both orientations of each undirected edge;
this gives the same set of absolute differences.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_29448

noncomputable def edgeWeights {n q : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → Fin (q + 1)) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin n × Fin n => G.Adj e.1 e.2).image
    (fun e => Nat.dist (f e.1).val (f e.2).val)

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.edgeFinset.card

def complement {n q : ℕ} (f : Fin n → Fin (q + 1)) : Fin n → Fin (q + 1) :=
  fun v => ⟨q - (f v).val, by have := (f v).isLt; omega⟩

def graceful {n q : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin (q + 1)) : Prop :=
  Function.Injective f ∧ edgeWeights G f = Finset.Icc 1 q

theorem main : ∀ (n q : ℕ) (G : SimpleGraph (Fin n))
    (f : Fin n → Fin (q + 1)),
    edgeCount G = q → graceful G f → graceful G (complement f) := by
  sorry

end OMA.S_arxiv_2611_29448