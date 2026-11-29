import Mathlib

/-!
# An edge-count bound for emptying a graph by reflections

Source: https://arxiv.org/abs/2611.33575, Proposition 2.6(a),
by Sean Mandrick, Bridget Eileen Tenner, and Vincent Vatter.

An admissible edge reflection toggles the central edge and the edges
from its endpoints to the other vertices in the chosen set. The
graph can be emptied in at most as many reflections as it has edges.
-/

namespace OMA.S_arxiv_2611_33575

noncomputable def mask {V : Type} [DecidableEq V] (u v : V) (X : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact ((X.image (fun w => s(u, w))) ∪ (X.image (fun w => s(v, w)))).filter
    (fun e => ¬ e.IsDiag)

noncomputable def reflectEdges {V : Type} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v : V) (X : Finset V) : Finset (Sym2 V) :=
  (E \ mask u v X) ∪ (mask u v X \ E)

def Admissible {V : Type} [DecidableEq V] (E : Finset (Sym2 V))
    (u v : V) (X : Finset V) : Prop :=
  u ∈ X ∧ v ∈ X ∧ s(u, v) ∈ E ∧
    ∀ w ∈ X, s(u, w) ∈ E ∨ s(v, w) ∈ E

inductive Empties {V : Type} [DecidableEq V] : ℕ → Finset (Sym2 V) → Prop
  | done : Empties 0 ∅
  | step {k E u v X} :
      Admissible E u v X → Empties k (reflectEdges E u v X) → Empties (k + 1) E

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ k ≤ G.edgeFinset.card, Empties k G.edgeFinset := by
  sorry

end OMA.S_arxiv_2611_33575