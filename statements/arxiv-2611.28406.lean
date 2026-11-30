import Mathlib

/-!
# Failed-cover reconfiguration under edge inclusion

Source: https://arxiv.org/abs/2611.28406, Lemma 3.3.
Authors: Dennis Hall and Rogelio Tovar.

When one graph is a subgraph of another on the same vertex set, the failed
vertex-cover reconfiguration graph embeds as an induced subgraph. This
formulation treats the common-vertex-set case.
-/

open scoped symmDiff

namespace OMA.S_arxiv_2611_28406

def Failed {V : Type*} (G : SimpleGraph V) :=
  {S : Finset V // ¬ G.IsVertexCover (S : Set V)}

def reconfig {V : Type*} [DecidableEq V] (G : SimpleGraph V) : SimpleGraph (Failed G) where
  Adj x y := (x.val ∆ y.val).card = 1
  symm := ⟨by intro x y h; simpa [symmDiff_comm] using h⟩
  loopless := ⟨by intro x; simp⟩

theorem main : ∀ {V : Type*} [DecidableEq V] (G H : SimpleGraph V), G ≤ H →
    ∃ f : Failed G → Failed H, Function.Injective f ∧
      ∀ x y, (reconfig G).Adj x y ↔ (reconfig H).Adj (f x) (f y) := by
  sorry

end OMA.S_arxiv_2611_28406