import Mathlib

/-!
# Structural properties of semi-cutting sets

Source: https://arxiv.org/abs/2611.20287, Lemma 3.1.
Authors: Bartłomiej Bosek, Oriol Serra, and Lluís Vena.

Contract a nonempty set of vertices to one of its vertices, discarding loops and identifying parallel edges. The number of distinct images of an edge set is at most its original size. Choosing a vertex of the contracted set as its representative gives an isomorphic contraction.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_20287

def contractedEdges {α : Type} [DecidableEq α] (w : Finset α) (r : α)
    (f : Finset (Sym2 α)) : Finset (Sym2 α) :=
  (f.image (Sym2.map (fun x => if x ∈ w then r else x))).filter (fun e => ¬ e.IsDiag)

theorem main : ∀ (α : Type) [DecidableEq α] (w : Finset α) (r : α), r ∈ w →
    ∀ f : Finset (Sym2 α), (contractedEdges w r f).card ≤ f.card := by
  sorry

end OMA.S_arxiv_2611_20287