import Mathlib

/-!
# Antimagic Labeling of Central Digraphs Constructed from Loops

Source: https://arxiv.org/abs/2610.35419, Lemma 2.6.
Author: Raja Rawat.

The sum of the net vertex weights of a labeled finite digraph is zero. This is stated for an arbitrary finite digraph and integer arc weights, generalizing the paper's bijectively labeled central digraph.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_35419

open Finset

noncomputable def net {V : Type} [DecidableEq V] (E : Finset (V × V))
    (f : V × V → ℤ) (v : V) : ℤ :=
  (∑ e ∈ E, if e.2 = v then f e else 0) -
  (∑ e ∈ E, if e.1 = v then f e else 0)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (f : V × V → ℤ),
    (∑ v, net E f v) = 0 := by
  sorry

end OMA.S_arxiv_2610_35419