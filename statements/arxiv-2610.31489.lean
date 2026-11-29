import Mathlib

/-!
# An Improved Bound for Testing k-Colorability

Source: https://arxiv.org/abs/2610.31489, Lemma 3.1.
Author: Bangjie Xu.

A graph is far from k-colorable precisely when every k-coloring has at least the given threshold number of monochromatic edges. Edges are represented by ordered pairs, choosing one orientation per undirected edge; the result in fact holds for any finite collection of pairs and any real threshold.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_31489

open Finset

noncomputable def mono {V : Type} [DecidableEq V] (k : ℕ)
    (E : Finset (V × V)) (c : V → Fin k) : Finset (V × V) :=
  E.filter fun e => c e.1 = c e.2

def far {V : Type} [DecidableEq V] (k : ℕ) (E : Finset (V × V)) (t : ℝ) : Prop :=
  ∀ D ⊆ E, (∃ c : V → Fin k, ∀ e ∈ E \ D, c e.1 ≠ c e.2) → t ≤ D.card

theorem main : ∀ (V : Type) [DecidableEq V] (k : ℕ)
    (E : Finset (V × V)) (t : ℝ),
    far k E t ↔ ∀ c : V → Fin k, t ≤ (mono k E c).card := by
  sorry

end OMA.S_arxiv_2610_31489