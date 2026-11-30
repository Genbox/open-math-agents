import Mathlib

/-!
# Graph instances with no EFkX orientation

Source: https://arxiv.org/abs/2605.10371, Theorem 4.2 (Section 4, "EFkX Orientations on Graphs")
of "Approximate Envy-Free Allocations up to any k Goods".

Setting. Agents are the vertices of a graph and goods are its edges; every edge is valued
positively by exactly its two endpoints (and by nobody else), with additive valuations. An
orientation gives each edge to one of its two endpoints. An allocation (X_a) is EFkX (the case
alpha = 1 of Definition 2.1) if for every two distinct agents i, j and every set Y of exactly k
goods inside X_j, agent i values her own bundle X_i at least as much as X_j minus Y.

Theorem 4.2 of the paper: for every k there are instances (graphs with edge values) on 4k + 2
agents with no EFkX orientation. The statement below says exactly this, for every k (k = 0 is
envy-freeness): there is a number of agents n and positive edge values w on the complete graph
on `Fin n` such that no orientation is EFkX.

Modelling notes. Edges are unordered pairs `Sym2 (Fin n)` that are not diagonal; the complete
graph is used (the paper's instance has an edge between every pair of agents: heavy edges of a
perfect matching with value 4k + 2 > 4k + 1 and light edges of value 1 for all other pairs; here
the matching is the pairing a <-> n - 1 - a, which is isomorphic to the paper's cycle matching).
The theorem only asserts the existence of such a weight function and so does not fix it; the
proof uses the paper's weights. An orientation is a map `o` from edges to agents with `o e ∈ e`
for every non-diagonal edge.
-/

namespace OMA.S_arxiv_2605_10371

/-- The value of agent `i` for a set `B` of edges: the sum of the weights of the edges of `B`
that are incident to `i` (an edge is valued by its two endpoints only). -/
def val {n : ℕ} (w : Sym2 (Fin n) → ℕ) (i : Fin n) (B : Finset (Sym2 (Fin n))) : ℕ :=
  ∑ e ∈ B.filter (fun e => i ∈ e), w e

/-- The bundle of agent `a` under the orientation `o`: the edges given to `a`. -/
def bundle {n : ℕ} (o : Sym2 (Fin n) → Fin n) (a : Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag ∧ o e = a)

/-- The allocation of the orientation `o` is EFkX: no agent `i` envies another agent `j` after
the removal of any `k` goods from `j`'s bundle. -/
def IsEFkX {n : ℕ} (w : Sym2 (Fin n) → ℕ) (o : Sym2 (Fin n) → Fin n) (k : ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ Y ⊆ bundle o j, Y.card = k →
    val w i (bundle o j \ Y) ≤ val w i (bundle o i)

theorem main : ∀ k : ℕ, ∃ (n : ℕ) (w : Sym2 (Fin n) → ℕ),
    (∀ e, ¬ e.IsDiag → 0 < w e) ∧
    ¬ ∃ o : Sym2 (Fin n) → Fin n, (∀ e, ¬ e.IsDiag → o e ∈ e) ∧ IsEFkX w o k := by
  sorry

end OMA.S_arxiv_2605_10371
