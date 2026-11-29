import Mathlib

/-!
Profile identity for recursive trees.

Source: https://arxiv.org/abs/2611.34001 (Marek Galazka, Jerzy Szymanski, "Fixed-level
profiles and fluctuations in age-dependent recursive trees"), Lemma 2.1, equation (2.8).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Setting. A recursive tree grows from a root; each new vertex chooses a parent among the
earlier vertices (the paper's two random models differ only in the law of the parent).
`D(v)` is the distance of `v` from the root, `L_n(h)` the number of vertices at depth `h`,
`deg_n(v)` the undirected degree of `v` (the root has degree equal to its number of
children), and `S_n(h)` the sum of the degrees of the vertices at depth `h`.
Lemma 2.1 (2.8): `S_n(h) = L_n(h) + L_n(h+1) - 1{h = 0}`.

Formalized: this deterministic identity for EVERY recursive tree (hence for both random
models, pathwise). Vertices are labelled `0, 1, ..., n` (the paper uses `1, ..., n`, so the
paper's `n` is our `n + 1`); vertex `k + 1` has parent `par k < k + 1`, given by an
arbitrary function `par k : Fin (k + 1)`. Not covered: the probabilistic parts of the lemma,
equations (2.9) to (2.12), and the limit theorems of the paper.
-/
namespace OMA.S_arxiv_2611_34001

/-- Depth of vertex `v` in the recursive tree with parent function `par`
(vertex `k + 1` has parent `par k`; vertex `0` is the root at depth `0`). -/
def depth (par : (k : ℕ) → Fin (k + 1)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => depth par (par k).val + 1
termination_by k => k
decreasing_by exact (par k).isLt

/-- `L_n(h)`: the number of vertices at depth `h` among the vertices `0, ..., n`. -/
def levelSize (par : (k : ℕ) → Fin (k + 1)) (n h : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun v => depth par v = h)).card

/-- The undirected degree of `v` in the tree on the vertices `0, ..., n`:
its number of children plus one for the edge to its parent (none for the root). -/
def degree (par : (k : ℕ) → Fin (k + 1)) (n v : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => (par k).val = v)).card + (if v = 0 then 0 else 1)

/-- `S_n(h)`: the sum of the degrees of the vertices at depth `h`. -/
def degreeSum (par : (k : ℕ) → Fin (k + 1)) (n h : ℕ) : ℕ :=
  ∑ v ∈ (Finset.range (n + 1)).filter (fun v => depth par v = h), degree par n v

theorem main : ∀ (par : (k : ℕ) → Fin (k + 1)) (n h : ℕ),
    (degreeSum par n h : ℤ) =
      (levelSize par n h : ℤ) + (levelSize par n (h + 1) : ℤ) - (if h = 0 then 1 else 0) := by
  sorry

end OMA.S_arxiv_2611_34001
