import Mathlib

/-!
# Poincare-Wirtinger inequalities on the star graph, cases p = 1 and p = 2

Source: https://arxiv.org/abs/2611.31854, Theorem on star graphs (the theorem labelled SPCS in the
source, items (ii) and (iv)), from "Sharp Poincare-Wirtinger inequalities on finite graphs".

For a finite graph `G` with vertex set `V`, a function `f : V → ℝ`, the mean `m_f = (∑ f) / |V|`
and the `p`-variation `Var_p(f)^p = (1/2) ∑_{a ~ b} |f a - f b|^p` (sum over ordered adjacent
pairs, so each edge counts once), the paper studies the best constant in
`‖f - m_f‖_p ≤ C Var_p(f)`. For the star graph `S_N` with `N ≥ 3` vertices (center `a_1`, all other
vertices adjacent only to the center) it proves:

* (ii) `p = 1`: `∑_j |f(a_j) - m_f| ≤ (2 - 2/N) Var_1(f)`, sharp, with equality for the Dirac delta
  at a leaf;
* (iv) `p = 2`: `∑_j |f(a_j) - m_f|^2 ≤ Var_2(f)^2`, sharp, with equality iff `f(a_1) = m_f`.

Formalization: vertices are `Fin (n + 1)` with `n ≥ 2` (so `N = n + 1 ≥ 3`), the center is `0`, and
two vertices are adjacent iff exactly one of them is `0`. `main` states (ii) (inequality plus the
equality case for the indicator of the last vertex, which has positive variation), and (iv)
(inequality plus the characterization of equality). The other items of the theorem (`0 < p < 1`,
`1 < p < 2`, `p > 2`, the constants `M_{n,p}`) are NOT formalized here.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_31854

/-- Adjacency of the star graph on `Fin (n + 1)` with center `0`. -/
def IsEdge (n : ℕ) (i j : Fin (n + 1)) : Prop :=
  (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

open Classical in
/-- `Var_p(f)^p = (1/2) ∑_{a ~ b} |f a - f b|^p`, the sum running over ordered adjacent pairs. -/
noncomputable def pVarPow (n : ℕ) (p : ℝ) (f : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, if IsEdge n i j then |f i - f j| ^ p else 0

/-- The arithmetic mean `m_f` of `f`. -/
noncomputable def meanVal (n : ℕ) (f : Fin (n + 1) → ℝ) : ℝ := (∑ i, f i) / ((n : ℝ) + 1)

/-- Items (ii) and (iv) of the star graph theorem of arXiv:2611.31854. -/
theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ f : Fin (n + 1) → ℝ,
    (∑ i, |f i - meanVal n f| ^ (1 : ℝ) ≤ (2 - 2 / ((n : ℝ) + 1)) * pVarPow n 1 f) ∧
    (∃ g : Fin (n + 1) → ℝ, pVarPow n 1 g ≠ 0 ∧
      ∑ i, |g i - meanVal n g| ^ (1 : ℝ) = (2 - 2 / ((n : ℝ) + 1)) * pVarPow n 1 g) ∧
    (∑ i, |f i - meanVal n f| ^ (2 : ℝ) ≤ pVarPow n 2 f) ∧
    (∑ i, |f i - meanVal n f| ^ (2 : ℝ) = pVarPow n 2 f ↔ f 0 = meanVal n f) := by
  sorry

end OMA.S_arxiv_2611_31854
