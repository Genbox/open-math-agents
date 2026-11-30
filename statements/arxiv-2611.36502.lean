import Mathlib

/-!
# Braess' paradox in hierarchical traffic networks

Source: https://arxiv.org/abs/2611.36502, Theorem 1 and Corollary 1.
Authors: Guilherme Goncalves Moreira, Vadim Zverovich.

Classical Braess network with links e1, ..., e5 and linear travel times
`T_i = alpha_i + beta_i f_i`. Following Zverovich (2021, Theorem 2.6, quoted in the paper),
Braess' paradox occurs for some total flow `Q > 0` if and only if
`beta1 beta5 > beta2 beta4`, `beta1 muHat + beta2 mu > 0`, `beta4 muHat + beta5 mu > 0`,
where `mu = alpha4 - alpha1 - alpha3` and `muHat = alpha2 - alpha3 - alpha5`.
This characterization is taken as the definition `BraessCondition` (the equilibrium
analysis behind it is NOT formalized here). In the hierarchical parametrisation of the
paper, link `i` with hierarchy `h_i >= 1` has `alpha_i = k^(h_i - 1) a` and
`beta_i = l^(h_i - 1) b` with `a, b, k, l > 0`.

Covered: Theorem 1 (for `l > 1`, the condition is equivalent to the three
inequalities (1*), (2*), (3*) in the hierarchy exponents) and Corollary 1 (if `k = l > 1`
the paradox cannot occur, for any hierarchy parameters).
-/

namespace OMA.S_arxiv_2611_36502

/-- The Zverovich characterization of Braess' paradox for the linear-cost Braess network,
with link parameters indexed `1..5`. -/
def BraessCondition (α β : ℕ → ℝ) : Prop :=
  β 1 * β 5 > β 2 * β 4 ∧
  β 1 * (α 2 - α 3 - α 5) + β 2 * (α 4 - α 1 - α 3) > 0 ∧
  β 4 * (α 2 - α 3 - α 5) + β 5 * (α 4 - α 1 - α 3) > 0

/-- Hierarchical link parameters: free-flow time `k^(h_i - 1) a`. -/
noncomputable def hierAlpha (a k : ℝ) (h : ℕ → ℕ) (i : ℕ) : ℝ := k ^ (h i - 1) * a

/-- Hierarchical link parameters: delay coefficient `l^(h_i - 1) b`. -/
noncomputable def hierBeta (b l : ℝ) (h : ℕ → ℕ) (i : ℕ) : ℝ := l ^ (h i - 1) * b

theorem main : ∀ (a b k l : ℝ) (h : ℕ → ℕ), 0 < a → 0 < b → 0 < k → 0 < l →
    (∀ i ∈ Finset.Icc 1 5, 1 ≤ h i) →
    (1 < l →
      (BraessCondition (hierAlpha a k h) (hierBeta b l h) ↔
        (h 1 + h 5 > h 2 + h 4 ∧
         l ^ h 1 * (k ^ h 2 - k ^ h 3 - k ^ h 5) + l ^ h 2 * (k ^ h 4 - k ^ h 1 - k ^ h 3) > 0 ∧
         l ^ h 4 * (k ^ h 2 - k ^ h 3 - k ^ h 5) + l ^ h 5 * (k ^ h 4 - k ^ h 1 - k ^ h 3) > 0))) ∧
    (k = l → 1 < k → ¬ BraessCondition (hierAlpha a k h) (hierBeta b l h)) := by
  sorry

end OMA.S_arxiv_2611_36502
