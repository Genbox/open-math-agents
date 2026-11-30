import Mathlib

/-!
# Power-sum bounds for the critical points of centered cubics (Kushel--Tyaglov problem)

Source: https://arxiv.org/abs/2611.31058, Proposition 7.1 (and the case `n = 3` of Theorem 1.6)
Credit: @Genbox

For a complex polynomial with zeros `z_1, ..., z_n` summing to `0` and critical points
`w_1, ..., w_{n-1}` (roots of the derivative, with multiplicity), the paper studies the least
constant `C` with `∑ |w_k|^p ≤ C ∑ |z_j|^p`. For centered cubics and `p > 2` Proposition 7.1
gives `C_{3,p} = 2/(2^p+2)` for `2 < p < 4`, `1/9` for `p = 4` and `3^(-p/2)` for `p > 4`; for
`p = 2` Theorem 1.6 gives `(n-2)/n = 1/3`.

`main` formalizes the cases `p = 2` and `p = 4` only (where the constant is `3^(-p/2)`):
for `p ∈ {2, 4}` every centered cubic `(X - z₀)(X - z₁)(X - z₂)` (complex zeros with
`z₀ + z₁ + z₂ = 0`) satisfies `∑ |w|^p ≤ 3^(-p/2) ∑ |z_j|^p`, the critical points `w` being the
roots of the derivative (a multiset), and this constant is attained by a nonzero centered cubic
(so it is the least constant). The range `2 < p < 4` and `p > 4` are not covered.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_31058

open Polynomial

/-- The critical points (roots of the derivative, with multiplicity) of the monic cubic with
zeros `z 0, z 1, z 2`. -/
noncomputable def critPts (z : Fin 3 → ℂ) : Multiset ℂ :=
  (derivative (∏ j : Fin 3, (X - C (z j)))).roots

/-- Proposition 7.1 of arXiv:2611.31058 (cases `p = 2` and `p = 4`): the optimal constant
`3^(-p/2)` for centered cubics. -/
theorem main : ∀ p : ℝ, (p = 2 ∨ p = 4) →
    (∀ z : Fin 3 → ℂ, ∑ j, z j = 0 →
      ((critPts z).map (fun w => ‖w‖ ^ p)).sum ≤ (3 : ℝ) ^ (-p / 2) * ∑ j, ‖z j‖ ^ p) ∧
    (∃ z : Fin 3 → ℂ, ∑ j, z j = 0 ∧ z ≠ 0 ∧
      ((critPts z).map (fun w => ‖w‖ ^ p)).sum = (3 : ℝ) ^ (-p / 2) * ∑ j, ‖z j‖ ^ p) := by
  sorry

end OMA.S_arxiv_2611_31058
