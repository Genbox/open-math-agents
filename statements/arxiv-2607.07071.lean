import Mathlib

/-!
# A nine-square decomposition of a biquadratic form

Source: https://arxiv.org/abs/2607.07071, Proposition 20
Authors: Liqun Qi, Chunfeng Cui, Yi Xu

The explicit identity in the proof of Proposition 20 expresses the biquadratic form
associated with the given 5 by 3 graph as a sum of nine squares. This formalizes
that identity, the construction establishing the proposition's SOS upper bound;
it does not formalize the graph conditions or a general SOS-rank definition.
-/
namespace OMA.S_arxiv_2607_07071

noncomputable def P (x : Fin 5 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (x 0*y 0)^2 + (x 0*y 1)^2 + (x 1*y 0)^2 + (x 1*y 2)^2 +
  (x 2*y 1)^2 + (x 2*y 2)^2 + (x 3*y 0)^2 + (x 4*y 1)^2 +
  (x 1*y 1 + x 2*y 0)^2 + (x 3*y 1 + x 4*y 2)^2

noncomputable def nineSquares (x : Fin 5 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (x 0*y 0 - (1/2)*x 1*y 1 - (1/2)*x 2*y 1)^2 +
  (x 0*y 1 + (1/2)*x 1*y 0 + (1/2)*x 2*y 0)^2 +
  (Real.sqrt 3/6*(3*x 1*y 0 - x 2*y 0 + 2*x 2*y 1 - 2*x 2*y 2))^2 +
  (Real.sqrt 3/6*(3*x 1*y 1 + 2*x 2*y 0 - x 2*y 1 - 2*x 2*y 2))^2 +
  (x 1*y 2 + (1/2)*x 2*y 0 + (1/2)*x 2*y 1)^2 +
  (Real.sqrt 3/6*(x 2*y 0 + x 2*y 1 + 2*x 2*y 2))^2 +
  (x 3*y 0)^2 + (x 4*y 1)^2 + (x 3*y 1 + x 4*y 2)^2

theorem main : ∀ x : Fin 5 → ℝ, ∀ y : Fin 3 → ℝ, P x y = nineSquares x y := by
  sorry

end OMA.S_arxiv_2607_07071