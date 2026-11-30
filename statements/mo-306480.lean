import Mathlib
/-! # Factoring a bilinear Diophantine equation
When A is nonzero, the integer equation Axy+Bx+Cy=D is equivalent to
(Ax+C)(Ay+B)=AD+BC. This gives the factor-pair reformulation relevant to
algorithms for the special quadratic Diophantine equation in the question.
Source: https://mathoverflow.net/questions/306480
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_306480
theorem main : ∀ A B C D x y : ℤ, A ≠ 0 →
  (A*x*y+B*x+C*y=D ↔ (A*x+C)*(A*y+B)=A*D+B*C) := by sorry
end OMA.S_mo_306480