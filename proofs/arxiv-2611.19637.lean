import OMAStatements.S_arxiv_2611_19637
import Mathlib

open Polynomial OMA.S_arxiv_2611_19637

private theorem laguerre_mul (p q : ℝ[X]) :
    laguerreExpression (p*q) = q^2*laguerreExpression p + p^2*laguerreExpression q := by
  simp only [laguerreExpression, derivative_mul, derivative_add]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19637.main := by
  intro p hp x
  unfold Polynomial.Splits at hp
  induction hp using Submonoid.closure_induction with
  | mem p h =>
    rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> simp [laguerreExpression]
  | one =>
    simp [laguerreExpression]
  | mul p q _ _ hp hq =>
    rw [laguerre_mul]
    simp only [eval_add, eval_mul, eval_pow]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hp) (mul_nonneg (sq_nonneg _) hq)