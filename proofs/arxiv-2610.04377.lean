import OMAStatements.S_arxiv_2610_04377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04377.main := by
  intro d M x y hd hM
  have he : 0 ≤ M^2/d := div_nonneg (sq_nonneg M) (le_of_lt hd)
  have hid : (d+M+M^2/d)*(x^2+y^2) -
      ((d+M)*x^2 + 2*M*x*y + M*y^2) =
      (M*x-d*y)^2/d + (M^2/d)*y^2 := by
    field_simp
    ring
  have hn : 0 ≤ (M*x-d*y)^2/d + (M^2/d)*y^2 :=
    add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hd)) (mul_nonneg he (sq_nonneg y))
  linarith