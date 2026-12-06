import OMAStatements.S_mo_47076

theorem OMA.solution : type_of% @OMA.S_mo_47076.main := by
  intro H S u a b hS hu hc
  have hSp := (abs_le.mp hS).2
  have hSm := (abs_le.mp hS).1
  have hup := (abs_le.mp hu).2
  have hum := (abs_le.mp hu).1
  have hn : 0 ≤ H * (a ^ 2 + b ^ 2) - 2 * S * a * b := by
    have h1 := mul_nonneg (show 0 ≤ H + S by linarith) (sq_nonneg (a - b))
    have h2 := mul_nonneg (show 0 ≤ H - S by linarith) (sq_nonneg (a + b))
    nlinarith
  have hp : 0 ≤ H * (a ^ 2 + b ^ 2) + 2 * S * a * b := by
    have h1 := mul_nonneg (show 0 ≤ H + S by linarith) (sq_nonneg (a + b))
    have h2 := mul_nonneg (show 0 ≤ H - S by linarith) (sq_nonneg (a - b))
    nlinarith
  have hupper := (abs_le.mp hc).2
  by_cases h : 0 ≤ S * a * b
  · right
    rw [abs_of_nonneg hn]
    have hz := mul_nonneg h (show 0 ≤ u + 1 by linarith)
    nlinarith
  · left
    rw [abs_of_nonneg hp]
    have hz := mul_nonneg (show 0 ≤ -(S * a * b) by linarith) (show 0 ≤ 1 - u by linarith)
    nlinarith