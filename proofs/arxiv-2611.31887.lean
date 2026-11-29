import OMAStatements.S_arxiv_2611_31887

open OMA.S_arxiv_2611_31887

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31887.main := by
  intro R _ u σ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [matrixA, Matrix.det_fin_two_of, p, r, s]
    ring
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        matrixA, matrixB, matrixJ, p, r, s, q, w] <;> ring