import OMAStatements.S_arxiv_2610_37931

open OMA.S_arxiv_2610_37931

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37931.main := by
  intro R _ d f hf x
  have h := congrArg (MvPolynomial.eval (fun b => if b then (1 : R) else x)) hf.sum_X_mul_pderiv
  simp [Fintype.sum_bool] at h
  linear_combination h