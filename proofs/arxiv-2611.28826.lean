import OMAStatements.S_arxiv_2611_28826

open OMA.S_arxiv_2611_28826

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28826.main := by
  intro F _ _ a b c
  constructor <;> apply Prod.ext <;> simp [product, bracket, smul_eq_mul] <;> ring