import OMAStatements.S_mo_233844

open OMA.S_mo_233844

theorem OMA.solution : type_of% @OMA.S_mo_233844.main := by
  unfold independentPair vector
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero]
  norm_num