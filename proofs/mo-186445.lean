import OMAStatements.S_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have h0 := h (fun i => if i = 0 then 1 else 0) (by intro hv; have hv := congrFun hv 0; norm_num at hv)
  have h1 := h (fun i => if i = 1 then 1 else 0) (by intro hv; have hv := congrFun hv 1; norm_num at hv)
  have h2 := h (fun i => if i = 2 then 1 else 0) (by intro hv; have hv := congrFun hv 2; norm_num at hv)
  norm_num [Fin.sum_univ_three] at h0 h1 h2 ⊢
  linarith