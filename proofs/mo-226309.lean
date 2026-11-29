import OMAStatements.S_mo_226309

theorem OMA.solution : type_of% @OMA.S_mo_226309.main := by
  intro α hα P hP hrec j hj
  have hs : 0 ≤ ∑ i ∈ Finset.Icc (j + 1) (2 * j + 1), P i := by
    exact Finset.sum_nonneg fun i hi => hP i
  have h := hrec j hj
  nlinarith [hP j]