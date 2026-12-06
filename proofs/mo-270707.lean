import OMAStatements.S_mo_270707

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  intro n hn
  have hset : ((Finset.univ : Finset (Fin 2)).filter
      (fun w => (∑ _i : Fin n, w.val) = n)) = {1} := by
    ext w
    fin_cases w <;> simp [hn.ne']
  rw [hset]
  simp