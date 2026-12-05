import OMAStatements.S_mo_362652

open OMA.S_mo_362652

theorem OMA.solution : type_of% @OMA.S_mo_362652.main := by
  have h : ∀ i, turn (vertex i) = vertex (i+1) := by
    intro i
    fin_cases i <;> norm_num [vertex, turn, Fin.add_def]
  refine ⟨h, ?_, ?_⟩
  · intro i
    simp only [edge, h]
  · intro i j
    refine ⟨j-i, ?_, ?_⟩ <;> simp