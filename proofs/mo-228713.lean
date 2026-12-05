import OMAStatements.S_mo_228713

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num at h1 h2 h3
  have hsix : (6 : ZMod 5) = 1 := by decide
  rw [hsix] at h3
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl
  · exact h1
  · exact h3.symm
  · exact h2.trans h1