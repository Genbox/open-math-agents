import OMAStatements.S_mo_238894

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  unfold OMA.S_mo_238894.transition
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro i; fin_cases i <;> simp [Fin.sum_univ_succ] <;> ring
  · intro j; fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring
  · simp [Fin.sum_univ_succ]
    ring