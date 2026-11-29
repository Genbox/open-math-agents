import OMAStatements.S_mo_353150

open OMA.S_mo_353150

private theorem rowCounts :
    tableaux [3] row = 1 ∧ tableaux [1,2] row = 1 ∧ tableaux [1,1,1] row = 1 := by
  unfold row
  decide +kernel

private theorem hookCounts :
    tableaux [3] hook = 1 ∧ tableaux [1,2] hook = 2 ∧ tableaux [1,1,1] hook = 2 := by
  unfold hook
  decide +kernel

private theorem columnCounts :
    tableaux [3] column = 1 ∧ tableaux [1,2] column = 1 ∧ tableaux [1,1,1] column = 1 := by
  unfold column
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  refine ⟨?_,?_,?_⟩ <;> unfold expand schur3 schur21
  · rw [rowCounts.1,rowCounts.2.1,rowCounts.2.2]; ring
  · rw [hookCounts.1,hookCounts.2.1,hookCounts.2.2]; ring
  · rw [columnCounts.1,columnCounts.2.1,columnCounts.2.2]; ring