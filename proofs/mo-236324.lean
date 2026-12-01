import OMAStatements.S_mo_236324

open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_236324.main := by
  classical
  intro n r t
  constructor
  · intro h x y
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply] at hij
    rw [hij]
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    simpa [Pi.single_apply] using hij