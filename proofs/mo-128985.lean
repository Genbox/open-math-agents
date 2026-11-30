import OMAStatements.S_mo_128985

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    linarith [dist_nonneg (x := x) (y := y)]
  · intro x y
    rw [dist_comm]
  · intro x y z
    linarith [dist_triangle x y z]
  · intro x
    simp