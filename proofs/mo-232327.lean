import OMAStatements.S_mo_232327

theorem OMA.solution : type_of% @OMA.S_mo_232327.main := by
  intro p hp hp1
  constructor
  · intro y hy
    have hy' : y = 1 ∨ y = -1 := by
      rcases le_total 0 y with h | h
      · left; nlinarith
      · right; nlinarith
    rcases hy' with h | h
    · left; simpa [h] using hp1
    · right; simpa [h] using hp1
  · intro x hx
    refine ⟨-x, by nlinarith, ?_⟩
    nlinarith