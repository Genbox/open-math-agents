import OMAStatements.S_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  dsimp only
  constructor
  · intro x y
    have h : x + 1 - (y + 1) - 1 = x - y - 1 := by ring
    rw [h]
  constructor
  · intro x y hx0 hx1 hy0 hy1
    rw [max_eq_right (by linarith : x - y - 1 ≤ 0)]
    norm_num
  · norm_num