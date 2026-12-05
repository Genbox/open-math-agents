import OMAStatements.S_mo_261406
open OMA.S_mo_261406

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  constructor
  · intro a b h
    have := congrFun h 2
    simpa [root] using this
  constructor
  · intro k
    change (1:ℤ)*1 + 1*1 + k*0 + 0*k = 2; ring
  constructor
  · intro k x y
    simp [pair, reflect, root]
    ring
  · intro k x
    funext i
    fin_cases i <;> simp [pair, reflect, root] <;> ring