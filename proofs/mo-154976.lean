import OMAStatements.S_mo_154976

open OMA.S_mo_154976

theorem OMA.solution : type_of% @OMA.S_mo_154976.main := by
  constructor
  · intro x y
    simp only [Q]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  constructor
  · intro x y
    constructor
    · unfold Q
      positivity
    · constructor
      · intro h
        unfold Q at h
        have hx : x + y/2 = 0 := by nlinarith [sq_nonneg (x+y/2), sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg (x+y/2), sq_nonneg y]
        constructor <;> linarith
      · rintro ⟨rfl, rfl⟩
        norm_num [Q]
  · intro x y a b h
    unfold Q
    rcases h with hx | hy
    · have hs : 0 < (x-a + (y-b)/2)^2 + (y-b)^2 := by
        by_cases hy : y = b
        · subst b
          have : x-a ≠ 0 := sub_ne_zero.mpr hx
          have := sq_pos_of_ne_zero this
          nlinarith
        · have : y-b ≠ 0 := sub_ne_zero.mpr hy
          have := sq_pos_of_ne_zero this
          nlinarith [sq_nonneg (x-a+(y-b)/2)]
      nlinarith
    · have : y-b ≠ 0 := sub_ne_zero.mpr hy
      have hp := sq_pos_of_ne_zero this
      nlinarith [sq_nonneg (x-a+(y-b)/2)]