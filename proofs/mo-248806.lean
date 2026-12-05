import OMAStatements.S_mo_248806

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  dsimp only
  constructor
  · intro k hk hwin
    by_cases h : k = 1
    · subst k
      norm_num at hwin
    · have hk2 : 1 < k := by omega
      have hbad := hwin.2 1 hk2
      simp [h] at hbad
  · constructor
    · norm_num
    · constructor
      · norm_num
      · intro b hb
        interval_cases b <;> norm_num