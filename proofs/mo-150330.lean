import OMAStatements.S_mo_150330

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hd : 0 < 2*t^2+3 := by positivity
  have hp : 0 < (t^2+1)/(2*t^2+3) := div_pos (by positivity) hd
  have hl : (t^2+1)/(2*t^2+3) < 1 := by
    apply (div_lt_one hd).2
    nlinarith [sq_nonneg t]
  refine ⟨hp, hl, ?_⟩
  intro z hz
  rw [hz] at hp hl
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hp
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hl
  omega