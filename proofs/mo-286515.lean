import OMAStatements.S_mo_286515

open OMA.S_mo_286515

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  have f1 : F k 1 = -1 := by norm_num [F]
  have f2 : F k 2 = 1 := by simp [F, pow_add]; ring
  have g1 : G k 1 = -1 := by norm_num [G]
  have g2 : 0 < G k 2 := by
    have hp : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simp [G, pow_add]
    nlinarith
  have fcont : Continuous (F k) := by unfold F; fun_prop
  have gcont : Continuous (G k) := by unfold G; fun_prop
  constructor
  · have h : (0 : ℝ) ∈ Set.Icc (F k 1) (F k 2) := by simp [f1, f2]
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num) fcont.continuousOn h
    have hne1 : x ≠ 1 := by intro h; subst x; simp [f1] at hfx
    have hne2 : x ≠ 2 := by intro h; subst x; simp [f2] at hfx
    exact ⟨x, lt_of_le_of_ne hx.1 (Ne.symm hne1), lt_of_le_of_ne hx.2 hne2, hfx⟩
  · have h : (0 : ℝ) ∈ Set.Icc (G k 1) (G k 2) := by simp [g1, le_of_lt g2]
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc (by norm_num) gcont.continuousOn h
    have hne1 : x ≠ 1 := by intro h; subst x; simp [g1] at hgx
    have hne2 : x ≠ 2 := by intro h; subst x; linarith
    exact ⟨x, lt_of_le_of_ne hx.1 (Ne.symm hne1), lt_of_le_of_ne hx.2 hne2, hgx⟩