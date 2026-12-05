import OMAStatements.S_mo_450236
open OMA.S_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ha : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
  have hdot : ∀ i j : Fin 4, i ≠ j → dot i j = -1/3 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try contradiction) <;> norm_num [dot, unitVertex, vertices, Fin.sum_univ_succ] <;>
      field_simp <;> nlinarith [hs]
  refine ⟨?_, by dsimp [radius]; positivity, ?_⟩
  · intro i
    fin_cases i <;> norm_num [dot, unitVertex, vertices, Fin.sum_univ_succ] <;>
      field_simp <;> nlinarith [hs]
  · intro i j hij
    have h := hdot i j hij
    exact ⟨h, by rw [h]; dsimp [radius]; exact one_div_mul_cancel (ne_of_gt ha)⟩