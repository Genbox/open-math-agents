import OMAStatements.S_mo_453607

open OMA.S_mo_453607

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have hd : (rays i).det = -1 := by
    simp [rays, Matrix.det_fin_two]
  refine ⟨hd, ?_⟩
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hd]
  exact isUnit_neg_one