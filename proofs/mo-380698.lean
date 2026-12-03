import OMAStatements.S_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  constructor
  · intro p
    cases p
    rfl
  constructor
  · rintro ⟨x,y⟩
    simp [Prod.ext_iff, eq_comm]
  · refine ⟨{
      toFun := fun x => ⟨(x,x), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
    · rintro ⟨⟨x,y⟩, h⟩
      simp only at h
      subst y
      rfl
    · exact (continuous_id.prodMk continuous_id).subtype_mk _
    · exact continuous_fst.comp continuous_subtype_val