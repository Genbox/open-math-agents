import OMAStatements.S_mo_190843

theorem OMA.solution : type_of% @OMA.S_mo_190843.main := by
  intro K U V W Z _ _ _ _ _ _ _ _ _ f g mX mY hcomm hmX hg z
  obtain ⟨v, rfl⟩ := hg z
  obtain ⟨u, rfl⟩ := hmX v
  refine ⟨TensorProduct.map f f u, ?_⟩
  have h := LinearMap.congr_fun hcomm u
  simpa using h