import OMAStatements.S_mo_181931

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · simp [hr]
  · simp [hd, add_sub_cancel_left]
  · simpa [hd, add_sub_cancel_left] using hdeg