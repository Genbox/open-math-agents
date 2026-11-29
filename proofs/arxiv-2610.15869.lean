import OMAStatements.S_arxiv_2610_15869

open OMA.S_arxiv_2610_15869

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15869.main := by
  intro R M ι _ _ _ N hN m hm
  simp only [Submodule.mem_iInf]
  intro i
  apply hN i m
  apply Submodule.span_mono _ hm
  rintro x ⟨r, y, hr, rfl⟩
  simp only [Submodule.mem_iInf] at hr
  exact ⟨r, y, hr i, rfl⟩