import OMAStatements.S_mo_211839

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0,1,0,-c/a], ![0,0,a,b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have hs : s=0 := by simpa using h 1
    have ht : t*a=0 := by simpa [hs] using h 2
    exact ⟨hs, (mul_eq_zero.mp ht).resolve_right ha⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [ha]