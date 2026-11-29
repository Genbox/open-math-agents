import OMAStatements.S_arxiv_2611_19668

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19668.main := by
  intro X a b c d
  classical
  constructor
  · rintro ⟨u, hu, hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y h
      rw [← hv x, ← hv y, h]
    · intro x
      rw [← hv x, hu]
    · intro x
      exact ⟨u x, hu x⟩
  · rintro ⟨hk, hc, ha⟩
    let u : X → X := fun x => if h : ∃ t, c t = x then d (Classical.choose h) else Classical.choose (ha x)
    refine ⟨u, ?_, ?_⟩
    · intro x
      dsimp only [u]
      split
      · rename_i hx
        rw [hc, Classical.choose_spec hx]
      · exact Classical.choose_spec (ha x)
    · intro x
      dsimp only [u]
      have hx : ∃ t, c t = c x := ⟨x,rfl⟩
      rw [dif_pos hx]
      exact hk _ _ (Classical.choose_spec hx)