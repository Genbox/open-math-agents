import OMAStatements.S_arxiv_2611_22213

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22213.main := by
  intro M _ a b c d ha hb hc hd hdet hn
  refine ⟨fun x => (d x-1)/b x, b, fun x => (a x-1)/b x, ?_, hb, ?_, ?_⟩
  · exact (hd.sub continuous_const).div hb hn
  · exact (ha.sub continuous_const).div hb hn
  · intro x
    have hz := hn x
    have he := hdet x
    constructor
    · field_simp
      <;> ring
    constructor
    · rfl
    constructor
    · field_simp
      <;> linear_combination -he
    · field_simp
      <;> ring