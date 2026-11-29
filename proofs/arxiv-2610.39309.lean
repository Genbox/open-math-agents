import OMAStatements.S_arxiv_2610_39309

open OMA.S_arxiv_2610_39309

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39309.main := by
  intro R _ _ S b c hb hc hbn hcn hna ha
  apply hna
  constructor
  · exact hbn
  · intro u v hu hv he
    have hec : b*c = u*c+v*c := by rw [he]; ring
    rcases ha.2 (u*c) (v*c) (S.mul_mem hu hc) (S.mul_mem hv hc) hec with h | h
    · exact Or.inl ((mul_eq_zero.mp h).resolve_right hcn)
    · exact Or.inr ((mul_eq_zero.mp h).resolve_right hcn)