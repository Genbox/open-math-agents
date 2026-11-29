import OMAStatements.S_arxiv_2611_08203

open OMA.S_arxiv_2611_08203

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08203.main := by
  intro K _ _ n L G v
  have hq : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  constructor
  · intro hv
    simp [transformed, FiniteField.pow_card, FiniteField.pow_card_sub_one_eq_one _ hv]
  · intro hv
    simp [transformed, FiniteField.pow_card, hv, Nat.ne_of_gt hq]