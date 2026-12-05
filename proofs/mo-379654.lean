import OMAStatements.S_mo_379654

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V E _ _ v v₁ v₂ v₃ e e₁ e₂ e₃ hv1 hv2 hv3 he h1 h2 h3
  have hv1' := Finset.card_le_card hv1
  have hv2' := Finset.card_le_card hv2
  have hv3' := Finset.card_le_card hv3
  have he' := Finset.card_le_card he
  have hu1 := Finset.card_union_le e₁ e₂
  have hu2 := Finset.card_union_le (e₁ ∪ e₂) e₃
  omega