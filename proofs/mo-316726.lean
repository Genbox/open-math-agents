import OMAStatements.S_mo_316726

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  constructor
  · intro l m
    constructor
    · rintro ⟨u, v, hu, hv, huv, h⟩
      subst v
      have hz : (l - m) * u = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hu)
    · intro h
      subst m
      exact ⟨1, 1, by norm_num, by norm_num, rfl, by ring⟩
  · intro l u v huv hcomm hu hv
    subst v
    have hz : u * (u - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl ⟨h, h⟩
    · have h1 : u = 1 := sub_eq_zero.mp h
      exact Or.inr ⟨h1, h1⟩