import OMAStatements.S_mo_240464

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h hA hB
  by_contra hn
  push_neg at hn
  obtain ⟨h1,h2⟩ := hn
  have ha : a*(e*h-f*g)=0 := by linear_combination e*h2-f*h1
  have hc : c*(e*h-f*g)=0 := by linear_combination g*h2-h*h1
  have ha0 : a=0 := (mul_eq_zero.mp ha).resolve_right hB
  have hc0 : c=0 := (mul_eq_zero.mp hc).resolve_right hB
  apply hA
  simp [ha0,hc0]