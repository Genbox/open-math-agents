import OMAStatements.S_mo_232727

theorem OMA.solution : type_of% @OMA.S_mo_232727.main := by
  intro h x y a dx hh hx hd
  subst dx
  constructor <;> field_simp <;> ring