import OMAStatements.S_mo_221280

theorem OMA.solution : type_of% @OMA.S_mo_221280.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro p
    apply Prod.ext <;> simp
  · intro p
    apply Prod.ext <;> simp
  · intro p
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> simp_all <;> linarith