import OMAStatements.S_mo_210619

theorem OMA.solution : type_of% @OMA.S_mo_210619.main := by
  intro x y z
  constructor
  · rintro ⟨hx, hy, hz, hsum, hlin⟩
    refine ⟨z, hz, ?_, ?_, ?_, rfl⟩ <;> linarith
  · rintro ⟨t, ht, htmax, rfl, rfl, rfl⟩
    constructor <;> try linarith
    constructor <;> try linarith
    constructor <;> try linarith
    constructor <;> linarith