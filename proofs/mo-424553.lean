import OMAStatements.S_mo_424553

theorem OMA.solution : type_of% @OMA.S_mo_424553.main := by
  intro p q
  constructor
  · have h : (1-p)-(1-q)=-(p-q) := by ring
    rw [h, abs_neg]
    ring
  · intro hp hp1
    apply abs_le.mpr
    constructor <;> linarith