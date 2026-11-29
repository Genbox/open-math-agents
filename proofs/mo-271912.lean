import OMAStatements.S_mo_271912

theorem OMA.solution : type_of% @OMA.S_mo_271912.main := by
  intro a b c d t ht
  constructor <;> intro h
  · have hh := congrArg (fun x : ℝ => x*t) h
    field_simp at hh
    nlinarith
  · have e : b = (d-a+t*c)*t := by nlinarith
    have hdiv : b/t = d-a+t*c := (div_eq_iff ht).2 e
    rw [hdiv]
    ring