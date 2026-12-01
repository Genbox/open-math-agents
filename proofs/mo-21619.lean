import OMAStatements.S_mo_21619

open OMA.S_mo_21619

theorem OMA.solution : type_of% @OMA.S_mo_21619.main := by
  intro a b ha
  constructor
  · simp [sol]
  · intro z
    have h : HasDerivAt (sol a b) ((b/a)*(Complex.exp (a*z)*a)) z := by
      unfold sol
      have he := (Complex.hasDerivAt_exp (a*z)).comp z
        ((hasDerivAt_const z a).mul (hasDerivAt_id z))
      convert! (hasDerivAt_const z (b/a)).mul (he.sub_const 1) using 1 <;> simp [Function.comp_def]
    convert h using 1
    dsimp [sol]
    field_simp
    ring