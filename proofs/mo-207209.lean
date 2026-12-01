import OMAStatements.S_mo_207209

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfx ha
  refine ⟨?_, ?_, mul_ne_zero ha (Real.exp_ne_zero _)⟩
  · intro z
    constructor
    · intro h
      have hz : (f z - c) * Real.exp (g z) = 0 := by linarith
      have hz' : f z - c = 0 := (mul_eq_zero.mp hz).resolve_right (Real.exp_ne_zero _)
      linarith
    · intro h
      simp [h]
  · have h := ((hf.sub_const c).mul ((Real.hasDerivAt_exp (g x)).comp x hg)).const_add c
    simpa [hfx] using h