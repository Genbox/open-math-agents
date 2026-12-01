import OMAStatements.S_mo_209609

open OMA.S_mo_209609

theorem OMA.solution : type_of% @OMA.S_mo_209609.main := by
  intro k a b y hk hy
  have hd : HasDerivAt (fun t : ℝ => k*t) k y := by
    simpa using (hasDerivAt_id y).const_mul k
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  field_simp
  <;> ring