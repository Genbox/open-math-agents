import OMAStatements.S_mo_207060

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq hp hq
  have heq : crossProduct ω p = crossProduct ω q := by
    apply add_left_cancel (a := v)
    rw [hp, hq]
  have hz : crossProduct ω (p - q) = 0 := by
    rw [map_sub, heq, sub_self]
  refine ⟨hz, ?_⟩
  intro hi
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hi) hz