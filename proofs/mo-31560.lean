import OMAStatements.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hnonzero
  have hu : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, hz⟩
      exact (mul_eq_zero.mp hz).resolve_left (hnonzero a ha)
    · intro hz
      subst z
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, by simp⟩
  constructor
  · exact hu
  · rw [hu]
    rfl