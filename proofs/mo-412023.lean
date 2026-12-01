import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have he : derivedSeries G k = ⊥ := by
    apply le_antisymm
    · calc
        derivedSeries G k ≤ derivedSeries G 1 := derivedSeries_antitone G hk
        _ = ⊥ := by rw [derivedSeries_one, commutator_eq_bot]
    · exact bot_le
  simp [he]