import OMAStatements.S_mo_220490

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have hexpand : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    calc
      (P + Q) * (P + Q) = P * P + Q * Q + (P * Q + Q * P) := by noncomm_ring
      _ = P + Q + (P * Q + Q * P) := by rw [hP, hQ]
  rw [hexpand]
  constructor
  · intro h
    exact add_left_cancel (show (P + Q) + (P * Q + Q * P) = (P + Q) + 0 by simpa using h)
  · intro h
    simp [h]