import OMAStatements.S_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hp hb g
  have hfinite : (Subgroup.zpowers g : Set G).Finite := (hp g).finite_zpowers
  have hle : orderOf g ≤ M := by
    simpa [Nat.card_zpowers] using hb (Subgroup.zpowers g) hfinite
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial (hp g).orderOf_pos hle)