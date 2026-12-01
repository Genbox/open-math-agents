import OMAStatements.S_mo_207536

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_207536.main := by
  intro R _ Y n
  by_cases hn : n = 0
  · subst n
    simp
  · have hn1 : 1 ≤ n := by omega
    have hx : coeff n (X * Y.expand 2 (by decide)) = coeff (n - 1) (Y.expand 2 (by decide)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1]
      exact coeff_succ_X_mul _ _
    by_cases he : 2 ∣ n
    · have he' : ¬ 2 ∣ n - 1 := by omega
      simp [add_mul, hx, coeff_expand, he, he']
    · have he' : 2 ∣ n - 1 := by omega
      have hd : (n - 1) / 2 = n / 2 := by omega
      simp [add_mul, hx, coeff_expand, he, he', hd]