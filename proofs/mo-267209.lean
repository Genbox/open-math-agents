import OMAStatements.S_mo_267209

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  constructor
  · intro p q r hp hpq hqr hsum
    have inv_le (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
        (1 : ℚ) / b ≤ 1 / a := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast ha
      · exact_mod_cast hab
    have hr2 : 2 ≤ r := by omega
    have hrpos : (0 : ℚ) < 1 / r := one_div_pos.mpr (by exact_mod_cast (show 0 < r by omega))
    by_cases hp4 : 4 ≤ p
    · have h1 := inv_le 4 p (by omega) hp4
      have h2 := inv_le 4 q (by omega) (by omega)
      have h3 := inv_le 4 r (by omega) (by omega)
      norm_num at h1 h2 h3 ⊢
      linarith
    · have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with rfl | rfl
      · by_cases hq5 : 5 ≤ q
        · have h2 := inv_le 5 q (by omega) hq5
          have h3 := inv_le 5 r (by omega) (by omega)
          norm_num at h2 h3 ⊢
          linarith
        · have hq234 : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases hq234 with rfl | rfl | rfl
          · norm_num at hsum
            linarith
          · have hr7 : 7 ≤ r := by
              by_contra hn
              have hr6 : r ≤ 6 := by omega
              have hl := inv_le r 6 (by omega) hr6
              norm_num at hl hsum
              linarith
            have h3 := inv_le 7 r (by omega) hr7
            norm_num at h3 ⊢
            linarith
          · have hr5 : 5 ≤ r := by
              by_contra hn
              have hr4 : r = 4 := by omega
              subst r
              norm_num at hsum
            have h3 := inv_le 5 r (by omega) hr5
            norm_num at h3 ⊢
            linarith
      · by_cases hq4 : 4 ≤ q
        · have h2 := inv_le 4 q (by omega) hq4
          have h3 := inv_le 4 r (by omega) (by omega)
          norm_num at h2 h3 ⊢
          linarith
        · have hq3 : q = 3 := by omega
          subst q
          have hr4 : 4 ≤ r := by
            by_contra hn
            have hr3 : r = 3 := by omega
            subst r
            norm_num at hsum
          have h3 := inv_le 4 r (by omega) hr4
          norm_num at h3 ⊢
          linarith
  · norm_num