import OMAStatements.S_mo_248770

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  constructor
  · intro c p hp q hq a b ha hb hab
    rcases hp with ⟨hp1, hp2⟩
    rcases hq with ⟨hq1, hq2⟩
    constructor
    · change c ≤ a * p.1 + b * q.1
      have h1 := mul_nonneg ha (sub_nonneg.mpr hp1)
      have h2 := mul_nonneg hb (sub_nonneg.mpr hq1)
      have hc : a * c + b * c = c := by
        calc
          a * c + b * c = (a + b) * c := by ring
          _ = c := by rw [hab]; ring
      nlinarith
    · change a * p.2 + b * q.2 = 4 * (a * p.1 + b * q.1)
      rw [hp2, hq2]
      ring
  · intro l hl
    constructor
    · positivity
    · ring