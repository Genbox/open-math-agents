import OMAStatements.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos
  have cross : ∀ j i, i ≤ j → f i < 0 → 0 < f j →
      ∃ k, i ≤ k ∧ k ≤ j ∧ f k = 0 := by
    intro j
    induction j with
    | zero =>
      intro i hij hi hj
      have : i = 0 := by omega
      subst i
      omega
    | succ j ih =>
      intro i hij hi hj
      have hij' : i ≤ j := by
        by_contra hn
        have : i = j + 1 := by omega
        subst i
        omega
      by_cases hz : f j = 0
      · exact ⟨j, hij', by omega, hz⟩
      · have hp : 0 < f j := by have := step j; omega
        obtain ⟨k, hki, hkj, hk⟩ := ih i hij' hi hp
        exact ⟨k, hki, by omega, hk⟩
  intro N
  obtain ⟨i, hiN, hi⟩ := neg N
  obtain ⟨j, hij, hj⟩ := pos i
  obtain ⟨k, hik, _, hk⟩ := cross j i hij hi hj
  exact ⟨k, by omega, hk⟩