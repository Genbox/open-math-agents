import OMAStatements.S_mo_134092

open OMA.S_mo_134092

theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  intro ι a b x ha hb hx hab
  constructor
  · rintro ⟨t, ht⟩
    have hi : ∃ i, a i ≠ b i := by
      by_contra h
      apply hab
      funext i
      by_contra hne
      exact h ⟨i,hne⟩
    obtain ⟨i, hi⟩ := hi
    have h01 : t = 0 ∨ t = 1 := by
      rcases ha i with ha0 | ha1 <;> rcases hb i with hb0 | hb1 <;>
        rcases hx i with hx0 | hx1 <;>
        first | (exfalso; apply hi; linarith) | (left; nlinarith [ht i]) | (right; nlinarith [ht i])
    rcases h01 with rfl | rfl
    · left
      funext i
      simpa using ht i
    · right
      funext i
      simpa using ht i
  · rintro (rfl | rfl)
    · exact ⟨0, by intro i; simp⟩
    · exact ⟨1, by intro i; simp⟩