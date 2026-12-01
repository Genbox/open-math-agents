import OMAStatements.S_mo_207421

theorem OMA.solution : type_of% @OMA.S_mo_207421.main := by
  intro a b c ap bp cp h
  refine ⟨((b * cp - bp * c) / (a * bp - ap * b), (ap * c - a * cp) / (a * bp - ap * b)), ?_, ?_⟩
  · constructor <;> dsimp only <;> ring_nf <;> field_simp [show a * bp - b * ap ≠ 0 by simpa [mul_comm] using h, show -(ap * b) + bp * a ≠ 0 by intro he; apply h; nlinarith [he]] <;> ring
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply Prod.ext
    · apply (eq_div_iff h).2
      linear_combination bp * hx - b * hy
    · apply (eq_div_iff h).2
      linear_combination a * hy - ap * hx