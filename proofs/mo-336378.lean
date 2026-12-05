import OMAStatements.S_mo_336378

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hMp : 0 < M + 1 := by linarith
  have hδ : 0 < ε^2 / (M + 1) := div_pos (sq_pos_of_pos hε) hMp
  obtain ⟨N, hN⟩ := hweak _ hδ
  refine ⟨N, ?_⟩
  intro i j hi hj
  have hsmall : d₀ i j * (M + 1) < ε^2 := (lt_div_iff₀ hMp).mp (hN i j hi hj)
  have hmul := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
  have hsq := hint i j
  have hnon := hh i j
  have hnonzero := h₀ i j
  nlinarith