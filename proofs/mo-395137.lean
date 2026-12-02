import OMAStatements.S_mo_395137
open Set

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro A hcont hpos hpde hend
  have heq : ∀ t ∈ Ioo (0:ℝ) 1, A t = 1/2 := by
    intro t ht
    have h1 := hpde t ht 0 (by norm_num)
    have h2 := hpde t ht (1/2) (by norm_num)
    have hl : Real.log (2*A t) = 0 := by nlinarith
    have hh := Real.eq_one_of_pos_of_log_eq_zero (mul_pos (by norm_num) (hpos t ht)) hl
    linarith
  have hs : Ioo (0:ℝ) 1 ⊆ {t | A t = 1/2} := heq
  have hclosed : IsClosed {t | A t = 1/2} := isClosed_eq hcont continuous_const
  have hmem : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  have := closure_minimal hs hclosed hmem
  simp only [mem_setOf_eq] at this
  linarith