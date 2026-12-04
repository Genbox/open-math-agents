import OMAStatements.S_mo_427978
open Set

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hex : ∀ i, ∃ a ∈ Icc (0 : ℝ) 1, f a = c i := by
    intro i
    exact intermediate_value_Icc (by norm_num) hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha using hex
  refine ⟨a, ha, ?_⟩
  intro i j hij
  by_contra h
  have hle : a j ≤ a i := le_of_not_gt h
  have hfij := hm (ha j).1 (ha i).1 hle
  rw [(ha j).2, (ha i).2] at hfij
  exact (not_le_of_gt (hc hij)) hfij