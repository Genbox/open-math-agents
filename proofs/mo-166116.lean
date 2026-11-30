import OMAStatements.S_mo_166116

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  constructor
  · intro i
    fin_cases i <;> norm_num [u, v]
  constructor
  · norm_num [u, v, Fin.sum_univ_two]
  · rintro ⟨s, hs, q, hq, hv⟩
    have h1 := hq 1
    have h2 := hv 1
    simp [u] at h1
    have hqzero : q 1 = 0 := h1.resolve_left hs
    simp [v, hqzero] at h2