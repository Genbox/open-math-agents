import OMAStatements.S_mo_225392
open OMA.S_mo_225392

theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  constructor
  · ext m
    simp only [Set.mem_inter_iff, upper, lower, torus, Set.mem_ofPred_eq]
    tauto
  constructor
  · intro h
    have hu : (!![1, 1; 0, 1] : Mat) ∈ upper := by norm_num [upper, Matrix.det_fin_two]
    have hl : (!![1, 1; 0, 1] : Mat) ∈ lower := by rw [← h]; exact hu
    norm_num [lower] at hl
  · intro t ht
    simp [upper, lower, Matrix.det_fin_two, ht]