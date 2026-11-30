import OMAStatements.S_mo_180976
open OMA.S_mo_180976

theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  constructor
  · intro a b c
    simp [Matrix.det_fin_two]
    ring
  · decide +kernel