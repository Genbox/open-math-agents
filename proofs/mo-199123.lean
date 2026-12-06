import OMAStatements.S_mo_199123

theorem OMA.solution : type_of% @OMA.S_mo_199123.main := by
  intro V _ G
  exact G.connected_or_connected_compl