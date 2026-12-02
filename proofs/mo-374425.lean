import OMAStatements.S_mo_374425

theorem OMA.solution : type_of% @OMA.S_mo_374425.main := by
  dsimp
  norm_num [Complex.ext_iff, Complex.I_re, Complex.I_im]