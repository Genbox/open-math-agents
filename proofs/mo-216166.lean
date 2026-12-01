import OMAStatements.S_mo_216166

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  dsimp only
  simp [Polynomial.derivative_pow, Polynomial.C_0, Polynomial.C_1, map_ofNat]
  ring