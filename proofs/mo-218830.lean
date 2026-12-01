import OMAStatements.S_mo_218830

theorem OMA.solution : type_of% @OMA.S_mo_218830.main := by
  intro R inst alg x h
  have hs : x*x + x*x = 0 := by
    calc
      x*x + x*x = -(x*x) + x*x := congrArg (fun y : R => y+x*x) h
      _ = 0 := neg_add_cancel _
  have h2 : (2 : ZMod 3) • (x*x) = 0 := by simpa [two_smul] using hs
  exact (smul_eq_zero.mp h2).resolve_left (by decide)