import OMAStatements.S_mo_145702

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have h (s : ℝ) : HasDerivAt (fun t => y t + z t + x t) 0 s := by
    have heq : (-(1-α)*y s*w s - α*y s*z s) +
        ((1-α)*y s*w s + (α*y s-β)*z s) + β*z s = 0 := by ring
    change HasDerivAt (y + z + x) 0 s
    simpa only [heq] using ((hy s).add (hz s)).add (hx s)
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0