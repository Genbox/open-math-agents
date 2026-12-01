import OMAStatements.S_mo_227735

open OMA.S_mo_227735

theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  refine ⟨by simp [L], ?_, ?_, ?_⟩
  · simpa [L] using (((hasDerivAt_id t).mul_const (max a b)).const_add (a*x+b*y))
  · simpa [L] using ((((hasDerivAt_id x).const_mul a).add_const (b*y)).add_const (t*max a b))
  · simpa [L] using ((((hasDerivAt_id y).const_mul b).const_add (a*x)).add_const (t*max a b))