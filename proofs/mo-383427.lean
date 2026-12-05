import OMAStatements.S_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  dsimp
  let z := (1+x)*Real.exp (-t)-1
  let ut := -Real.exp (-t)*f z - (1+x)*(Real.exp (-t))^2*f' z
  let ux := Real.exp (-t)*f z + (1+x)*(Real.exp (-t))^2*f' z
  refine ⟨ut, ux, ?_, ?_, ?_⟩
  · have he := ((hasDerivAt_id t).neg.exp)
    have hz := (he.const_mul (1+x)).sub_const 1
    have hz2 : HasDerivAt (fun s : ℝ => (1+x)*Real.exp (-s)-1) ((1+x)*(-Real.exp (-t))) t := by
      simpa using hz
    have hfz : HasDerivAt (fun s : ℝ => f ((1+x)*Real.exp (-s)-1)) (f' z * ((1+x)*(-Real.exp (-t)))) t := (hf z).comp t hz2
    have hh := he.mul hfz
    simp only [Pi.mul_apply, Pi.neg_apply, id_eq] at hh
    have heq : Real.exp (-t)*(-1)*f z + Real.exp (-t)*(f' z*((1+x)*(-Real.exp (-t)))) = ut := by dsimp [ut]; ring
    change HasDerivAt (fun s => Real.exp (-s) * f ((1+x)*Real.exp (-s)-1)) _ t at hh
    rw [heq] at hh
    exact hh
  · have hv := ((hasDerivAt_id x).const_add 1)
    have hz := (hv.mul_const (Real.exp (-t))).sub_const 1
    have hz2 : HasDerivAt (fun y : ℝ => (1+y)*Real.exp (-t)-1) (Real.exp (-t)) x := by
      simpa using hz
    have hfz : HasDerivAt (fun y : ℝ => f ((1+y)*Real.exp (-t)-1)) (f' z * Real.exp (-t)) x := (hf z).comp x hz2
    have hh := (hv.mul_const (Real.exp (-t))).mul hfz
    simp only [Pi.mul_apply, id_eq, one_mul] at hh
    have heq : Real.exp (-t)*f z + (1+x)*Real.exp (-t)*(f' z*Real.exp (-t)) = ux := by dsimp [ux]; ring
    rw [heq] at hh
    have hfun : ((fun y : ℝ => (1+y)*Real.exp (-t)) * (fun y => f ((1+y)*Real.exp (-t)-1))) =
        (fun y => (1+y)*(Real.exp (-t)*f ((1+y)*Real.exp (-t)-1))) := by
      funext y; simp [mul_assoc]
    rw [hfun] at hh
    exact hh
  · dsimp [ut, ux]
    ring