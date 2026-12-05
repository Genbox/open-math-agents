import OMAStatements.S_mo_25494
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  constructor
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hdu x) hf.neg
    rw [intervalIntegral.integral_neg, ha, hb] at h
    linarith
  · intro c x
    simpa using (hu x).add_const c