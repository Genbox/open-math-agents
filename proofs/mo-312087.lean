import OMAStatements.S_mo_312087

open Complex MeasureTheory
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_312087.main := by
  intro c w R h
  exact circleIntegral.integral_sub_inv_of_mem_ball h