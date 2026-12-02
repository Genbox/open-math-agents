import OMAStatements.S_mo_280607
import Mathlib

open OMA.S_mo_280607

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have he := congrArg (fun p : Polynomial ℚ => p.eval 1 - p.eval (-1)) h
  norm_num at he