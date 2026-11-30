import OMAStatements.S_mo_141603
import Mathlib

open OMA.S_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · unfold F; fun_prop
  · simp [F]
  · simpa [F] using Complex.sin_two_pi