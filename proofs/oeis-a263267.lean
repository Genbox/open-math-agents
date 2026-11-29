import OMAStatements.S_oeis_a263267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a263267.main := by
  have h : (1:ℕ)+1 = 2 := by omega
  intro n; rfl
