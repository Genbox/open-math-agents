import OMAStatements.S_mo_180963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have hb : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases h : n % 4 <;>
    simp [Nat.add_mod, Nat.pow_mod, h] <;> omega