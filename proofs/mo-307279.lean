import OMAStatements.S_mo_307279
import Mathlib

open OMA.S_mo_307279

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V inst1 inst2 inst3 inst4 inst5 ρ
  exact ⟨ρ.averageMap, ρ.averageMap_invariant, ρ.averageMap_id⟩