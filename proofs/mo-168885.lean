import OMAStatements.S_mo_168885
import Mathlib

namespace OMA.P168885
open OMA.S_mo_168885

lemma a1 : regCount 2 1 = 1 := by decide +kernel
lemma a2 : regCount 2 2 = 1 := by decide +kernel
lemma a3 : regCount 2 3 = 2 := by decide +kernel
lemma a4 : regCount 2 4 = 5 := by decide +kernel
lemma b3 : regCount 3 3 = 1 := by decide +kernel
lemma b4 : regCount 3 4 = 2 := by decide +kernel

end OMA.P168885

theorem OMA.solution : type_of% @OMA.S_mo_168885.main := by
  constructor
  · simp [List.range_succ, OMA.P168885.a1, OMA.P168885.a2, OMA.P168885.a3, OMA.P168885.a4]
  · simp [List.range_succ, OMA.P168885.b3, OMA.P168885.b4]
