import OMAStatements.S_mo_150654
import Mathlib

open OMA.S_mo_150654

namespace OMA.S_mo_150654.Aux

lemma c1 : prodCount 1 = 2 := by decide +kernel
lemma c2 : prodCount 2 = 7 := by decide +kernel
lemma c3 : prodCount 3 = 26 := by decide +kernel
lemma c4 : prodCount 4 = 90 := by decide +kernel
lemma c5 : prodCount 5 = 340 := by decide +kernel

end OMA.S_mo_150654.Aux

theorem OMA.solution : type_of% @OMA.S_mo_150654.main :=
  ⟨OMA.S_mo_150654.Aux.c1, OMA.S_mo_150654.Aux.c2, OMA.S_mo_150654.Aux.c3,
   OMA.S_mo_150654.Aux.c4, OMA.S_mo_150654.Aux.c5⟩
