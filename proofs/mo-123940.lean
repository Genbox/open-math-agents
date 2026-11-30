import OMAStatements.S_mo_123940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123940.main := by
  intro n f hbij hadd
  have hzero : f 0 = 0 := by
    have hh := hadd 0 0
    have hh' : f 0 + f 0 = f 0 + 0 := by simpa using hh.symm
    exact add_left_cancel hh'
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := f
      map_add' := hadd
      map_smul' := by
        intro c x
        fin_cases c
        · change f ((0 : ZMod 2) • x) = (0 : ZMod 2) • f x
          simp [hzero]
        · change f ((1 : ZMod 2) • x) = (1 : ZMod 2) • f x
          simp }
  exact ⟨LinearEquiv.ofBijective L hbij, fun x => rfl⟩