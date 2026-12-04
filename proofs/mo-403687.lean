import OMAStatements.S_mo_403687
import Mathlib

open OMA.S_mo_403687

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V instK instV instM fin x y hx hy
  let ex := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let ey := LinearEquiv.toSpanNonzeroSingleton K V y hy
  let f := ex.symm.trans ey
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have hh := hg (ex 1)
  have hxx : (ex 1 : V) = x := by simp [ex]
  have hyy : (ey 1 : V) = y := by simp [ey]
  have hf : (f (ex 1) : V) = y := by simp [f, hyy]
  have hgx : g (ex 1 : V) = y := hh.symm.trans hf
  simpa [hxx] using hgx