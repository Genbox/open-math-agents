import OMAStatements.S_mo_39936
import Mathlib

open OMA.S_mo_39936 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q ⟨e, he⟩
  refine ⟨e, he, fun e' he' => ?_⟩
  have h1 : p.quotient ≫ e'.hom = p.quotient ≫ e.hom := by rw [he, he']
  haveI : Epi p.quotient := p.epi
  exact Iso.ext (Epi.left_cancellation _ _ h1)
