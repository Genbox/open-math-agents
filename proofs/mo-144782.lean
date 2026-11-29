import OMAStatements.S_mo_144782
import Mathlib

open Polynomial OMA.S_mo_144782

theorem OMA.solution : type_of% @OMA.S_mo_144782.main := by
  intro b
  have h2 : (C (2 : ℝ) : ℝ[X]) = 2 := by simpa using map_ofNat C 2
  have h3 : (C (3 : ℝ) : ℝ[X]) = 3 := by simpa using map_ofNat C 3
  constructor
  · rw [Matrix.charpoly_fin_two]
    simp [h2, h3]
    ring
  · rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.one_apply, h2, h3]
    ring
