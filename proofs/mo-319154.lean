import OMAStatements.S_mo_319154
import Mathlib

open OMA.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  obtain ⟨d, hd, hsmall⟩ := exists_pos_mul_lt hB (C*A)
  let e := min d 1 / 2
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by dsimp [e]; have := min_le_right d (1 : ℝ); linarith
  have hed : e ≤ d := by dsimp [e]; have := min_le_left d (1 : ℝ); linarith
  have he2d : e^2 ≤ d := by nlinarith
  have hCA : 0 ≤ C*A := mul_nonneg hC (le_of_lt hA)
  have hlt : C*A*e^2 < B :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left he2d hCA) hsmall
  have hp : 0 < e^2 := sq_pos_of_pos he
  have hm := mul_lt_mul_of_pos_right hlt hp
  refine ⟨e, he, ?_⟩
  nlinarith