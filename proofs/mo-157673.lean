import OMAStatements.S_mo_157673
import Mathlib

open OMA.S_mo_157673

theorem OMA.solution : type_of% @OMA.S_mo_157673.main := by
  intro B X F
  have hc : (axis B).card = 4*B+1 := by
    simp only [axis, Int.card_Icc]
    have h : (((2*B:ℕ):ℤ)+1 - -((2*B:ℕ):ℤ)) = ((4*B+1:ℕ):ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  calc
    (points B X F).card ≤ ((axis B).product (axis B)).card := Finset.card_filter_le _ _
    _ = (4*B+1)^2 := by simp [Finset.card_product, hc, pow_two]