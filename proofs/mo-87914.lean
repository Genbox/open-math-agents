import OMAStatements.S_mo_87914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  have hs : Real.sqrt (f-g^2) = |h| := by
    have : f-g^2 = h^2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  refine ⟨by rw [hf]; positivity, by rw [hf]; nlinarith [sq_nonneg h], ?_⟩
  rcases le_total 0 h with hh | hh
  · left; rw [hs, abs_of_nonneg hh]
  · right; rw [hs, abs_of_nonpos hh]; ring