import OMAStatements.S_mo_204784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  have hn := Complex.normSq_nonneg (q₁-z)
  constructor
  · linarith
  · constructor
    · intro h
      have hz : Complex.normSq (q₁-z) = 0 := by linarith
      have he : q₁-z=0 := Complex.normSq_eq_zero.mp hz
      exact (sub_eq_zero.mp he).symm
    · intro h
      subst z
      simp