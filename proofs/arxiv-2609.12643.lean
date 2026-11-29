import OMAStatements.S_arxiv_2609_12643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12643.main := by
  intro R _
  constructor
  · intro h
    letI : IsDedekindFiniteMonoid R := ⟨fun hab => h _ _ hab⟩
    intro a b hab
    exact (isUnit_of_mul_isUnit_right hab).mul (isUnit_of_mul_isUnit_left hab)
  · intro h a b hab
    have hba : IsUnit (b*a) := h a b (by rw [hab]; exact isUnit_one)
    have hidem : (b*a)*(b*a) = b*a := by
      calc
        (b*a)*(b*a) = b*(a*b)*a := by simp [mul_assoc]
        _ = b*a := by rw [hab]; simp
    apply hba.mul_left_cancel
    simpa using hidem