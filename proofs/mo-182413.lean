import OMAStatements.S_mo_182413
import Mathlib

open OMA.S_mo_182413

namespace OMA.Am49_182413

lemma key : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = 1 / Real.sqrt 2 := by
  have h : Real.cos (2 * (Real.pi / 8)) = Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [← h, h2, Real.cos_pi_div_four]
  have : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

lemma deg (n : ℕ) : ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ^ n).totalDegree ≤ 2 * n := by
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have : (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  calc n * _ ≤ n * 2 := Nat.mul_le_mul_left _ this
    _ = 2 * n := by ring

end OMA.Am49_182413

theorem OMA.solution : type_of% @OMA.S_mo_182413.main := by
  intro n
  refine ⟨(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ n, OMA.Am49_182413.deg n, ?_⟩
  simp only [map_pow, map_sub, MvPolynomial.aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h2 : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [OMA.Am49_182413.key, h2, one_div, one_div, inv_pow]
