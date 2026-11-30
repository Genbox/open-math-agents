import OMAStatements.S_arxiv_2610_03050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03050.main := by
  intro H _ _ x y τ hx hy
  constructor
  · rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hx, hy]
    simp only [mul_one, sq_abs]
    ring
  · rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, hx, hy]
    simp only [mul_one, sq_abs]
    ring