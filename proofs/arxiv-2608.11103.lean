import OMAStatements.S_arxiv_2608_11103
import Mathlib

open OMA.S_arxiv_2608_11103

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11103.main := by
  intro n _ _ R _ i j hij a b
  unfold elementary
  have hz : Matrix.single i j a * Matrix.single i j b = 0 := by
    apply Matrix.single_mul_single_of_ne
    exact hij.symm
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hz]
  ext x y
  simp [Matrix.single_apply]
  split_ifs <;> simp_all [add_comm]