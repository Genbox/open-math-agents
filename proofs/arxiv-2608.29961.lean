import OMAStatements.S_arxiv_2608_29961
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29961.main := by
  intro R _ hid hreg r x y
  constructor
  · simp only [mul_add, add_mul]
  · calc
      r*(x*y)*r = r*x*y*r := by simp only [mul_assoc]
      _ = r*x*r*y*r := hreg r x y
      _ = (r*x)*(r*r)*y*r := by rw [hid]
      _ = (r*x*r)*(r*y*r) := by simp only [mul_assoc]