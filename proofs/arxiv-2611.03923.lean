import OMAStatements.S_arxiv_2611_03923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_03923.main := by
  intro A _ h x y z
  calc
    x*y*z+x*z*y+y*x*z+y*z*x+z*x*y+z*y*x =
        (x+y+z)*(x+y+z)*(x+y+z) - (x+y)*(x+y)*(x+y) -
          (y+z)*(y+z)*(y+z) - (x+z)*(x+z)*(x+z) +
          x*x*x+y*y*y+z*z*z := by noncomm_ring
    _ = 0 := by rw [h, h, h, h, h, h, h]; simp