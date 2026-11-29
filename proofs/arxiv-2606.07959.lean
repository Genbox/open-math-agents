import OMAStatements.S_arxiv_2606_07959
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07959.main := by
  intro x m n hx hm hn
  exact Nat.pow_sub_one_gcd_pow_sub_one x m n