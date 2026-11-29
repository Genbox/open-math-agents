import OMAStatements.S_arxiv_2609_09714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09714.main := by
  constructor
  · intro z m hz hm
    constructor
    · intro h
      have he : z * (48329*z^2 - 156*m^2 - 161) = 0 := by nlinarith [h]
      have hz0 : z ≠ 0 := by omega
      have hq := (mul_eq_zero.mp he).resolve_left hz0
      omega
    · intro h
      nlinarith [h]
  · norm_num