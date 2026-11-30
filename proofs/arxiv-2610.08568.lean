import OMAStatements.S_arxiv_2610_08568
import Mathlib

open OMA.S_arxiv_2610_08568

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_08568.main := by
  intro n
  induction n with
  | zero =>
    intro t ht hn
    norm_num at hn
    simp only [b, Nat.cast_zero, zero_mul, sub_zero, div_one]
    constructor <;> linarith
  | succ n ih =>
    intro t ht hn
    push_cast at hn
    have hn' : ((n:ℝ)+1)*t < 1 := by nlinarith
    have hp := ih t ht hn'
    have hden : 1-(n:ℝ)*t ≠ 0 := by nlinarith
    have hnum : 1-((n:ℝ)+1)*t ≠ 0 := by linarith
    constructor
    · rw [b, hp.1]
      push_cast
      field_simp
      ring
    · rw [b, hp.1]
      have he : 2 - ((1-((n:ℝ)+1)*t)/(1-(n:ℝ)*t))⁻¹ =
          (1-((n:ℝ)+2)*t)/(1-((n:ℝ)+1)*t) := by
        field_simp
        ring
      rw [he]
      apply div_pos <;> linarith