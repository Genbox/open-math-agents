import OMAStatements.S_arxiv_2610_07302
import Mathlib

open OMA.S_arxiv_2610_07302

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_07302.main := by
  intro r p q hr hp hpr hq hqr
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hd (x : ℝ) : green r x x = x*(r-x)/r := by
    simp only [green, min_self]
    field_simp
  have hdp : 0 ≤ green r p p := by rw [hd]; positivity
  have hdq : 0 ≤ green r q q := by rw [hd]; positivity
  refine ⟨hdp, hdq, ?_⟩
  by_cases hpq : p ≤ q
  · have he : green r p p * green r q q - (green r p q)^2 = p*(r-q)*(q-p)/r := by
      simp only [green, min_self, min_eq_left hpq]
      field_simp
      ring
    rw [he]
    positivity
  · have hqp : q ≤ p := le_of_not_ge hpq
    have he : green r p p * green r q q - (green r p q)^2 = q*(r-p)*(p-q)/r := by
      simp only [green, min_self, min_eq_right hqp]
      field_simp
      ring
    rw [he]
    positivity