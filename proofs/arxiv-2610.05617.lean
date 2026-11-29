import OMAStatements.S_arxiv_2610_05617
import Mathlib

open OMA.S_arxiv_2610_05617

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05617.main := by
  intro P R instP instR instL target priority q held p p' hpp
  classical
  apply Prod.ext
  · funext x
    by_cases hxp : x = p <;> by_cases hxp' : x = p' <;>
      simp_all [step, eq_comm]
  · funext x
    by_cases ht : target p (q p) = target p' (q p')
    · by_cases hx : x = target p (q p) <;>
        simp_all [step, eq_comm]
      apply max_right_comm
    · by_cases hx : x = target p (q p) <;>
        by_cases hx' : x = target p' (q p') <;>
          simp_all [step, eq_comm]