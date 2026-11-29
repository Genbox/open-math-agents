import OMAStatements.S_arxiv_2607_05823
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_05823.main := by
  intro m h d hm hd hdh
  dsimp
  have hh : 0 < h := by linarith
  have hsub : 0 < h-d := by linarith
  have hadd : 0 < h+d := by linarith
  have hb : 0 < (h-d)*h*m := by positivity
  have ha : 0 < (h-d)*(h+d)*m := by positivity
  have hc : 0 < (h+d)*h*m := by positivity
  refine ⟨hb, ?_, ?_, ?_⟩
  · have hx : 0 < (h-d)*m*d := by positivity
    nlinarith [hx]
  · have hx : 0 < (h+d)*m*d := by positivity
    nlinarith [hx]
  · field_simp
    <;> ring