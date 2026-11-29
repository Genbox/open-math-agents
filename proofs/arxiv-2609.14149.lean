import OMAStatements.S_arxiv_2609_14149
import Mathlib

open OMA.S_arxiv_2609_14149

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_14149.main := by
  intro r s t hs ht h
  have hp : 0 < (s^2 - 4) * (t^2 - 4) := mul_pos (by nlinarith) (by nlinarith)
  have he : discriminator r s t = 4 - (s^2 - 4) * (t^2 - 4) / 4 := by
    unfold discriminator
    nlinarith [sq_nonneg (s*t - 2*r)]
  linarith