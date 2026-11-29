import OMAStatements.S_arxiv_2606_10629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_10629.main := by
  intro P _ f hheight hdec x
  by_contra hne
  have h1 : f (f x) < f x := lt_of_le_of_ne (hdec (f x)) hne
  have h2 : f x < x := lt_of_le_of_ne (hdec x) (by
    intro he
    apply hne
    rw [he]
    exact he)
  exact hheight _ _ _ h1 h2