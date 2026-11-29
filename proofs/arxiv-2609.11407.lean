import OMAStatements.S_arxiv_2609_11407

open OMA.S_arxiv_2609_11407

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_11407.main := by
  intro R _ I J
  have identity : ∀ T : Set R, quotient I T = quotient I (quotient I (quotient I T)) := by
    intro T
    ext x
    constructor
    · intro hx y hy
      simpa [mul_comm] using hy x hx
    · intro hx y hy
      have hy' : y ∈ quotient I (quotient I T) := by
        intro z hz
        simpa [mul_comm] using hz y hy
      exact hx y hy'
  constructor
  · exact identity J
  · intro L hL
    rw [← hL]
    exact (identity (quotient I J)).symm