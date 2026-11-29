import OMAStatements.S_arxiv_2609_23351

open OMA.S_arxiv_2609_23351

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23351.main := by
  intro R _ I J K x hx a ha b hb
  have hab : a * b ∈ ann (coproduct I J) := by
    intro c hc
    have hac : c * a ∈ J := hc a ha
    have hzero := hb (c * a) hac
    calc
      (a * b) * c = b * (c * a) := by ring
      _ = 0 := hzero
  have hx' := hx (a * b) hab
  simpa [mul_assoc] using hx'