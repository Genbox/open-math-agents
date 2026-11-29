import OMAStatements.S_arxiv_2611_17198

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_17198.main := by
  intro X _ _ _ E s t hs hst
  have h := MeasureTheory.Measure.hausdorffMeasure_zero_or_top hst E
  constructor
  · intro hf
    rcases h with hz | ht
    · exact hz
    · exact (ne_of_lt hf ht).elim
  · intro hp
    rcases h with hz | ht
    · exact (ne_of_gt hp hz).elim
    · exact ht