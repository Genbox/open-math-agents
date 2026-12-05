import OMAStatements.S_mo_310304

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_310304.main := by
  intro Ω inst μ K f hf h0
  constructor
  · intro u hu
    exact hf.comp_memLp h0 hu
  · exact hf.lipschitzWith_compLp h0