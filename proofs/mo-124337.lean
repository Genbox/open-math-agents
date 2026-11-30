import OMAStatements.S_mo_124337

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  constructor
  · intro S h
    have hb : ∀ S ∈ (Finset.univ : Finset (ZMod 2 × ZMod 2)).powerset,
        OMA.S_mo_124337.good S → S.card ≤ 2 := by
      unfold OMA.S_mo_124337.good
      decide +kernel
    exact hb S (by simp) h
  · refine ⟨{((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 2), (1 : ZMod 2))}, ?_, ?_⟩
    · unfold OMA.S_mo_124337.good
      decide +kernel
    · decide +kernel