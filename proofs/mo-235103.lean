import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hf ha
  constructor
  · intro h t ht
    by_contra hn
    have hft : f t ≤ 0 := le_of_not_gt hn
    have hcont : ContinuousOn f (Set.Icc a t) := hf.mono (Set.Icc_subset_Icc le_rfl ht.2)
    have hz : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨hft, le_of_lt ha⟩
    obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc' ht.1 hcont hz
    exact h r ⟨hr.1, le_trans hr.2 ht.2⟩ hr0
  · intro h t ht
    exact ne_of_gt (h t ht)