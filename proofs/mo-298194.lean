import OMAStatements.S_mo_298194

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra! h
  have hfull (a : J) : μ (Ici (a : L)) = 1 :=
    le_antisymm (by simpa using measure_mono (μ := μ) (subset_univ (Ici (a : L)))) (h a a.property)
  have hnull (a : J) : μ ((Ici (a : L))ᶜ) = 0 := by
    rw [measure_compl (hm a a.property) (by rw [hfull]; norm_num), measure_univ, hfull, tsub_self]
  have hI : (⋂ a : J, Ici (a : L)) = {⊤} := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_singleton_iff]
    refine ⟨fun hx => le_antisymm le_top ?_, fun hx a => hx ▸ le_top⟩
    rw [← hSup]
    exact sSup_le fun a ha => hx ⟨a,ha⟩
  have hu : μ (⋃ a : J, (Ici (a : L))ᶜ) = 0 := measure_iUnion_null_iff.2 hnull
  rw [← compl_iInter, hI] at hu
  have hmTop : MeasurableSet ({⊤} : Set L) := by
    rw [← hI]
    exact MeasurableSet.iInter fun a => hm a a.property
  rw [measure_compl hmTop (by rw [hTop]; norm_num), measure_univ, hTop, tsub_zero] at hu
  exact one_ne_zero hu