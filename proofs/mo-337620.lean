import OMAStatements.S_mo_337620
open OMA.S_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hd h
    have hd0 : transform b d d = 0 := by simp [transform,h]
    have h00 : transform b d 0 = 0 := by simp [transform]
    refine ⟨hd0, ?_⟩
    intro hinj
    exact hd (hinj (hd0.trans h00.symm))
  · intro h
    simp [transform,h]
    abel