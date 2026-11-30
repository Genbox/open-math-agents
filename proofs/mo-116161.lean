import OMAStatements.S_mo_116161
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_116161.main := by
  intro K inst k l m s G D H hkl
  have hdim : Module.finrank K (Fin k → K) < Module.finrank K (Fin l → K) := by simpa using hkl
  have hker : LinearMap.ker G.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hyG : G *ᵥ y = 0 := by simpa using hy
  refine ⟨y,hy0,?_⟩
  simp [hyG]