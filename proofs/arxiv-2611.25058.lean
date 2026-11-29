import OMAStatements.S_arxiv_2611_25058

open OMA.S_arxiv_2611_25058

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25058.main := by
  intro V _ _ f
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y z <;> constructor <;>
    simp only [u₁, u₂, u₃, u₄] <;> ring