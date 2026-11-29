import OMAStatements.S_arxiv_2611_09425

open OMA.S_arxiv_2611_09425

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09425.main := by
  intro S T _ _ f hS hT
  rcases hS with ⟨hSn, hSa⟩
  rcases hT with ⟨hTn, hTa⟩
  constructor
  · intro hf
    exact hSn hf.1
  · intro s hs hs0
    exact ⟨hSa s hs.1 hs0, hTa s hs.2 hs0⟩