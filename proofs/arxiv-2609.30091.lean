import OMAStatements.S_arxiv_2609_30091

open OMA.S_arxiv_2609_30091

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30091.main := by
  intro R M _ _ _ F₁ F₂ L hL₁ hL₂ htop₁ htop₂
  have transfer : ∀ (F G : Set (Ideal R)), L ∈ F → L ∈ G →
      (∀ J ∈ G, ∃ I ∈ F, I ≤ J) → reduced (M := M) F L →
      reduced (M := M) G L ∧ torsion (M := M) F = torsion (M := M) G ∧ torsion (M := M) F = {m | killed L m} := by
    intro F G hLF hLG hco hred
    have hredG : reduced (M := M) G L := by
      intro J hJ m hm
      obtain ⟨I, hI, hIJ⟩ := hco J hJ
      apply hred I hI m
      intro r hr
      exact hm r (hIJ hr)
    have htF : torsion (M := M) F = {m | killed L m} := by
      ext m
      constructor
      · rintro ⟨I, hI, hm⟩
        exact hred I hI m hm
      · intro hm
        exact ⟨L, hLF, hm⟩
    have htG : torsion (M := M) G = {m | killed L m} := by
      ext m
      constructor
      · rintro ⟨I, hI, hm⟩
        exact hredG I hI m hm
      · intro hm
        exact ⟨L, hLG, hm⟩
    exact ⟨hredG, htF.trans htG.symm, htF⟩
  constructor
  · exact transfer F₁ F₂ hL₁ hL₂
  · intro hco hred
    obtain ⟨hr, he, ht⟩ := transfer F₂ F₁ hL₂ hL₁ hco hred
    exact ⟨hr, he.symm, ht⟩