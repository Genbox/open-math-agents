import OMAStatements.S_arxiv_2610_38655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_38655.main := by
  classical
  intro α _ E A δ hE hdown X
  constructor
  · rintro ⟨F, hF, hp, hmin, hX⟩
    exact ⟨F, hF, hp, hX⟩
  · rintro ⟨F, hF, hp, hX⟩
    let B := F.powerset.filter (fun G => 0 < δ G)
    have hmem : ∀ G, G ∈ B ↔ G ⊆ F ∧ 0 < δ G := by
      intro G
      simp [B]
    obtain ⟨G, hG, hmin⟩ := B.exists_min_image Finset.card ⟨F, (hmem F).2 ⟨Finset.Subset.rfl, hp⟩⟩
    obtain ⟨hGF, hpG⟩ := (hmem G).1 hG
    refine ⟨G, hdown F hF G hGF, hpG, ?_, ?_⟩
    · intro H hHG
      by_contra hn
      have hpH : 0 < δ H := lt_of_not_ge hn
      have hHF : H ⊆ F := hHG.subset.trans hGF
      have hc := hmin H ((hmem H).2 ⟨hHF, hpH⟩)
      exact (Finset.card_lt_card hHG).not_ge hc
    · intro x hx
      have hx' := Finset.mem_sdiff.mp (hX hx)
      exact Finset.mem_sdiff.mpr ⟨hx'.1, fun hxG => hx'.2 (hGF hxG)⟩