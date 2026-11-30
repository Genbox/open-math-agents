import OMAStatements.S_mo_193712

theorem OMA.solution : type_of% @OMA.S_mo_193712.main := by
  intro n G H j h
  have hsub : G.image (fun g => g j) ⊆ H.image (fun g => g j) := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, hf, heq⟩ := h g hg
    exact Finset.mem_image.mpr ⟨f, hf, heq⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le