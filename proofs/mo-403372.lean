import OMAStatements.S_mo_403372

open OMA.S_mo_403372

private theorem card_avoiding (n : ℕ) [NeZero n] (a b : ZMod n) (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = n-2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q hp hq hpq a b c d hab hcd
  let e := (ZMod.chineseRemainder hpq).toEquiv
  have hprod : (survivors p q hpq a b c d).map e.toEmbedding =
      ((Finset.univ.erase a).erase b) ×ˢ ((Finset.univ.erase c).erase d) := by
    ext z
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [survivors, e, and_assoc, and_comm, and_left_comm] using hx
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have hs : ZMod.chineseRemainder hpq (e.symm z) = z := e.apply_symm_apply z
      simpa [survivors, hs, and_assoc, and_comm, and_left_comm] using hz
  rw [← Finset.card_map e.toEmbedding, hprod, Finset.card_product,
    card_avoiding p a b hab, card_avoiding q c d hcd]