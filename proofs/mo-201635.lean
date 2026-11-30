import OMAStatements.S_mo_201635

theorem OMA.solution : type_of% @OMA.S_mo_201635.main := by
  intro n
  let s := (Finset.range n).image (fun k => 2 * k + 1)
  refine ⟨s, ?_, ?_, ?_⟩
  · dsimp [s]
    rw [Finset.card_image_iff.mpr ?_, Finset.card_range]
    intro a ha b hb h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    omega
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hab
    omega