import OMAStatements.S_arxiv_2611_33548

open OMA.S_arxiv_2611_33548 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33548.main := by
  intro V _ _ K hHelly s hs hsize
  classical
  by_contra hfree
  have hother (v : s) :
      ∃ t, MaximalSimplex K t ∧ s.erase v ⊆ t ∧ t ≠ s := by
    by_contra! hn
    exact hfree ⟨v, v.property, hn⟩
  choose t hmax hsub hne using hother
  have hmissing (v : s) : (v : V) ∉ t v := by
    intro hv
    have hs' : s ⊆ t v := by
      intro w hw
      by_cases he : w = (v : V)
      · simpa [he] using hv
      · exact hsub v (Finset.mem_erase.mpr ⟨he, hw⟩)
    exact hne v (hs.2 _ (hmax v).1 hs')
  let F : Set (Finset V) := insert s (Set.range t)
  have hsF : s ∈ F := Set.mem_insert _ _
  have htF (v : s) : t v ∈ F := Set.mem_insert_of_mem _ (Set.mem_range_self v)
  have hmem {a : Finset V} (ha : a ∈ F) : ∃ x : V, s.erase x ⊆ a := by
    rcases Set.mem_insert_iff.mp ha with he | ⟨v, rfl⟩
    · subst a
      obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact ⟨x, Finset.erase_subset _ _⟩
    · exact ⟨v, hsub v⟩
  have hpair : ∀ a ∈ F, ∀ b ∈ F, ∃ w, w ∈ a ∧ w ∈ b := by
    intro a ha b hb
    obtain ⟨x, hx⟩ := hmem ha
    obtain ⟨y, hy⟩ := hmem hb
    have hw : ∃ w ∈ s, w ≠ x ∧ w ≠ y := by
      by_contra! hn
      have hxy : s ⊆ {x, y} := by
        intro w hw
        by_cases h : w = x
        · simp [h]
        · simp [hn w hw h]
      have hsmall := (Finset.card_le_card hxy).trans Finset.card_le_two
      omega
    obtain ⟨w, hws, hwx, hwy⟩ := hw
    exact ⟨w, hx (Finset.mem_erase.mpr ⟨hwx, hws⟩),
      hy (Finset.mem_erase.mpr ⟨hwy, hws⟩)⟩
  have hmaxF : ∀ a ∈ F, MaximalSimplex K a := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨v, rfl⟩
    · exact hs
    · exact hmax v
  obtain ⟨w, hw⟩ := hHelly F ⟨s, hsF⟩ hmaxF hpair
  let v : s := ⟨w, hw s hsF⟩
  exact hmissing v (hw (t v) (htF v))