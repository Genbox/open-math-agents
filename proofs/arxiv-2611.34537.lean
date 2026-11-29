import OMAStatements.S_arxiv_2611_34537

open OMA.S_arxiv_2611_34537

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34537.main := by
  classical
  intro X Y _ _ edge weight h
  obtain ⟨hnonneg, hzero, hrow, hcol⟩ := h
  let neighbours (x : X) : Finset Y := Finset.univ.filter (edge x)
  have hall (S : Finset X) : S.card ≤ (S.biUnion neighbours).card := by
    let N := S.biUnion neighbours
    have hsum (x : X) (hx : x ∈ S) :
        (∑ y ∈ N, weight x y) = ∑ y : Y, weight x y := by
      apply Finset.sum_subset (Finset.subset_univ N)
      intro y _ hy
      apply hzero x y
      intro he
      exact hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    have hcard : (S.card : ℝ) ≤ (N.card : ℝ) := calc
      (S.card : ℝ) = ∑ x ∈ S, (1 : ℝ) := by simp
      _ = ∑ x ∈ S, ∑ y ∈ N, weight x y :=
        Finset.sum_congr rfl fun x hx => ((hsum x hx).trans (hrow x)).symm
      _ = ∑ y ∈ N, ∑ x ∈ S, weight x y := Finset.sum_comm
      _ ≤ ∑ y ∈ N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun x _ _ => hnonneg x y)).trans (hcol y)
      _ = (N.card : ℝ) := by simp
    exact_mod_cast hcard
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbours).mp hall
  exact ⟨f, hf, fun x => (Finset.mem_filter.mp (hm x)).2⟩