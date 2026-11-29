import OMAStatements.S_arxiv_2611_07992

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07992.main := by
  classical
  intro n k hk C hcover hprivate
  choose p hp hother using hprivate
  have hinj : Function.Injective p := by
    intro i j heq
    by_contra hij
    have hm : p i ∈ C j := by rw [heq]; exact hp j
    exact (hother i j (Ne.symm hij)) hm
  have hkn : k ≤ n := by
    have h := Fintype.card_le_of_injective p hinj
    simpa using h
  refine ⟨hkn, ?_⟩
  intro i
  let P : Finset (Fin n) := (Finset.univ.erase i).image p
  have hdisj : Disjoint (C i) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
    have hji : i ≠ j := by
      have : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Ne.symm this
    exact (hother j i hji) hx
  have hcard : P.card = k-1 := by
    dsimp [P]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : (C i).card + P.card ≤ n := by
    calc
      (C i).card + P.card = (C i ∪ P).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega