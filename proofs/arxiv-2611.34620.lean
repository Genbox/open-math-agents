import OMAStatements.S_arxiv_2611_34620
import Mathlib

open OMA.S_arxiv_2611_34620

private lemma after_mem {s : Finset ℤ} {x y : ℤ} :
    y ∈ after s x ↔ y ∈ s ∧ x + 3 ≤ y :=
  Finset.mem_filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34620.main := by
  constructor
  · intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases hs : s.Nonempty
      · let x := s.min' hs
        have hx : x ∈ s := Finset.min'_mem s hs
        have hmin : ∀ y ∈ s, x ≤ y := fun y hy => s.min'_le y hy
        have hproper : after s x ⊂ s := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨fun y hy => (after_mem.mp hy).1, ?_⟩
          intro he
          have hgap := (after_mem.mp (he.symm ▸ hx : x ∈ after s x)).2
          omega
        obtain ⟨t, ht⟩ := ih _ hproper
        exact ⟨insert x t, Greedy.select hx hmin ht⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨∅, Greedy.empty⟩
  · intro s t h
    induction h with
    | empty =>
      refine ⟨Finset.Subset.rfl, ?_, ?_⟩
      · intro x y hx
        simp at hx
      · intro u hu _
        simpa using Finset.card_le_card hu
    | @select s t x hx hfirst hrest ih =>
      obtain ⟨htsub, htind, htmax⟩ := ih
      have hts (y : ℤ) (hy : y ∈ t) := after_mem.mp (htsub hy)
      have hxt : x ∉ t := by
        intro h
        have := (hts x h).2
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact (hts y hy).1
      · intro y z hy hz hyz
        rcases Finset.mem_insert.mp hy with hyx | hyt
        · rcases Finset.mem_insert.mp hz with hzx | hzt
          · omega
          · simpa only [hyx] using (hts z hzt).2
        · rcases Finset.mem_insert.mp hz with hzx | hzt
          · have := (hts y hyt).2
            omega
          · exact htind hyt hzt hyz
      · intro u hu hui
        rw [Finset.card_insert_of_notMem hxt]
        by_cases hn : u.Nonempty
        · let z := u.min' hn
          have hz : z ∈ u := Finset.min'_mem u hn
          have hsub : u.erase z ⊆ after s x := by
            intro y hy
            obtain ⟨hyz, hyu⟩ := Finset.mem_erase.mp hy
            have hle : z ≤ y := u.min'_le y hyu
            have hlt : z < y := lt_of_le_of_ne hle (Ne.symm hyz)
            have hgap := hui hz hyu hlt
            have hfirst := hfirst z (hu hz)
            exact after_mem.mpr ⟨hu hyu, by omega⟩
          have hind : Independent (u.erase z) :=
            fun _ _ hy hy' hlt => hui (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hy') hlt
          have hcard := htmax _ hsub hind
          rw [Finset.card_erase_of_mem hz] at hcard
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp hn]