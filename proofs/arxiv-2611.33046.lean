import OMAStatements.S_arxiv_2611_33046

open OMA.S_arxiv_2611_33046

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33046.main := by
  classical
  intro A d h _ hd hmax
  let S := sumset A h
  have hend : h * d ∈ S := by
    unfold S sumset
    refine Finset.mem_image.mpr ⟨fun _ => ⟨d, hd⟩, Finset.mem_univ _, ?_⟩
    simp
  have hbound (a : ℕ) (ha : a ∈ S) : a ≤ h * d := by
    unfold S sumset at ha
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ha
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hmax (f i).val (f i).property) :
      (∑ i : Fin h, (f i).val) ≤ ∑ _ : Fin h, d)
  constructor
  · intro t ht
    have hpred : predecessor S t = h * d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro y hy
        exact hbound y (Finset.mem_filter.mp hy).1
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hend, ht⟩)
    change t - predecessor S t = t - h * d
    rw [hpred]
  · intro x hx hxpos hxlt
    have hmono (t : ℕ) : undershoot S t ≤ undershoot (S.erase x) t := by
      unfold undershoot predecessor
      apply Nat.sub_le_sub_left
      apply Finset.sup_mono
      intro y hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
    have hstrict : undershoot S x < undershoot (S.erase x) x := by
      have hl : x ≤ predecessor S x :=
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hx, le_rfl⟩)
      have hr : predecessor (S.erase x) x ≤ x - 1 := by
        apply Finset.sup_le
        intro y hy
        obtain ⟨he, hle⟩ := Finset.mem_filter.mp hy
        have hne := Finset.ne_of_mem_erase he
        change y ≤ x - 1
        omega
      unfold undershoot
      omega
    change total S (h * d) < total (S.erase x) (h * d)
    unfold total
    exact Finset.sum_lt_sum (fun t _ => hmono t)
      ⟨x, Finset.mem_range.mpr (by omega), hstrict⟩