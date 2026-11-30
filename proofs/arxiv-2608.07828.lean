import OMAStatements.S_arxiv_2608_07828

open scoped BigOperators
open OMA.S_arxiv_2608_07828

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_07828.main := by
  classical
  intro n S u hu hmax v hv
  have hid : 2 * (dot u u - dot u v) =
      (dot u u - dot v v) + dot (u - v) (u - v) := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hnonneg : 0 ≤ dot (u - v) (u - v) := by
    simp only [dot, Pi.sub_apply]
    exact Finset.sum_nonneg fun i hi => mul_self_nonneg _
  have hbound := hmax v hv
  refine ⟨hid, ?_, ?_⟩
  · linarith
  · constructor
    · intro h
      have hz : dot (u - v) (u - v) = 0 := by linarith
      have hs : ∀ i : Fin n, (u i - v i) * (u i - v i) = 0 := by
        have hz' : (∑ i : Fin n, (u i - v i) * (u i - v i)) = 0 := hz
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => mul_self_nonneg _)).mp hz' i (Finset.mem_univ i)
      funext i
      have := hs i
      nlinarith [sq_nonneg (u i - v i)]
    · rintro rfl
      rfl