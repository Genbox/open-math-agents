import OMAStatements.S_arxiv_2611_32684
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32684.main := by
  intro α inst s₀ s hs
  classical
  by_cases he : s₀ = s
  · subst s
    simp
  · have hne : s \ s₀ ≠ ∅ := by
      intro h
      apply he
      exact Subset.antisymm hs (Finset.sdiff_eq_empty_iff_subset.mp h)
    rw [Finset.Icc_eq_image_powerset hs, Finset.sum_image]
    · have hsum := @Finset.sum_powerset_neg_one_pow_card α _ (s \ s₀)
      rw [if_neg hne] at hsum
      have eqsum : (∑ t ∈ (s \ s₀).powerset, (-1 : ℤ) ^ (s₀ ∪ t).card) =
          (-1 : ℤ) ^ s₀.card * ∑ t ∈ (s \ s₀).powerset, (-1 : ℤ) ^ t.card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hd : Disjoint s₀ t := by
          apply Finset.disjoint_left.mpr
          intro x hx hxt
          have := (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp ht) hxt)).2
          exact this hx
        rw [Finset.card_union_of_disjoint hd, pow_add]
      rw [eqsum, hsum]
      simp [he]
    · intro a ha b hb hab
      have ha' := Finset.mem_powerset.mp ha
      have hb' := Finset.mem_powerset.mp hb
      have := congrArg (fun x : Finset α => x \ s₀) hab
      simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr (by
        intro x hx hx0
        exact (Finset.mem_sdiff.mp (ha' hx)).2 hx0)), Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr (by
        intro x hx hx0
        exact (Finset.mem_sdiff.mp (hb' hx)).2 hx0))] using this