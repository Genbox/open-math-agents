import OMAStatements.S_arxiv_2611_14802

open OMA.S_arxiv_2611_14802

private theorem swap_allowed {n : ℕ} (j : Fin (n + 1)) :
    Allowed (Equiv.swap 0 j) := by
  intro i
  by_cases hi : i = 0
  · exact Or.inr (Or.inl hi)
  by_cases hj : i = j
  · exact Or.inl (hj ▸ Equiv.swap_apply_right 0 j)
  exact Or.inr (Or.inr (Equiv.swap_apply_of_ne_of_ne hi hj))

private theorem allowed_eq_swap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h : Allowed σ) :
    σ = Equiv.swap 0 (σ 0) := by
  have hinv : σ (σ 0) = 0 := by
    rcases h (σ 0) with hs | hs | hs
    · exact hs
    · rw [hs, hs]
    · have h0 : σ 0 = 0 := σ.injective hs
      rw [h0, h0]
  apply Equiv.ext
  intro i
  by_cases hi : i = 0
  · subst i
    exact (Equiv.swap_apply_left 0 (σ 0)).symm
  by_cases hj : i = σ 0
  · rw [hj, hinv, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  rcases h i with hs | hs | hs
  · exact (hj (σ.injective (hs.trans hinv.symm))).elim
  · exact (hi hs).elim
  · exact hs

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14802.main := by
  classical
  intro n
  let e : {σ : Equiv.Perm (Fin (n + 1)) // Allowed σ} ≃ Fin (n + 1) :=
    { toFun := fun σ => σ.1 0
      invFun := fun j => ⟨Equiv.swap 0 j, swap_allowed j⟩
      left_inv := fun σ => Subtype.ext (allowed_eq_swap σ.1 σ.2).symm
      right_inv := Equiv.swap_apply_left 0 }
  have hc : Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // Allowed σ} = n + 1 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  refine ⟨by simpa only [Nat.card_eq_fintype_card] using hc, ?_⟩
  have hprod (σ : Equiv.Perm (Fin (n + 1))) :
      (∏ i, biadjacency n (σ i) i) = if Allowed σ then 1 else 0 := by
    by_cases h : Allowed σ
    · rw [if_pos h]
      exact Finset.prod_eq_one fun i _ => if_pos (h i)
    · rw [if_neg h]
      unfold Allowed at h
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [Matrix.permanent]
  simp_rw [hprod]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (Fintype.card_of_subtype _ (fun σ => by simp)).symm.trans hc