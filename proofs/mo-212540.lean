import OMAStatements.S_mo_212540

open Set

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hp
  let S : Set ℝ := {t | 0 < t ∧ c * |w t| < sSup (w '' Icc (0 : ℝ) t)}
  have hhit : ∀ ε > 0, ∃ t ∈ S, t < ε := by
    intro ε hε
    obtain ⟨t, ht, htε, hzero⟩ := hz ε hε
    obtain ⟨s, hs, hspos⟩ := hp t ht
    have hb : BddAbove (w '' Icc (0 : ℝ) t) := (isCompact_Icc.image hw).bddAbove
    have hsup : w s ≤ sSup (w '' Icc (0 : ℝ) t) := le_csSup hb ⟨s, hs, rfl⟩
    refine ⟨t, ⟨ht, ?_⟩, htε⟩
    simp only [hzero, abs_zero, mul_zero]
    linarith
  change sInf S = 0
  have hn : S.Nonempty := by obtain ⟨t, ht, _⟩ := hhit 1 (by norm_num); exact ⟨t, ht⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt hn
  · intro t ht
    exact ht.1.le
  · exact hhit