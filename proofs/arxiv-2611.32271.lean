import OMAStatements.S_arxiv_2611_32271

open OMA.S_arxiv_2611_32271

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32271.main := by
  intro L _ _ _ hbot
  constructor
  · intro hl y z hjoin
    by_cases hy : y = ⊤
    · exact Or.inl hy
    by_cases hz : z = ⊤
    · exact Or.inr hz
    have hf := hl.left_distrib y y z
    rw [hjoin] at hf
    have hybot : y = ⊥ := by simpa [product, hy, hz] using hf
    exact Or.inr (by simpa [hybot] using hjoin)
  · intro hirr
    have hmcomm (x y : L) : product x y = product y x := by
      by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [product, hx, hy]
    have htop (v : L) : product ⊤ v = v := by
      by_cases hv : v = ⊤ <;> simp [product, hv]
    have hleft (x y z : L) : product x (y ⊔ z) = product x y ⊔ product x z := by
      by_cases hx : x = ⊤
      · subst x
        simp only [htop]
      by_cases hy : y = ⊤
      · subst y
        by_cases hz : z = ⊤ <;> simp [product, hx, hz]
      by_cases hz : z = ⊤
      · subst z
        simp [product, hx, hy]
      have hjoin : y ⊔ z ≠ ⊤ := fun h => (hirr y z h).elim hy hz
      simp [product, hx, hy, hz, hjoin]
    refine ⟨sup_assoc, sup_comm, sup_bot_eq, ?_, hmcomm, ?_, ?_, hleft, ?_⟩
    · intro x y z
      by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> by_cases hz : z = ⊤ <;>
        simp [product, hx, hy, hz, hbot]
    · intro x
      simp [product]
    · intro x
      simp [product, hbot]
    · intro x y z
      rw [hmcomm (x ⊔ y) z, hleft, hmcomm z x, hmcomm z y]