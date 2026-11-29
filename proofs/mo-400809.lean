import OMAStatements.S_mo_400809

open Set OMA.S_mo_400809

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t ht₀ ht₁
  have he : A \ B t = Ioc t 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x,y⟩
    simp only [A, B, mem_sdiff, mem_prod, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hx₀,hx₁⟩, hy⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun h => hn ⟨⟨hx₀,h⟩,hy⟩),hx₁⟩,hy⟩
    · rintro ⟨⟨hx₀,hx₁⟩,hy⟩
      exact ⟨⟨⟨ht₀.trans hx₀.le,hx₁⟩,hy⟩,fun h => hx₀.not_ge h.1.2⟩
  have hb (x y : ℝ) (hx : x = t ∨ x = 1) (hy : y ∈ Icc 0 1) :
      (x,y) ∈ frontier (A \ B t) := by
    rw [he, frontier, closure_prod_eq, closure_Ioc ht₁.ne, isClosed_Icc.closure_eq,
      interior_prod_eq, interior_Ioc, interior_Icc]
    refine ⟨⟨?_,hy⟩,?_⟩
    · rcases hx with rfl | rfl
      · exact ⟨le_rfl,ht₁.le⟩
      · exact ⟨ht₁.le,le_rfl⟩
    · intro h
      rcases hx with rfl | rfl
      · exact (lt_irrefl _) h.1.1
      · exact (lt_irrefl 1) h.1.2
  have hsum : t + (1 - t) = 1 := by ring
  have hwidth : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨t,0,1-t,by linarith,?_⟩
  rw [zero_add, hsum]
  exact ⟨hb t 0 (Or.inl rfl) (by norm_num),
    hb 1 0 (Or.inr rfl) (by norm_num),
    hb t (1-t) (Or.inl rfl) hwidth,
    hb 1 (1-t) (Or.inr rfl) hwidth,
    fun h => ht₁.not_ge h.1.2⟩