import OMAStatements.S_arxiv_2611_15540

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_15540.main := by
  intro P Q _ _ _ _ a b ha hb h
  letI : Fintype P := Fintype.ofFinite P
  have wf : WellFounded ((· < ·) : P → P → Prop) := wellFounded_lt
  have hab : ∀ x, a x = b x := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      have hx : b x ∈ a '' Set.Iic x := by rw [h x]; exact le_rfl
      obtain ⟨w, hw, he⟩ := hx
      have wx : w = x := by
        by_contra hne
        have hlt : w < x := lt_of_le_of_ne hw hne
        have eqb : b w = b x := (ih w hlt).symm.trans he
        exact hne (hb.1 eqb)
      simpa [wx] using he
  have heq : a = b := funext hab
  refine ⟨heq, ?_⟩
  intro x y
  constructor
  · intro hxy
    have hx : a x ∈ a '' Set.Iic y := ⟨x,hxy,rfl⟩
    rw [h y, ← hab y] at hx
    exact hx
  · intro hxy
    have hx : a x ∈ a '' Set.Iic y := by rw [h y, ← hab y]; exact hxy
    obtain ⟨z,hz,hez⟩ := hx
    exact (ha.1 hez) ▸ hz