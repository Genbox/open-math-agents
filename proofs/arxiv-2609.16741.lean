import OMAStatements.S_arxiv_2609_16741

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_16741.main := by
  intro R _ S t ht hmul hleast
  obtain ⟨a, ha⟩ := hleast (t*t) (hmul t ht t ht)
  let e := t*a
  have heq : t*a=e := rfl
  have hte : t*e=t := by dsimp [e]; linear_combination -ha
  have he : e*e=e := by dsimp [e]; linear_combination -a*ha
  let u := t+1-e
  let v := a*e+1-e
  have huv : u*v=1 := by
    dsimp [u,v]
    linear_combination (a-1)*hte + (1-a)*he + heq
  have hunit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
  refine ⟨e,u,he,hunit,?_,?_,?_⟩
  · dsimp [u]; linear_combination -hte + he
  · exact ⟨a, rfl⟩
  · exact ⟨t, by simpa [mul_comm] using hte.symm⟩