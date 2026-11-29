import OMAStatements.S_arxiv_2611_08340

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08340.main := by
  classical
  intro R M _ _ _ S F hF
  constructor
  · intro h
    choose t ht using h
    let s : S := ∏ x ∈ F, t x
    have hg : ∀ x ∈ F, (s : R) • x = 0 := by
      intro x hx
      have hd : t x ∣ s := Finset.dvd_prod_of_mem t hx
      obtain ⟨u, hu⟩ := hd
      rw [hu, Submonoid.coe_mul, mul_comm (t x : R), mul_smul, ht x, smul_zero]
    refine ⟨s, ?_⟩
    intro x
    have hx : x ∈ Submodule.span R (F : Set M) := by rw [hF]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact hg x hx
    | zero => simp
    | add x y hx hy ihx ihy => simp [smul_add, ihx, ihy]
    | smul r x hx ih =>
        calc
          (s : R) • (r • x) = r • ((s : R) • x) := smul_comm _ _ _
          _ = 0 := by rw [ih, smul_zero]
  · rintro ⟨s, hs⟩ x
    exact ⟨s, hs x⟩