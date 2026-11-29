import OMAStatements.S_arxiv_2611_15026

open OMA.S_arxiv_2611_15026

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_15026.main := by
  intro p _ _ F _ _ _ _ u
  let χ := traceCharacter p F u
  have hsplit := Finset.sum_compl_add_sum (s := ({0} : Finset F)) (f := fun a => χ a)
  simp only [Finset.sum_singleton, AddChar.map_zero_eq_one] at hsplit
  change (∑ a ∈ ({0} : Finset F)ᶜ, χ a) = _
  by_cases hu : u = 0
  · rw [if_pos hu]
    have hχ : ∀ a : F, χ a = 1 := by
      intro a
      simp [χ, traceCharacter, hu]
    have htotal : (∑ a : F, χ a) = (Fintype.card F : ℂ) := by simp [hχ]
    rw [htotal] at hsplit
    exact (eq_sub_iff_add_eq).2 hsplit
  · rw [if_neg hu]
    have hχ : χ ≠ 1 := by
      intro he
      obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) F 1
      have h := congrArg (fun f : AddChar F ℂ => f (x / u)) he
      have e : ZMod.stdAddChar (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
        change ZMod.stdAddChar (Algebra.trace (ZMod p) F (x / u * u)) = 1 at h
        rw [div_mul_cancel₀ _ hu, hx] at h
        simpa only [AddChar.map_zero_eq_one] using h
      exact one_ne_zero (ZMod.injective_stdAddChar e)
    rw [AddChar.sum_eq_zero_of_ne_one hχ] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit