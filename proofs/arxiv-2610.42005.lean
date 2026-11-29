import OMAStatements.S_arxiv_2610_42005

open OMA.S_arxiv_2610_42005

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_42005.main := by
  intro G _ _ _ A T hA hT
  let f : {a // a ∈ A} × {t // t ∈ T} → G := fun p => p.1.val + p.2.val
  have hcard : Fintype.card ({a // a ∈ A} × {t // t ∈ T}) = A.card * T.card := by simp
  have hinj : Function.Injective f ↔
      (∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T,
        a - a' = t - t' → a - a' = 0) := by
    constructor
    · intro hi a ha a' ha' t ht t' ht' heq
      have he : f (⟨a, ha⟩, ⟨t', ht'⟩) = f (⟨a', ha'⟩, ⟨t, ht⟩) := by
        dsimp [f]
        have hh := sub_eq_sub_iff_add_eq_add.mp heq
        simpa [add_comm] using hh
      have hp := hi he
      have haeq : a = a' := congrArg (fun p => p.1.val) hp
      simp [haeq]
    · intro hd p q hpq
      have he : p.1.val - q.1.val = q.2.val - p.2.val := by
        apply sub_eq_sub_iff_add_eq_add.mpr
        dsimp [f] at hpq
        simpa [add_comm] using hpq
      have hz := hd p.1.val p.1.property q.1.val q.1.property q.2.val q.2.property p.2.val p.2.property he
      have ha : p.1.val = q.1.val := sub_eq_zero.mp hz
      have ht : p.2.val = q.2.val := by
        dsimp [f] at hpq
        rw [ha] at hpq
        exact add_left_cancel hpq
      exact Prod.ext (Subtype.ext ha) (Subtype.ext ht)
  change (∀ g, ∃! p, f p = g) ↔ _
  rw [← Function.bijective_iff_existsUnique]
  rw [Fintype.bijective_iff_injective_and_card]
  rw [hcard, hinj]
  tauto