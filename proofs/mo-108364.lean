import OMAStatements.S_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => simp
  | cons v vs ih =>
    intro h
    have hv := h v (by simp)
    have ht : ∀ x ∈ vs, x = (1,0) ∨ x = (-1,0) ∨ x = (0,1) ∨ x = (0,-1) :=
      fun x hx => h x (by simp [hx])
    have hp := ih ht
    rcases hv with hv | hv | hv | hv <;> subst v <;> simp at * <;> omega