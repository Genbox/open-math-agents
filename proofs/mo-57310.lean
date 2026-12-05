import OMAStatements.S_mo_57310

open OMA.S_mo_57310

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  have ha : a^2 = 1 := by
    apply Equiv.ext
    intro p
    rcases p with ⟨x,y⟩
    apply Prod.ext <;> simp [a, pow_succ, Equiv.Perm.mul_apply]
  have hb : b^4 = 1 := by
    apply Equiv.ext
    intro p
    rcases p with ⟨x,y⟩
    apply Prod.ext <;> simp [b, pow_succ, Equiv.Perm.mul_apply]
  have hab : (a*b)^4 = 1 := by
    apply Equiv.ext
    intro p
    rcases p with ⟨x,y⟩
    apply Prod.ext <;> simp [a,b, pow_succ, Equiv.Perm.mul_apply]
  have ht : ∀ p : ℤ × ℤ, (a*b^2) p = (p.1-1,p.2-1) := by
    intro ⟨x,y⟩
    simp [a,b, pow_succ, Equiv.Perm.mul_apply]
  refine ⟨ha,hb,hab,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ht]
    push_cast
    simp
    omega