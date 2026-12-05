import OMAStatements.S_mo_405249

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).pow 2 using 1
    all_goals try rfl
    all_goals try { funext s; ring }
    all_goals simp only [Pi.sub_apply, Pi.mul_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, sub_zero]
    all_goals ring
  · convert ((hasDerivAt_id x).sub (hasDerivAt_const x (c*t))).pow 2 using 1
    all_goals try rfl
    all_goals try { funext s; ring }
    all_goals simp only [Pi.sub_apply, Pi.mul_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, sub_zero]
    all_goals ring
  · ring
  · ring