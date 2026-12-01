import OMAStatements.S_mo_226453

theorem OMA.solution : type_of% @OMA.S_mo_226453.main := by
  intro t
  have heq : (fun n : ℕ => |t^n|^2) = fun n : ℕ => (|t|^2)^n := by
    funext n
    simp only [abs_pow, ← pow_mul, Nat.mul_comm]
  rw [heq, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  constructor <;> intro h <;> nlinarith [abs_nonneg t]