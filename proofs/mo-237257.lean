import OMAStatements.S_mo_237257

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω inst μ n X c v hX hind hvar
  rw [variance_const_mul]
  have heq : (fun ω => ∑ i, X i ω) = ∑ i, X i := by funext ω; simp
  rw [heq, IndepFun.variance_sum]
  · simp [hvar, mul_assoc]
  · intro i hi
    exact hX i
  · intro i hi j hj hij
    exact hind i j hij