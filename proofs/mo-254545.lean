import OMAStatements.S_mo_254545

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  constructor
  · intro h
    have h1 : 0 ≤ (-a)*ξ^2 := mul_nonneg (by linarith) (sq_nonneg ξ)
    have hτ : τ=0 := by nlinarith [sq_nonneg τ]
    have hz : (-a)*ξ^2=0 := by nlinarith
    have hs : ξ^2=0 := (mul_eq_zero.mp hz).resolve_left (by linarith)
    have hξ : ξ=0 := mul_self_eq_zero.mp (by simpa [pow_two] using hs)
    exact ⟨hτ,hξ⟩
  · ring