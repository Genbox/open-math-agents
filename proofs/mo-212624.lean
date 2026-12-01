import OMAStatements.S_mo_212624

theorem OMA.solution : type_of% @OMA.S_mo_212624.main := by
  intro f fp hf h0
  dsimp
  constructor
  · simp [h0]
  constructor
  · simp [h0]
  · intro t
    have hx := (hf t).pow 2
    have hy := (((hf t).sub_const 1).pow 2).neg
    have ex : 2*(f t)^(2-1)*(fp t) = 2*fp t*f t-fp t*(1-f t-(1-f t)) := by ring
    have ey : -(2*(f t-1)^(2-1)*(fp t)) = 2*fp t*(1-f t)-fp t*(1-f t-(1-f t)) := by ring
    simp only [Nat.cast_ofNat] at hx hy
    rw [ex] at hx
    rw [ey] at hy
    exact ⟨hx, hy⟩