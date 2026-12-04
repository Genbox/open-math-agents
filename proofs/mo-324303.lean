import OMAStatements.S_mo_324303
open Set

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  dsimp
  let w : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1/2 : ℝ)
  have hw : ‖w‖ = (1/2 : ℝ) := by simp [w, EuclideanSpace.norm_single]
  have hwne : w ≠ 0 := by simp [w, EuclideanSpace.single_eq_zero_iff]
  constructor
  · intro y hy
    have h := norm_add_le y w
    rw [hw] at h
    linarith
  constructor
  · intro y
    simpa [w] using (hasFDerivAt_id y).add_const w
  · rintro ⟨φ, h1, h2⟩
    have h1z := h1 0 (by norm_num)
    have h2z := h2 0 (by norm_num)
    apply hwne
    simpa [w] using (h1z.symm.trans h2z).symm