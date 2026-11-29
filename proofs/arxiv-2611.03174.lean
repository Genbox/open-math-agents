import OMAStatements.S_arxiv_2611_03174

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_03174.main := by
  intro R M T _ _ _ _ _ _ hdiv htor z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul m t =>
    obtain ⟨r, hr, hrt⟩ := htor t
    obtain ⟨y, hy⟩ := hdiv m r hr
    rw [hy, TensorProduct.smul_tmul, hrt, TensorProduct.tmul_zero]
  | add x y hx hy => simp [hx, hy]