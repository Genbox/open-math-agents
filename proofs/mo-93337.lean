import OMAStatements.S_mo_93337

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h₁ h₂
  have h₃ := congrArg (fun x : ℝ => x * (c*d)) h₁
  have h₄ := congrArg (fun x : ℝ => x * (a*d+b*c)) h₂
  nlinarith [sq_nonneg (c*d), sq_nonneg (a*d-b*c)]