import OMAStatements.S_mo_176020
open OMA.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  constructor
  · intro t
    constructor
    · ext i; fin_cases i <;> simp [F]
    constructor
    · change HasDerivAt id 1 (0:ℂ)
      exact hasDerivAt_id _
    constructor
    · simpa [F, Pi.mul_def] using (hasDerivAt_id (0:ℂ)).mul_const t
    · simpa [F, Pi.mul_def] using (hasDerivAt_id (0:ℂ)).mul_const (t^2)
  constructor
  · intro u t; simp [F]; ring
  · intro x y z; refine ⟨(z-y)/2, x-z, (z+y)/2, ?_, ?_, ?_⟩ <;> ring