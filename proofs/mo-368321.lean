import OMAStatements.S_mo_368321

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hval ht
  constructor
  · simpa [hval] using ht.exp
  · have he := (hf x).exp
    have hv : Real.exp (f x) * (b + (g x)^2) = (Real.exp (f x) * g x) * g x + Real.exp (f x) * b := by ring
    rw [hv]
    exact he.mul hg