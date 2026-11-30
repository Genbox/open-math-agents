import OMAStatements.S_mo_125470

open OMA.S_mo_125470

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G inst fin
  classical
  constructor
  · intro hc x y
    have h := hc (MonoidAlgebra.single x (1 : ℂ)) (MonoidAlgebra.single y 1)
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single] at h
    simp only [one_mul] at h
    by_contra hne
    have hh := congrArg (fun f : MonoidAlgebra ℂ G => f.coeff (x*y)) h
    simp [MonoidAlgebra.coeff_single_apply, hne] at hh
  · intro hc a b
    letI : CommGroup G := { inst with mul_comm := hc }
    exact mul_comm a b