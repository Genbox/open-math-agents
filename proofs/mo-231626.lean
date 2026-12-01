import OMAStatements.S_mo_231626

open OMA.S_mo_231626

theorem OMA.solution : type_of% @OMA.S_mo_231626.main := by
  intro a b c d e f u v
  have hx : deriv (fun x => H a b c d e f x v) = (fun x => b+2*d*x+e*v) := by
    funext x
    simp (disch := fun_prop) [H, deriv_fun_add, deriv_fun_mul]
    ring
  have hy : ∀ x, deriv (fun y => H a b c d e f x y) = (fun y => c+e*x+2*f*y) := by
    intro x
    funext y
    simp (disch := fun_prop) [H, deriv_fun_add, deriv_fun_mul]
    ring
  rw [hx, hy, show (fun x => deriv (fun y => H a b c d e f x y) 0) = (fun x => c+e*x) by
    funext x; rw [hy]; simp]
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h3,h2,h1⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num