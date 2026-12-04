import OMAStatements.S_mo_309764
open Set

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  dsimp
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · intro x hx
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  · intro x y
    simp only [Real.dist_eq]
    have he : (1 - |x-1|) - (1 - |y-1|) = |y-1| - |x-1| := by ring
    rw [he, abs_sub_comm]
    have h := abs_abs_sub_abs_le_abs_sub (x-1) (y-1)
    have hxy : (x-1)-(y-1) = x-y := by ring
    rwa [hxy] at h