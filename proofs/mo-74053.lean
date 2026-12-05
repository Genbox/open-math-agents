import OMAStatements.S_mo_74053

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold D
    positivity
  · intro x y
    simp [D, dist_comm]
  · intro x y
    constructor
    · intro h
      have h0 : dist (x 0) (y 0) = 0 := by unfold D at h; have : 0 ≤ dist (x 1) (y 1) := dist_nonneg; have : 0 ≤ dist (x 2) (y 2) := dist_nonneg; have : 0 ≤ dist (x 3) (y 3) := dist_nonneg; have : 0 ≤ dist (x 0) (y 0) := dist_nonneg; linarith
      have h1 : dist (x 1) (y 1) = 0 := by unfold D at h; have : 0 ≤ dist (x 1) (y 1) := dist_nonneg; have : 0 ≤ dist (x 2) (y 2) := dist_nonneg; have : 0 ≤ dist (x 3) (y 3) := dist_nonneg; have : 0 ≤ dist (x 0) (y 0) := dist_nonneg; linarith
      have h2 : dist (x 2) (y 2) = 0 := by unfold D at h; have : 0 ≤ dist (x 1) (y 1) := dist_nonneg; have : 0 ≤ dist (x 2) (y 2) := dist_nonneg; have : 0 ≤ dist (x 3) (y 3) := dist_nonneg; have : 0 ≤ dist (x 0) (y 0) := dist_nonneg; linarith
      have h3 : dist (x 3) (y 3) = 0 := by unfold D at h; have : 0 ≤ dist (x 1) (y 1) := dist_nonneg; have : 0 ≤ dist (x 2) (y 2) := dist_nonneg; have : 0 ≤ dist (x 3) (y 3) := dist_nonneg; have : 0 ≤ dist (x 0) (y 0) := dist_nonneg; linarith
      funext i
      fin_cases i <;> first | exact dist_eq_zero.mp h0 | exact dist_eq_zero.mp h1 | exact dist_eq_zero.mp h2 | exact dist_eq_zero.mp h3
    · rintro rfl
      simp [D]
  · intro x y z
    unfold D
    have h0 := dist_triangle (x 0) (y 0) (z 0)
    have h1 := dist_triangle (x 1) (y 1) (z 1)
    have h2 := dist_triangle (x 2) (y 2) (z 2)
    have h3 := dist_triangle (x 3) (y 3) (z 3)
    linarith