import OMAStatements.S_mo_396878
open OMA.S_mo_396878 Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  constructor
  · intro x y
    rfl
  · intro a b c d
    constructor
    · intro h
      have h0 := congrArg QuaternionAlgebra.re h
      have h1 := congrArg QuaternionAlgebra.imI h
      have h2 := congrArg QuaternionAlgebra.imJ h
      have h3 := congrArg QuaternionAlgebra.imK h
      simp [examplePoly, cplx, qi, qj, qk, qmul] at h0 h1 h2 h3
      change -c - (c*a + -(d*b)) + -a + 0 = 0 at h0
      change d - (c*b+d*a) + -b + 0 = 0 at h1
      change (0:ℝ) - 0 + 0 + b = 0 at h2
      change (0:ℝ) - 0 + 0 + a = 0 at h3
      have ha : a = 0 := by linarith only [h3]
      have hb : b = 0 := by linarith only [h2]
      subst a
      subst b
      simp at h0 h1
      exact ⟨rfl, rfl, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      change examplePoly (0 : H) (0 : H) = 0
      have hm (x y : H) : qmul x y = x*y := rfl
      simp [examplePoly, hm]