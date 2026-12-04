import OMAStatements.S_mo_345156
open OMA.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hx (x y : ℝ) : HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x := by
    have h : HasDerivAt (fun t : ℝ => (t^2+y^2)^2) (2*(x^2+y^2)*(2*x)) x := by
      simpa [Pi.add_def, Pi.pow_def] using (((hasDerivAt_id x).pow 2).add (hasDerivAt_const x (y^2))).pow 2
    have heq : 2*(x^2+y^2)*(2*x) = 4*x*(x^2+y^2) := by ring
    simpa only [f, heq] using h
  have hy (x y : ℝ) : HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y := by
    have h : HasDerivAt (fun t : ℝ => (x^2+t^2)^2) (2*(x^2+y^2)*(2*y)) y := by
      simpa [Pi.add_def, Pi.pow_def] using ((hasDerivAt_const y (x^2)).add ((hasDerivAt_id y).pow 2)).pow 2
    have heq : 2*(x^2+y^2)*(2*y) = 4*y*(x^2+y^2) := by ring
    simpa only [f, heq] using h
  refine ⟨?_, fun x y => ⟨hx x y, hy x y⟩, ?_, ?_, ?_, ?_⟩
  · unfold f
    fun_prop
  · intro x y
    have hxy : 0 ≤ x^2+y^2 := by positivity
    simp only [f]
    refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
    · constructor
      · intro h
        have : x^2+y^2=0 := by nlinarith
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl,rfl⟩; norm_num
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  · intro x y
    constructor
    · rintro ⟨hx0, hy0⟩
      by_cases h : x^2+y^2=0
      · constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · have hx1 : 4*x = 0 := (mul_eq_zero.mp hx0).resolve_right h
        have hy1 : 4*y = 0 := (mul_eq_zero.mp hy0).resolve_right h
        constructor <;> linarith
    · rintro ⟨rfl,rfl⟩; norm_num
  · have h : (fun x : ℝ => deriv (fun t => f (t,0)) x) = fun x => 4*x^3 := by
      funext x; rw [(hx x 0).deriv]; ring
    rw [h]
    convert (((hasDerivAt_id (0:ℝ)).pow 3).const_mul 4).deriv using 1 <;> norm_num
  · have h : (fun y : ℝ => deriv (fun t => f (0,t)) y) = fun y => 4*y^3 := by
      funext y; rw [(hy 0 y).deriv]; ring
    rw [h]
    convert (((hasDerivAt_id (0:ℝ)).pow 3).const_mul 4).deriv using 1 <;> norm_num