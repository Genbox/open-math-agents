import OMAStatements.S_mo_238688

open OMA.S_mo_238688 Filter

theorem OMA.solution : type_of% @OMA.S_mo_238688.main := by
  constructor
  · have heq : (fun x => F x 0 0) =ᶠ[nhds (1 : ℝ)] (fun x => (x-1)^2) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (0:ℝ) < 1)] with x hx
      simp [F, Real.sqrt_sq_eq_abs, abs_of_pos hx]
    have hd : deriv (fun x => F x 0 0) =ᶠ[nhds (1 : ℝ)] deriv (fun x : ℝ => (x-1)^2) := heq.deriv
    rw [hd.deriv_eq]
    have hd2 : deriv (fun x : ℝ => (x-1)^2) = fun x => 2*(x-1) := by
      funext x
      simp (disch := fun_prop) [deriv_fun_pow, deriv_fun_sub]
      <;> ring
    rw [hd2]
    simp (disch := fun_prop) [deriv_fun_mul, deriv_fun_sub]
  constructor
  · have hfirst : ∀ y : ℝ, deriv (fun t => F 1 t 0) y =
        2 * (Real.sqrt (1+y^2)-1) * (y / Real.sqrt (1+y^2)) := by
      intro y
      have hp : 1 + y^2 ≠ 0 := by positivity
      have hfun : (fun t => F 1 t 0) = (fun t : ℝ => (Real.sqrt (1+t^2)-1)^2) := by funext t; simp [F]
      rw [hfun]
      simp (disch := first | fun_prop | positivity) [deriv_fun_pow, deriv_fun_sub, deriv_sqrt, hp]
      <;> try ring
      <;> simp
    have hf : deriv (fun t => F 1 t 0) = fun y =>
        2 * (Real.sqrt (1+y^2)-1) * (y / Real.sqrt (1+y^2)) := funext hfirst
    rw [hf]
    have hA : DifferentiableAt ℝ (fun y : ℝ => 2 * (Real.sqrt (1+y^2)-1)) 0 := by fun_prop (disch := positivity)
    have hB : DifferentiableAt ℝ (fun y : ℝ => y / Real.sqrt (1+y^2)) 0 := by fun_prop (disch := positivity)
    rw [deriv_fun_mul hA hB]
    simp
  · have heq : (fun z => F 1 0 z) = (fun z : ℝ => z^2) := by funext z; simp [F]
    rw [heq]
    have hd2 : deriv (fun z : ℝ => z^2) = fun z => 2*z := by
      funext z
      simp [deriv_fun_pow]
    rw [hd2]
    simp