import OMAStatements.S_mo_185665
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_185665.main := by
  intro k
  have d1 : deriv (fun x : ℝ => x^2+k) = fun x => 2*x := by
    funext x
    have h : HasDerivAt (fun y : ℝ => y^2+k) (2*x) x := by
      simpa [mul_comm, add_comm] using ((hasDerivAt_id x).pow 2).add_const k
    exact h.deriv
  constructor
  · intro r hr
    rw [d1]
    have d2 : deriv (fun x : ℝ => 2*x) r = 2 := by
      simpa using ((hasDerivAt_id r).const_mul 2).deriv
    rw [d2]
    field_simp
    <;> ring
  · have hpow : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hlim : Tendsto (fun x : ℝ => 1 + k/x^2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hpow : Tendsto (fun x : ℝ => k/x^2) atTop (𝓝 0))
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    <;> ring