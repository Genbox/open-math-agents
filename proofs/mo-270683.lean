import OMAStatements.S_mo_270683

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hp : 0 < a := by linarith
    nlinarith
  · intro x hx
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    constructor
    · nlinarith
    · constructor <;> linarith
  · have heq : (fun x : ℝ => (a*x-1)/x) =ᶠ[atTop] (fun x : ℝ => a - x⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hne : x ≠ 0 := ne_of_gt hx
      field_simp
      <;> ring
    have ht : Tendsto (fun x : ℝ => a-x⁻¹) atTop (nhds a) := by
      have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => a) atTop (nhds a)).sub hi)
    exact ht.congr' heq.symm