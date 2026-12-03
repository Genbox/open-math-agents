import OMAStatements.S_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have hpos : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : (r : ℂ) ∈ Metric.sphere 0 r := by
    simp [Metric.mem_sphere, dist_zero_right, Complex.norm_real, abs_of_pos hr]
  have hw : (-(r : ℂ)) ∈ Metric.sphere 0 r := by
    simp [Metric.mem_sphere, dist_zero_right, Complex.norm_real, abs_of_pos hr]
  constructor
  · simpa [Metric.mem_ball] using hr
  · refine ⟨r, -r, ?_, hz, hw, ?_, ?_⟩
    · intro h
      have : (r : ℂ) = 0 := by linear_combination h / 2
      exact hpos this
    · intro u hu
      have hu' : dist (0 : ℂ) u = r := by simpa [Metric.mem_sphere, dist_comm] using hu
      have hz' : dist (0 : ℂ) (r : ℂ) = r := by simpa [Metric.mem_sphere, dist_comm] using hz
      linarith
    · intro u hu
      have hu' : dist (0 : ℂ) u = r := by simpa [Metric.mem_sphere, dist_comm] using hu
      have hw' : dist (0 : ℂ) (-(r : ℂ)) = r := by simpa [Metric.mem_sphere, dist_comm] using hw
      linarith