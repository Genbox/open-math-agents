import OMAStatements.S_arxiv_2611_27798

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27798.main := by
  intro E _ _ T u p z t hT hp ht ht1 hz
  have h₁ : ‖p - T z‖ ≤ ‖p - z‖ := by simpa [hp] using hT p z
  have heq : p - z = (1-t) • (p - T z) + t • (p-u) := by
    calc
      p-z = p-(t • u + (1-t) • T z) := congrArg (p - ·) hz
      _ = (1-t) • (p - T z) + t • (p-u) := by module
  have h₂ : ‖p - z‖ ≤ ‖u - p‖ := by
    have h := norm_add_le ((1-t) • (p - T z)) (t • (p-u))
    rw [← heq] at h
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1-t),
      abs_of_pos ht] at h
    have h₃ : 0 ≤ 1-t := by linarith
    have h₄ : ‖p-u‖ = ‖u-p‖ := norm_sub_rev _ _
    rw [h₄] at h
    nlinarith
  have hnorm : ‖z‖ ≤ ‖u-p‖ + ‖p‖ := by
    have h := norm_add_le (z-p) p
    have he : z-p+p = z := by abel
    rw [he, norm_sub_rev z p] at h
    linarith
  have hu : ‖u-z‖ ≤ 2 * ‖u-p‖ := by
    have h := norm_add_le (u-p) (p-z)
    have he : u-p+(p-z)=u-z := by abel
    rw [he] at h
    linarith
  have huT : ‖u-T z‖ ≤ 2 * ‖u-p‖ := by
    have h := norm_add_le (u-p) (p-T z)
    have he : u-p+(p-T z)=u-T z := by abel
    rw [he] at h
    linarith
  exact ⟨⟨h₁, h₂⟩, hnorm, hu, huT⟩