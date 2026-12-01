import OMAStatements.S_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  constructor
  · intro x hx
    rcases hx with ⟨hx0, hxL⟩
    let y := max r (min x (L-r))
    have hyr : r ≤ y := le_max_left _ _
    have hyL : y ≤ L-r := max_le (by linarith) (min_le_right _ _)
    have hyx : y ≤ x+r := max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))
    have hxy : x ≤ y+r := by
      have h := le_max_right r (min x (L-r))
      change min x (L-r) ≤ y at h
      rcases le_total x (L-r) with h1 | h1
      · rw [min_eq_left h1] at h
        linarith
      · rw [min_eq_right h1] at h
        linarith
    refine ⟨y, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro z hz
      have hz' : |z-y| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hz
      have h := abs_le.mp hz'
      constructor <;> linarith
    · rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  · intro y hy hball
    have hy' : y-r ∈ Set.Icc (0 : ℝ) L := hball (by
      rw [Metric.mem_closedBall, Real.dist_eq, show y-r-y = -r by ring, abs_neg, abs_of_nonneg hr])
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1] : 0-y ≤ 0)]
    linarith [hy'.1]