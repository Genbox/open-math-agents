import OMAStatements.S_arxiv_2610_34181

open OMA.S_arxiv_2610_34181

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34181.main := by
  intro a γ η hγ hγη
  have hη : 0 < η := lt_trans hγ hγη
  by_cases hx : 0 < 1+a/γ
  · have hy : 0 < 1+a/η := by
      have hg : -γ < a := by
        have hh := (lt_div_iff₀ hγ).mp (show (-1 : ℝ) < a/γ by linarith)
        linarith
      have he : -η < a := by linarith
      have hd : -1 < a/η := (lt_div_iff₀ hη).2 (by linarith)
      linarith
    rw [max_eq_left hx.le, max_eq_left hy.le]
    let t : ℝ := γ/η
    have ht : 0 < t := div_pos hγ hη
    have ht1 : t < 1 := (div_lt_one hη).2 hγη
    have hmix : (1-t)*1 + t*(1+a/γ) = 1+a/η := by
      dsimp [t]
      field_simp
      <;> ring
    have hlog : γ * Real.log (1+a/γ) ≤ η * Real.log (1+a/η) := by
      have hc := strictConcaveOn_log_Ioi.concaveOn.2
        (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show 1+a/γ ∈ Set.Ioi 0 from hx)
        (show 0 ≤ 1-t by linarith) ht.le (show (1-t)+t=1 by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hmix] at hc
      have hh := mul_le_mul_of_nonneg_left hc hη.le
      have htη : η * t = γ := by dsimp [t]; field_simp
      rw [← mul_assoc, htη] at hh
      exact hh
    have hpow : (1+a/γ)^γ ≤ (1+a/η)^η := by
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
      exact Real.exp_le_exp.mpr (by nlinarith [hlog])
    refine ⟨hpow, fun _ => ?_⟩
    constructor
    · intro heq
      by_contra ha
      have hne : (1:ℝ) ≠ 1+a/γ := by
        intro he
        have : a/γ=0 := by linarith
        exact ha ((div_eq_zero_iff).mp this |>.resolve_right (ne_of_gt hγ))
      have hc := strictConcaveOn_log_Ioi.2
        (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show 1+a/γ ∈ Set.Ioi 0 from hx)
        hne (by linarith : 0 < 1-t) ht (show (1-t)+t=1 by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hmix] at hc
      have hh := mul_lt_mul_of_pos_left hc hη
      have htη : η * t = γ := by dsimp [t]; field_simp
      rw [← mul_assoc, htη] at hh
      have hl : γ * Real.log (1+a/γ) < η * Real.log (1+a/η) := hh
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy] at heq
      exact (ne_of_lt (Real.exp_lt_exp.mpr (by nlinarith [hl]))) heq
    · rintro rfl
      simp
  · have hx' : 1+a/γ ≤ 0 := le_of_not_gt hx
    rw [max_eq_right hx']
    simp only [Real.zero_rpow (ne_of_gt hγ)]
    exact ⟨Real.rpow_nonneg (le_max_right _ _) _, fun h => (not_lt_of_ge hx' h).elim⟩