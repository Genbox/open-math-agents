import OMAStatements.S_wp_bellman_s_lost_in_a_forest_problem

open OMA.S_wp_bellman_s_lost_in_a_forest_problem

theorem OMA.solution : type_of% @OMA.S_wp_bellman_s_lost_in_a_forest_problem.main := by
  let ρ : ℝ := Real.sqrt 3
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by norm_num)
  have hρ2 : ρ^2 = 3 := Real.sq_sqrt (by norm_num)
  let p : Point := (-1/ρ,0)
  let q : Point := (0,1)
  let r : Point := (1/ρ,0)
  refine ⟨p,q,r,?_,?_⟩
  · have hs : (1/ρ)^2+1 = (2/ρ)^2 := by
      field_simp [hρ.ne']
      nlinarith only [hρ2]
    have h₁ : length p q = 2/ρ := by
      unfold length p q
      rw [show (-1/ρ - 0 : ℝ)^2 + (0-1)^2 = (1/ρ)^2+1 by ring, hs]
      exact Real.sqrt_sq (by positivity)
    have h₂ : length q r = 2/ρ := by
      unfold length q r
      rw [show (0-1/ρ : ℝ)^2 + (1-0)^2 = (1/ρ)^2+1 by ring, hs]
      exact Real.sqrt_sq (by positivity)
    rw [h₁,h₂]
    change 2/ρ + 2/ρ = 4/ρ
    ring
  · intro a b l hn
    by_contra! all
    have hp := all p (by simp)
    have hq := all q (by simp)
    have hr := all r (by simp)
    have hp' : l < -a/ρ ∧ -a/ρ < l+1 := by
      simp only [p, mul_zero, add_zero] at hp
      rwa [show a*(-1/ρ) = -a/ρ by ring] at hp
    have hq' : l < b ∧ b < l+1 := by simpa [q] using hq
    have hr' : l < a/ρ ∧ a/ρ < l+1 := by
      simp only [r, mul_zero, add_zero] at hr
      rwa [show a*(1/ρ) = a/ρ by ring] at hr
    let x : ℝ := |a|/ρ
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hd : (l < x ∧ x < l+1) ∧ (l < -x ∧ -x < l+1) := by
      by_cases ha : 0 ≤ a
      · simpa [x, abs_of_nonneg ha, neg_div] using And.intro hr' hp'
      · simpa [x, abs_of_neg (lt_of_not_ge ha), neg_div] using And.intro hp' hr'
    have hx' : 2*x < 1 := by linarith [hd.1.2, hd.2.1]
    have hb : |b|+x < 1 := by
      by_cases h : 0 ≤ b
      · rw [abs_of_nonneg h]
        linarith [hq'.2,hd.2.1]
      · rw [abs_of_neg (lt_of_not_ge h)]
        linarith [hq'.1,hd.1.2]
    have hsq : 3*x^2 = a^2 := by
      have he : x*ρ = |a| := by dsimp [x]; field_simp
      nlinarith only [congrArg (fun z : ℝ => z^2) he, sq_abs a,
        congrArg (fun z : ℝ => x^2*z) hρ2]
    have h₂ : (1-x)^2 ≤ |b|^2 := by
      nlinarith only [hn, hsq, sq_abs b, mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]
    have h₃ := (sq_le_sq₀ (show 0 ≤ 1-x by linarith) (abs_nonneg b)).mp h₂
    linarith