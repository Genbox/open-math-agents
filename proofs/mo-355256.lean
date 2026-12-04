import OMAStatements.S_mo_355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  dsimp only
  let k := Real.pi / L
  have hk : k * L = Real.pi := by
    dsimp [k]
    exact div_mul_cancel₀ _ (ne_of_gt hL)
  have hk2 : k * (L / 2) = Real.pi / 2 := by nlinarith [hk]
  have hs : deriv (fun x : ℝ => Real.sin (k * x)) = fun x => k * Real.cos (k * x) := by
    funext x
    have h := (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    simpa [mul_comm] using h.deriv
  have hc : deriv (fun x : ℝ => Real.cos (k * x)) = fun x => -(k * Real.sin (k * x)) := by
    funext x
    have h := (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    simpa [mul_comm] using h.deriv
  change Real.sin (k * 0) = 0 ∧ Real.sin (k * L) = 0 ∧ Real.sin (k * (L / 2)) = 1 ∧
    deriv (fun x : ℝ => Real.cos (k * x)) 0 = 0 ∧
    deriv (fun x : ℝ => Real.cos (k * x)) L = 0 ∧ Real.cos (k * 0) = 1 ∧
    (∀ x, deriv (deriv (fun t : ℝ => Real.sin (k * t))) x = -(k ^ 2) * Real.sin (k * x)) ∧
    (∀ x, deriv (deriv (fun t : ℝ => Real.cos (k * t))) x = -(k ^ 2) * Real.cos (k * x))
  refine ⟨by simp, by simp [hk], by simp [hk2], by simp [hc], by simp [hc, hk], by simp, ?_, ?_⟩
  · intro x
    rw [hs]
    have h := ((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul k
    have hh : deriv (fun y : ℝ => k * Real.cos (k * y)) x = k * (-Real.sin (k * x) * k) := by
      simpa only [Function.comp_def, mul_one] using h.deriv
    rw [hh]
    ring
  · intro x
    rw [hc]
    have h := ((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul (-k)
    have hh : deriv (fun y : ℝ => -(k * Real.sin (k * y))) x = -k * (Real.cos (k * x) * k) := by
      simpa only [Function.comp_def, mul_one, neg_mul] using h.deriv
    rw [hh]
    ring