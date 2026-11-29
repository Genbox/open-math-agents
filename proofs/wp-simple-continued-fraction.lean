import OMAStatements.S_wp_simple_continued_fraction

open OMA.S_wp_simple_continued_fraction

private theorem pell (n : ℕ) :
    0 < (pair n).1 ∧ 0 < (pair n).2 ∧
    convergent n = ((pair n).1 : ℝ)/((pair n).2 : ℝ) ∧
    (pair n).1^2 - 2*(pair n).2^2 = (-1 : ℤ)^(n+1) := by
  induction n with
  | zero => norm_num [pair,convergent]
  | succ n ih =>
    obtain ⟨hp,hq,hc,he⟩ := ih
    simp only [pair, convergent, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    refine ⟨by omega,by omega, ?_, ?_⟩
    · rw [hc]
      have hp' : (0 : ℝ) < (pair n).1 := by exact_mod_cast hp
      have hq' : (0 : ℝ) < (pair n).2 := by exact_mod_cast hq
      field_simp
      <;> ring
    · rw [pow_succ]
      linear_combination -he

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  obtain ⟨hp,hq,hc,he⟩ := pell n
  refine ⟨hp,hq,hc,he,?_⟩
  let p : ℝ := (pair n).1
  let q : ℝ := (pair n).2
  have hp' : 0 < p := by dsimp [p]; exact_mod_cast hp
  have hq' : 0 < q := by dsimp [q]; exact_mod_cast hq
  have hnorm : |p^2 - 2*q^2| = 1 := by
    have h : p^2 - 2*q^2 = (-1 : ℝ)^(n+1) := by dsimp [p,q]; exact_mod_cast he
    rw [h,abs_pow]
    norm_num
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : 1 < Real.sqrt 2 := by
    have h₂ := Real.sqrt_nonneg (2 : ℝ)
    by_contra! hle
    nlinarith only [hs, mul_nonneg h₂ (show 0 ≤ 1-Real.sqrt 2 by linarith),
      hle]
  have hh : |p/q - Real.sqrt 2| * (p/q + Real.sqrt 2) = 1/q^2 := by
    have hz : 0 ≤ p/q + Real.sqrt 2 := by positivity
    rw [← abs_of_nonneg hz, ← abs_mul]
    have h' : (p/q - Real.sqrt 2)*(p/q + Real.sqrt 2) = (p^2-2*q^2)/q^2 := by
      field_simp
      nlinarith only [congrArg (fun x : ℝ => x*q^2) hs]
    rw [h', abs_div, hnorm, abs_of_nonneg (sq_nonneg q)]
  change |convergent n - Real.sqrt 2| < 1/q^2
  rw [hc]
  change |p/q - Real.sqrt 2| < 1/q^2
  have hgt : 1 < p/q + Real.sqrt 2 := by linarith [div_pos hp' hq']
  by_contra! hle
  have hpos : 0 < |p/q - Real.sqrt 2| := (by positivity : 0 < 1/q^2).trans_le hle
  have hlt := mul_lt_mul_of_pos_left hgt hpos
  linarith