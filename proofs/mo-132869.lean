import OMAStatements.S_mo_132869

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hharm : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ)+1)) := by
    intro h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (f := fun n : ℕ => 1/(n : ℝ)) 1).mp
    simpa [Nat.cast_add] using h
  constructor
  · intro h
    have hsmall : Summable (fun n : ℕ => 1 / ((Real.pi+1)*((n : ℝ)+1))) := by
      apply Summable.of_nonneg_of_le (fun n => by positivity) _ h
      intro n
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hrpos : 0 < Real.sqrt (1+(Real.pi*(n : ℝ))^2) := Real.sqrt_pos.2 (by positivity)
      have hpn : 0 ≤ Real.pi * (n : ℝ) := mul_nonneg hπ.le hn
      have hr0 : Real.sqrt (1+(Real.pi*(n : ℝ))^2) ≤ 1+Real.pi*(n : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · nlinarith
      have hr : Real.sqrt (1+(Real.pi*(n : ℝ))^2) ≤ (Real.pi+1)*((n : ℝ)+1) := by
        calc
          _ ≤ 1+Real.pi*(n : ℝ) := hr0
          _ ≤ _ := by nlinarith
      exact one_div_le_one_div_of_le hrpos hr
    have hs := hsmall.mul_left (Real.pi+1)
    apply hharm
    have heq : (fun n : ℕ => (Real.pi+1) * (1 / ((Real.pi+1)*((n : ℝ)+1)))) = (fun n : ℕ => 1/((n : ℝ)+1)) := by
      funext n
      have hp : Real.pi+1 ≠ 0 := by linarith
      have hn : (n : ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [heq] at hs
    exact hs
  · have hp : Summable (fun n : ℕ => 1/(n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hi : Function.Injective (fun n : ℕ => n+1) := by intro a b h; dsimp at h; omega
    have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
      simpa [Function.comp_def, Nat.cast_add] using hp.comp_injective hi
    have hs : Summable (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ)+1)^2)) := hshift.mul_left 2
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hπn : (n : ℝ) ≤ Real.pi*(n : ℝ) := by nlinarith [Real.pi_gt_three]
    have hsq : (n : ℝ)^2 ≤ (Real.pi*(n : ℝ))^2 := by nlinarith
    have hd : ((n : ℝ)+1)^2 ≤ 2*(1+(Real.pi*(n : ℝ))^2) := by
      nlinarith [sq_nonneg ((n : ℝ)-1)]
    rw [show (2 : ℝ) * (1 / ((n : ℝ)+1)^2) = 2 / ((n : ℝ)+1)^2 by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith