import OMAReductions.R_oeis_a131617_R2_H2_R2

-- Credit: @Genbox
open OMA.R_oeis_a131617_R2_H2_R2

private theorem quadratic (x n : ℕ) :
    ∃ z : ℕ, (1+x)^n = 1+n*x+n.choose 2*x^2+x^3*z := by
  induction n with
  | zero => exact ⟨0, by simp [Nat.choose_zero_succ]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨n.choose 2 + z + x*z, ?_⟩
    rw [pow_succ, hz, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    ring

-- Period induction adapted from @retiredrats, now using the cubic remainder.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a131617.R2.lean
private theorem period (j : ℕ) (hj : 2 ≤ j) :
    ∃ z : ℕ, 3^(10^j) = 1 + 10^(j+1)*z := by
  obtain ⟨t,rfl⟩ : ∃ t, j=2+t := ⟨j-2, by omega⟩
  clear hj
  induction t with
  | zero => exact ⟨3^100/1000, by decide⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := quadratic (10^(2+t+1)*z) 10
    refine ⟨z + Nat.choose 10 2 * 10^(2+t)*z^2 + 10 * (10^(2+t))^2*z^3*w, ?_⟩
    rw [← Nat.add_assoc, pow_succ 10 (2+t), pow_mul, hz, hw]
    simp only [pow_succ 10 (2+t+1), pow_succ 10 (2+t)]
    ring

private theorem block (r a j : ℕ) (hj : 2 ≤ j) :
    ∃ v : ℕ, 3^(r+a*10^j) = (3^r * (1 + a*(10^(j+1)*((3^(10^j)-1)/10^(j+1))) +
      a.choose 2*(10^(j+1)*((3^(10^j)-1)/10^(j+1)))^2)) + 10^((j+1)*3)*v := by
  obtain ⟨z,hz⟩ := period j hj
  obtain ⟨u,hu⟩ := quadratic (10^(j+1)*z) a
  refine ⟨3^r*z^3*u, ?_⟩
  rw [pow_add 3 r, Nat.mul_comm a (10^j), pow_mul, hz, hu,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 10)),
    pow_mul 10 (j+1) 3]
  ring

theorem OMA.solution : OMA.R_oeis_a131617_R2_H2_R2.H1 := by
  intro r a j p hj hp
  obtain ⟨v,hv⟩ := block r a j hj
  obtain ⟨s,hs⟩ : ∃ s, (j+1)*3=p+(s+1) := ⟨(j+1)*3-p-1, by omega⟩
  rw [hv, hs, pow_add 10 p (s+1), Nat.mul_assoc (10^p) _ v, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 10)),
    pow_succ' 10 s, Nat.mul_assoc 10 _ v, Nat.add_mul_mod_self_left]
