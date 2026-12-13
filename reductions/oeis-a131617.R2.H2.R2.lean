import OMAReductions.R_oeis_a131617_R2

-- Credit: @Genbox
/-!
Write D = 10^(j+1). The period multiplier has the form 1 + D*z.
Modulo D^3 the new power is a quadratic polynomial in the inserted digit.
This tests two blocks above the inherited suffix without computing the new
power. The remaining cases distinguish whether 3^r fits in these three blocks.
-/
namespace OMA.R_oeis_a131617_R2_H2_R2

/-- The quadratic test reads all positions in the first three blocks. -/
def H1 : Prop := ∀ r a j p : ℕ, 2 ≤ j → p < (j+1)*3 →
    3^(r+a*10^j) / 10^p % 10 = (3^r * (1 + a*(10^(j+1)*((3^(10^j)-1)/10^(j+1))) +
      a.choose 2*(10^(j+1)*((3^(10^j)-1)/10^(j+1)))^2)) / 10^p % 10

/-- All fives of the old power lie inside the tested range. -/
def H2 : Prop := ∀ r a j : ℕ, (
  91 < r ∧ r < 10^j ∧ 2 ≤ j ∧ 0 < a ∧ a < 10 ∧
  5 ∈ Nat.digits 10 (3^r) ∧ (∀ p < j+1, 3^r/10^p%10 ≠ 5) ∧
  ∀ p < (j+1)*3, (3^r * (1 + a*(10^(j+1)*((3^(10^j)-1)/10^(j+1))) +
      a.choose 2*(10^(j+1)*((3^(10^j)-1)/10^(j+1)))^2)) / 10^p % 10 ≠ 5) → 3^r < 10^((j+1)*3) →
    ∃ p ≥ (j+1)*3, 3^(r+a*10^j) / 10^p % 10 = 5

/-- The old power extends beyond the tested range. -/
def H3 : Prop := ∀ r a j : ℕ, (
  91 < r ∧ r < 10^j ∧ 2 ≤ j ∧ 0 < a ∧ a < 10 ∧
  5 ∈ Nat.digits 10 (3^r) ∧ (∀ p < j+1, 3^r/10^p%10 ≠ 5) ∧
  ∀ p < (j+1)*3, (3^r * (1 + a*(10^(j+1)*((3^(10^j)-1)/10^(j+1))) +
      a.choose 2*(10^(j+1)*((3^(10^j)-1)/10^(j+1)))^2)) / 10^p % 10 ≠ 5) → 10^((j+1)*3) ≤ 3^r →
    ∃ p ≥ (j+1)*3, 3^(r+a*10^j) / 10^p % 10 = 5

-- Adapted from A131617LeadingDigit.mem_of_place by @retiredrats
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a131617.R2.lean
private theorem five (x p : ℕ) (h : x / 10^p % 10 = 5) : 5 ∈ Nat.digits 10 x := by
  induction p generalizing x with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ p ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    apply List.mem_cons_of_mem _
    apply ih
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a131617_R2.H2 := by
  intro test short long r a j hr hu hj ha hb old low
  by_cases hit : ∃ p < (j+1)*3, (3^r * (1 + a*(10^(j+1)*((3^(10^j)-1)/10^(j+1))) +
      a.choose 2*(10^(j+1)*((3^(10^j)-1)/10^(j+1)))^2)) / 10^p % 10 = 5
  · obtain ⟨p,hp,h⟩ := hit
    exact five _ p ((test r a j p hj hp).trans h)
  have hs : (
  91 < r ∧ r < 10^j ∧ 2 ≤ j ∧ 0 < a ∧ a < 10 ∧
  5 ∈ Nat.digits 10 (3^r) ∧ (∀ p < j+1, 3^r/10^p%10 ≠ 5) ∧
  ∀ p < (j+1)*3, (3^r * (1 + a*(10^(j+1)*((3^(10^j)-1)/10^(j+1))) +
      a.choose 2*(10^(j+1)*((3^(10^j)-1)/10^(j+1)))^2)) / 10^p % 10 ≠ 5) :=
    ⟨hr,hu,hj,ha,hb,old,low,fun p hp h => hit ⟨p,hp,h⟩⟩
  have high : ∃ p ≥ (j+1)*3, 3^(r+a*10^j) / 10^p % 10 = 5 := by
    rcases Nat.lt_or_ge (3^r) (10^((j+1)*3)) with h | h
    · exact short r a j hs h
    · exact long r a j hs h
  obtain ⟨p,_,h⟩ := high
  exact five _ p h

end OMA.R_oeis_a131617_R2_H2_R2
