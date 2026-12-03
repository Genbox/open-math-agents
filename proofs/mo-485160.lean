import OMAStatements.S_mo_485160
import Mathlib

open OMA.S_mo_485160

theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  have step : ∀ k : ℕ, summand (k + 2) = summand (k + 1) *
      (((k : ℝ) + 2) ^ 2 / (3 * (3 * k + 4) * (3 * k + 5))) := by
    intro k
    have e1 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
    have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
    have e3 : 3 * (k + 2) = 3 * k + 5 + 1 := by omega
    have e4 : 3 * (k + 1) = 3 * k + 3 := by omega
    have hd : dfact (2 * k + 2) = (2 * k + 2) * dfact (2 * k) := rfl
    unfold summand
    rw [e1, e2, e3, e4, hd]
    rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4),
      Nat.factorial_succ (3 * k + 3), Nat.factorial_succ (k + 1)]
    push_cast
    have h1 : ((3 * k + 3).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  have hterm : ∀ k : ℕ, summand (k + 1) = 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k := by
    intro k
    induction k with
    | zero =>
      simp [summand, hypTerm, dfact]
      norm_num [Nat.factorial]
    | succ k ih =>
      rw [step, ih]
      simp only [hypTerm]
      push_cast
      have h1 : (3 * (k : ℝ) + 4) ≠ 0 := by positivity
      have h2 : (3 * (k : ℝ) + 5) ≠ 0 := by positivity
      have h3 : (4 / 3 + (k : ℝ)) ≠ 0 := by positivity
      have h4 : (5 / 3 + (k : ℝ)) ≠ 0 := by positivity
      field_simp
      ring
  have hpos : ∀ k : ℕ, 0 ≤ summand (k + 1) := by
    intro k
    unfold summand
    positivity
  have hsum : Summable (fun k : ℕ => summand (k + 1)) := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    refine Filter.Eventually.of_forall fun k => ?_
    rw [Real.norm_of_nonneg (hpos _), Real.norm_of_nonneg (hpos _)]
    have := step k
    have e : summand (k + 1 + 1) = summand (k + 2) := rfl
    rw [e, this]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : ((k : ℝ) + 2) ^ 2 / (3 * (3 * k + 4) * (3 * k + 5)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc summand (k + 1) * (((k : ℝ) + 2) ^ 2 / (3 * (3 * k + 4) * (3 * k + 5)))
        ≤ summand (k + 1) * (1 / 2) := mul_le_mul_of_nonneg_left hr (hpos k)
      _ = 1 / 2 * summand (k + 1) := by ring
  have hyps : Summable (fun k : ℕ => hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) k) := by
    have := hsum.mul_left (3 / 2)
    refine this.congr fun k => ?_
    rw [hterm k]; ring
  have := hyps.hasSum.mul_left (2 / 3)
  unfold hyp3F2
  have e : (fun k : ℕ => summand (k + 1)) =
      fun i => 2 / 3 * hypTerm 1 2 2 (4 / 3) (5 / 3) (1 / 27) i := funext hterm
  rw [e]
  exact this
