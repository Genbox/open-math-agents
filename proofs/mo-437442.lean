import OMAStatements.S_mo_437442
import Mathlib

open OMA.S_mo_437442

theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  let C : ℝ := Real.log 2 / 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  intro hs
  have hs' : Summable (fun p : Nat.Primes => C * (1 / (p : ℝ))) := by
    apply hs.of_nonneg_of_le
    · intro p
      positivity
    · intro p
      have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
      let q : ℝ := Real.sqrt (Real.exp 1 * (p : ℝ))
      have hep : (0 : ℝ) < Real.exp 1 * (p : ℝ) := by positivity
      have hq : 0 < q := Real.sqrt_pos.2 hep
      have hq2 : q^2 = Real.exp 1 * (p : ℝ) := Real.sq_sqrt hep.le
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hqlo : 1 < q := by
        have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
        nlinarith
      have hqhi : q ≤ 2*(p : ℝ) := by nlinarith [sq_nonneg ((p : ℝ)-1)]
      have hinv : 1/(2*(p : ℝ)) ≤ 1/q := by
        exact (div_le_div_iff₀ (by positivity) hq).2 (by linarith)
      have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp
      have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
      have harg : 0 < 1-1/q := by
        have : 1/q < 1 := (div_lt_one hq).2 (by linarith)
        linarith
      have hlog := Real.log_le_sub_one_of_pos harg
      have hneg : 1/q ≤ -Real.log (1-1/q) := by linarith
      have hm := mul_le_mul hinv hlogp hlog2 (by positivity : 0 ≤ 1/q)
      have hm2 := mul_le_mul_of_nonneg_right hneg (le_trans hlog2 hlogp)
      dsimp [C]
      have heq : Real.log 2 / 2 * (1 / (p : ℝ)) = 1 / (2*(p : ℝ)) * Real.log 2 := by ring
      rw [heq]
      exact hm.trans hm2
  apply Nat.Primes.not_summable_one_div
  have hh := hs'.mul_left C⁻¹
  simpa [← mul_assoc, ne_of_gt hC] using hh