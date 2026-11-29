import OMAStatements.S_mo_250339
import Mathlib

open OMA.S_mo_250339

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hpos : ∀ i : ℕ, 0 < a ^ i * (1 / b) ^ (2 ^ i) := fun i => by positivity
  have h1 : Filter.Tendsto (fun i : ℕ => b ^ (2 ^ i)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).comp (Filter.tendsto_atTop_mono (fun i => (Nat.lt_two_pow_self (n := i)).le) Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun i : ℕ => a / b ^ (2 ^ i)) Filter.atTop (nhds 0) :=
    h1.const_div_atTop a
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num) ?_ ?_
  · exact Filter.Eventually.of_forall (fun i => (hpos i).ne')
  · refine h2.congr (fun i => ?_)
    have e : (1 / b) ^ (2 ^ (i + 1)) = (1 / b) ^ (2 ^ i) * (1 / b) ^ (2 ^ i) := by
      rw [← pow_add]; congr 1; rw [pow_succ]; ring
    have hx : (1 / b) ^ (2 ^ i) = 1 / b ^ (2 ^ i) := by rw [one_div, inv_pow, one_div]
    have hbp : 0 < b ^ (2 ^ i) := by positivity
    rw [Real.norm_of_nonneg (hpos (i+1)).le, Real.norm_of_nonneg (hpos i).le, e, pow_succ a, hx]
    have : 0 < a ^ i := by positivity
    field_simp
