import OMAStatements.S_arxiv_2611_28769
import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius
open OMA.S_arxiv_2611_28769

private theorem sum_series {ι : Type} (s : Finset ι) {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun k => ∑ i ∈ s, f i k) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28769.main := by
  intro N u _
  unfold jordanFactor
  have h := sum_series N.divisors (f := fun d k =>
      (μ (N / d) : ℂ) * (((Real.log (d : ℝ) : ℂ) * (-2 * u)) ^ k / (k.factorial : ℂ)))
      (a := fun d => (μ (N / d) : ℂ) * (d : ℂ) ^ (-2 * u)) ?_
  · convert h using 1
    funext k
    simp only [logMoment, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [mul_pow]
    ring
  · intro d hd
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Complex.cpow_def_of_ne_zero hd0, ← Complex.natCast_log, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((Real.log (d : ℝ) : ℂ) * (-2 * u))).mul_left
      (μ (N / d) : ℂ)