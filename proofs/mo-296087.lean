import OMAStatements.S_mo_296087

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hw hsum hequal
  let i0 : Fin n := ⟨0,hn⟩
  let m : ℝ := ∫ ω, w i0 ω ∂μ
  have heq (i : Fin n) : (∫ ω, w i ω ∂μ) = m := hequal i i0
  have hsumint : (∑ i, ∫ ω, w i ω ∂μ) = 1 := by
    calc
      _ = ∫ ω, ∑ i, w i ω ∂μ := by
        symm
        simpa using (integral_finsetSum Finset.univ (fun i _ => hw i))
      _ = ∫ _ : Ω, (1 : ℝ) ∂μ := integral_congr_ae hsum
      _ = 1 := by simp
  have hm : (n : ℝ)*m = 1 := by
    simpa [heq, Finset.sum_const, nsmul_eq_mul] using hsumint
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hm' : m = 1/(n : ℝ) := by
    field_simp
    nlinarith [hm]
  calc
    _ = ∑ i, ∫ ω, p i*w i ω ∂μ := by
      simpa using (integral_finsetSum Finset.univ (fun i _ => (hw i).const_mul (p i)))
    _ = ∑ i, p i * m := by simp only [integral_const_mul, heq]
    _ = (∑ i, p i) / (n : ℝ) := by rw [← Finset.sum_mul, hm']; ring