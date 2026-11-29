import OMAStatements.S_mo_251276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251276.main := by
  refine ⟨?_, ?_⟩
  · have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  · have hnn : ∀ k : ℕ, 0 ≤ 1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) := fun k => by positivity
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + ((i : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        field_simp
        ring
    simp_rw [hs]
    have : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
