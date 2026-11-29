import OMAStatements.S_arxiv_2611_32781

open OMA.S_arxiv_2611_32781

namespace OMA.S_arxiv_2611_32781

lemma partialSum_nonneg (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ) : 0 ≤ partialSum b n := by
  exact Finset.sum_nonneg (by intro i hi; exact hb i)

lemma partialSum_succ (b : ℕ → ℝ) (n : ℕ) : partialSum b (n + 1) = partialSum b n + b n := by
  simp [partialSum, Finset.sum_range_succ]

lemma step_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y / (1 + x + y) ≤ Real.log (1 + x + y) - Real.log (1 + x) := by
  have ha : 0 < 1 + x := by linarith
  have hb : 0 < 1 + x + y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  field_simp at h ⊢
  nlinarith

lemma first_bound (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) : ∀ n,
    (∑ i ∈ Finset.range n, b i / (1 + partialSum b (i + 1))) ≤ Real.log (1 + partialSum b n) := by
  intro n
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, partialSum_succ]
    have h := step_bound (partialSum b n) (b n) (partialSum_nonneg b hb n) (hb n)
    simp only [add_assoc] at h ⊢
    linarith

end OMA.S_arxiv_2611_32781

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32781.main := by
  intro b T hb
  constructor
  · exact first_bound b hb T
  · intro B hB
    by_cases hT : T = 0
    · subst T; simp [partialSum]
    have hB0 : 0 ≤ 1 + B := by
      have h0 := hB 0 (Nat.pos_of_ne_zero hT)
      have hb0 := hb 0
      linarith
    calc
      (∑ i ∈ Finset.range T, b i / (1 + partialSum b i)) ≤
          ∑ i ∈ Finset.range T, (1 + B) * (b i / (1 + partialSum b (i + 1))) := by
            apply Finset.sum_le_sum
            intro i hi
            have hbi := hb i
            have hpi := partialSum_nonneg b hb i
            have hbiB := hB i (Finset.mem_range.mp hi)
            rw [partialSum_succ]
            have hp : 0 < 1 + partialSum b i := by linarith
            have hp' : 0 < 1 + (partialSum b i + b i) := by linarith
            have hx : 0 ≤ B := le_trans hbi hbiB
            have hz : 0 ≤ B * partialSum b i := mul_nonneg hx hpi
            have hq : 0 ≤ b i * (B * partialSum b i + B - b i) :=
              mul_nonneg hbi (by linarith)
            field_simp
            nlinarith
      _ = (1 + B) * (∑ i ∈ Finset.range T, b i / (1 + partialSum b (i + 1))) := by rw [Finset.mul_sum]
      _ ≤ (1 + B) * Real.log (1 + partialSum b T) := mul_le_mul_of_nonneg_left (first_bound b hb T) hB0