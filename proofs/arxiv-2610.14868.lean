import OMAStatements.S_arxiv_2610_14868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14868.main := by
  constructor
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_arxiv_2610_14868.q]
    · simp [OMA.S_arxiv_2610_14868.q]
    · intro i
      simp only [OMA.S_arxiv_2610_14868.q, Finsupp.single_apply]
      split_ifs <;> positivity
  · intro R
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨n, ?_⟩
    simp only [OMA.S_arxiv_2610_14868.q, Finsupp.single_eq_same]
    have hpow : (n : ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast n.lt_two_pow_self.le
    linarith