import OMAStatements.S_arxiv_2611_32965

namespace OMA.P_arxiv_2611_32965

open OMA.S_arxiv_2611_32965

private lemma prefix_eq (n k : ℕ) : alternatingPrefix n k = (n.choose k : ℤ) := by
  induction k with
  | zero => simp [alternatingPrefix]
  | succ k ih =>
      simp only [alternatingPrefix] at ih ⊢
      rw [Finset.sum_range_succ]
      have hsum :
          (∑ j ∈ Finset.range (k + 1), ((n + 1).choose j : ℤ) * (-1) ^ (k + 1 - j)) =
            -(∑ j ∈ Finset.range (k + 1), ((n + 1).choose j : ℤ) * (-1) ^ (k - j)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
        ring
      rw [hsum, ih]
      simp [Nat.choose_succ_succ']

lemma identities (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (k + 1), (n - k + j).choose j) = (n + 1).choose k ∧
    (∑ j ∈ Finset.Icc k n, j.choose k) = (n + 1).choose (k + 1) ∧
    alternatingPrefix n k = (n.choose k : ℤ) ∧
    (∑ j ∈ Finset.range (n - k + 1),
      ((n + 1).choose (k + j + 1) : ℤ) * (-1) ^ j) = (n.choose k : ℤ) := by
  refine ⟨?_, Nat.sum_Icc_choose n k, prefix_eq n k, ?_⟩
  · calc
      (∑ j ∈ Finset.range (k + 1), (n - k + j).choose j) =
          ∑ j ∈ Finset.range (k + 1), (j + (n - k)).choose (n - k) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.add_comm j, ← Nat.choose_symm (show j ≤ n - k + j by omega),
          show n - k + j - j = n - k by omega]
      _ = (k + (n - k) + 1).choose (n - k + 1) := Nat.sum_range_add_choose k (n - k)
      _ = (n + 1).choose k := by
        rw [show k + (n - k) + 1 = n + 1 by omega,
          show n - k + 1 = n + 1 - k by omega, Nat.choose_symm (by omega : k ≤ n + 1)]
  · calc
      (∑ j ∈ Finset.range (n - k + 1),
          ((n + 1).choose (k + j + 1) : ℤ) * (-1) ^ j) =
        ∑ j ∈ Finset.range (n - k + 1),
          ((n + 1).choose (n - k - j) : ℤ) * (-1) ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [show n - k - j = n + 1 - (k + j + 1) by omega,
          Nat.choose_symm (by omega : k + j + 1 ≤ n + 1)]
      _ = alternatingPrefix n (n - k) := by
        unfold alternatingPrefix
        rw [← Finset.sum_range_reflect (fun j =>
          ((n + 1).choose j : ℤ) * (-1) ^ (n - k - j))]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        simp only [Nat.add_sub_cancel]
        rw [show n - k - (n - k - j) = j by omega]
      _ = (n.choose k : ℤ) := by rw [prefix_eq, Nat.choose_symm hk]

end OMA.P_arxiv_2611_32965

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32965.main :=
  OMA.P_arxiv_2611_32965.identities