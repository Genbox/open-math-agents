import OMAStatements.S_arxiv_2611_25794

open OMA.S_arxiv_2611_25794

namespace OMA.S_arxiv_2611_25794

lemma endpoints {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    Nat.gcd n (Nat.choose n k) = 1 ↔ k = 0 ∨ k = n := by
  constructor
  · intro hg
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hd : n+1 ∣ (n+1).choose (k+1) * (k+1) := by
        refine ⟨n.choose k, ?_⟩
        exact (Nat.add_one_mul_choose_eq n k).symm
      have hc : Nat.Coprime (n+1) ((n+1).choose (k+1)) := hg
      have hdiv : n+1 ∣ k+1 := hc.dvd_mul_left.mp hd
      have hle := Nat.le_of_dvd (by omega : 0 < k+1) hdiv
      omega
  · rintro (rfl | rfl) <;> simp

lemma count_eq_two {n : ℕ} (hn : 0 < n) : count n = 2 := by
  have he : (Finset.Icc 0 n).filter (fun k => Nat.gcd n (Nat.choose n k) = 1) = {0,n} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hk⟩, hg⟩
      exact (endpoints hn hk).mp hg
    · intro h
      rcases h with rfl | rfl <;> simp
  unfold count
  rw [he]
  simp [Nat.ne_of_gt hn, Ne.symm (Nat.ne_of_gt hn)]

end OMA.S_arxiv_2611_25794

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25794.main := by
  intro x hx
  unfold total
  have h : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, count n = 2 := by
    intro n hn
    exact count_eq_two (by have hh := (Finset.mem_Icc.mp hn).1; omega)
  rw [Finset.sum_congr rfl h]
  simp [Nat.mul_comm]