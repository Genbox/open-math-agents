import OMAStatements.S_arxiv_2610_17267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_17267.main := by
  intro b hb ho
  have hb3 : 3 ≤ b := by omega
  constructor
  · intro x y he hc
    have hy : y < 4 := by nlinarith
    interval_cases y
    · simp only [Nat.coprime_zero_right] at hc
      omega
    · omega
    · have heven : 2 ∣ x := by omega
      have hbad : Nat.Coprime 2 2 := hc.of_dvd_left heven
      norm_num at hbad
    · omega
  · intro n hn
    by_cases hodd : n % 2 = 1
    · refine ⟨(n-b)/2, 1, by simp, ?_⟩
      omega
    · have heven : n % 2 = 0 := by omega
      by_cases h4 : n % 4 = 0
      · have hxodd : ((n-2*b)/2) % 2 = 1 := by omega
        have hc : Nat.Coprime ((n-2*b)/2) 2 := by
          rw [Nat.coprime_comm, Nat.coprime_two_left]
          exact Nat.odd_iff.mpr hxodd
        refine ⟨(n-2*b)/2, 2, hc, ?_⟩
        omega
      · have hmod : n % 4 = 2 := by omega
        have hxodd : ((n-4*b)/2) % 2 = 1 := by omega
        have hc2 : Nat.Coprime ((n-4*b)/2) 2 := by
          rw [Nat.coprime_comm, Nat.coprime_two_left]
          exact Nat.odd_iff.mpr hxodd
        have hc : Nat.Coprime ((n-4*b)/2) 4 := by simpa using hc2.pow_right 2
        refine ⟨(n-4*b)/2, 4, hc, ?_⟩
        omega