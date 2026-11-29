import OMAStatements.S_arxiv_2611_33877

namespace OMA.P_arxiv_2611_33877

private lemma square_zero {R : Type} [Ring R] (N G : R) (h : N ^ 2 = 0) :
    (N - N * G * N) ^ 2 = 0 := by
  calc
    (N - N * G * N) ^ 2 =
        N ^ 2 - N ^ 2 * G * N - N * G * N ^ 2 + N * G * N ^ 2 * G * N := by
      noncomm_ring
    _ = 0 := by simp [h]

end OMA.P_arxiv_2611_33877

open OMA.S_arxiv_2611_33877

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33877.main := by
  intro R _
  refine ⟨OMA.P_arxiv_2611_33877.square_zero, ?_⟩
  intro N C B hleft hright
  have hN : parallelSum N C B = N - N * B * N := calc
    parallelSum N C B = N * (B * (N + C)) - N * B * N := by
      unfold parallelSum
      noncomm_ring
    _ = N - N * B * N := by rw [hleft, mul_one]
  have hC : parallelSum N C B = C - C * B * C := calc
    parallelSum N C B = ((N + C) * B) * C - C * B * C := by
      unfold parallelSum
      noncomm_ring
    _ = C - C * B * C := by rw [hright, one_mul]
  constructor
  · rintro (hn | hc)
    · rw [hN]
      exact OMA.P_arxiv_2611_33877.square_zero N B hn
    · rw [hC]
      exact OMA.P_arxiv_2611_33877.square_zero C B hc
  · intro hn hc
    have hbalance : (N + C) * N = C * (N + C) := by
      rw [add_mul, mul_add, ← pow_two, ← pow_two, hn, hc, zero_add, add_zero]
    have hNB : N * B = B * C := calc
      N * B = B * ((N + C) * N) * B := by rw [← mul_assoc B, hleft, one_mul]
      _ = B * (C * (N + C)) * B := by rw [hbalance]
      _ = B * C := by rw [← mul_assoc B, mul_assoc (B * C), hright, mul_one]
    unfold parallelSum
    rw [hNB, mul_assoc, ← pow_two, hc, mul_zero]