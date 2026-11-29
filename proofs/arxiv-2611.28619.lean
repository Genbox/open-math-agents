import OMAStatements.S_arxiv_2611_28619
import Mathlib

open OMA.S_arxiv_2611_28619

private lemma window_as_difference (p : ℕ → ℝ) (t n : ℕ) :
    window p t n = cumulative p n - (if t ≤ n then cumulative p (n - t) else 0) := by
  by_cases h : t ≤ n
  · rw [window, min_eq_left (by omega : t ≤ n + 1), if_pos h]
    unfold cumulative
    have hsum := Finset.sum_range_add p (n - t + 1) t
    rw [show n - t + 1 + t = n + 1 by omega] at hsum
    simp_rw [show n + 1 - t = n - t + 1 by omega]
    linarith
  · rw [window, min_eq_right (by omega : n + 1 ≤ t), if_neg h, sub_zero, Nat.sub_self]
    simp [cumulative]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28619.main := by
  intro p hp hp0 hlog t k j ht hk hj
  let C := cumulative p
  let r (i : ℕ) := C (i + 1) / C i
  let w := window p t
  have hpos (i : ℕ) : 0 < C i := by
    apply hp0.trans_le
    exact Finset.single_le_sum (fun h _ => hp h) (Finset.mem_range.mpr (Nat.succ_pos i))
  have step (i : ℕ) : C (i + 1) = C i + p (i + 1) :=
    Finset.sum_range_succ p (i + 1)
  have hratio : Antitone r := by
    apply antitone_nat_of_succ_le
    intro i
    apply (div_le_div_iff₀ (hpos (i + 1)) (hpos i)).mpr
    simpa [C, pow_two, Nat.add_assoc] using hlog i
  have hnext {v : ℕ} (hv : k ≤ v) : C (v + 1) ≤ r k * C v :=
    (div_le_iff₀ (hpos v)).mp (hratio hv)
  have hprev {v : ℕ} (hv : v ≤ k) : r k * C v ≤ C (v + 1) :=
    (le_div_iff₀ (hpos v)).mp (hratio hv)
  have hW (n : ℕ) : w n = C n - (if t ≤ n then C (n - t) else 0) :=
    window_as_difference p t n
  have htarget : w (j + 1) ≤ r k * w j := by
    by_cases hjt : j < k + t
    · have hOff :
          r k * (if t ≤ j then C (j - t) else 0) ≤
            (if t ≤ j + 1 then C (j + 1 - t) else 0) := by
        by_cases h : t ≤ j
        · rw [if_pos h, if_pos (by omega : t ≤ j + 1),
            show j + 1 - t = j - t + 1 by omega]
          exact hprev (by omega)
        · rw [if_neg h, mul_zero]
          split_ifs
          · exact (hpos _).le
          · rfl
      rw [hW, hW, mul_sub]
      exact sub_le_sub (hnext hj) hOff
    · have hpt (i : ℕ) (hi : k ≤ i) : p (i + 2) ≤ r k * p (i + 1) := by
        have hprod : p (i + 2) * C i ≤ p (i + 1) * C (i + 1) := by
          have hh := hlog i
          change C (i + 2) * C i ≤ C (i + 1) ^ 2 at hh
          rw [show C (i + 2) = C (i + 1) + p (i + 2) from step (i + 1)] at hh
          have hdiff : C (i + 1) ^ 2 - C (i + 1) * C i = p (i + 1) * C (i + 1) := by
            rw [step i]
            ring
          nlinarith only [hh, hdiff]
        apply le_of_mul_le_mul_right _ (hpos i)
        calc
          p (i + 2) * C i ≤ p (i + 1) * C (i + 1) := hprod
          _ ≤ p (i + 1) * (r k * C i) := mul_le_mul_of_nonneg_left (hnext hi) (hp _)
          _ = (r k * p (i + 1)) * C i := by ring
      change window p t (j + 1) ≤ r k * window p t j
      simp only [window, min_eq_left (by omega : t ≤ j + 1),
        min_eq_left (by omega : t ≤ j + 1 + 1), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have he := hpt (j - t + i) (by omega)
      rwa [show j - t + i + 2 = j + 1 + 1 - t + i by omega,
        show j - t + i + 1 = j + 1 - t + i by omega] at he
  change w (k + 1) * w j ≥ w k * w (j + 1)
  rw [hW (k + 1), hW k, if_neg (by omega : ¬ t ≤ k + 1),
    if_neg (by omega : ¬ t ≤ k), sub_zero, sub_zero]
  change w (j + 1) ≤ C (k + 1) / C k * w j at htarget
  rw [div_mul_eq_mul_div] at htarget
  simpa only [mul_comm (w (j + 1)) (C k)] using (le_div_iff₀ (hpos k)).mp htarget