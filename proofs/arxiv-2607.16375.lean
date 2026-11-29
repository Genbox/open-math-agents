import OMAStatements.S_arxiv_2607_16375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_16375.main := by
  intro S inst x
  constructor
  · constructor
    · intro h n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      induction k with
      | zero => simp
      | succ k ih =>
        intro a
        constructor
        · intro ha
          have hb : (a*x)*x^(k+1) = 0 := by
            simpa [pow_succ', mul_assoc] using ha
          have hc : (a*x)*x = 0 := (ih (by omega) (a*x)).mp hb
          apply (h a).mp
          simpa [pow_two, mul_assoc] using hc
        · intro ha
          calc
            a*x^(k+1+1) = (a*x)*x^(k+1) := by rw [pow_succ']; simp [mul_assoc]
            _ = 0 := by rw [ha, zero_mul]
    · intro h a
      exact h 2 (by omega) a
  · constructor
    · intro h n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      induction k with
      | zero => simp
      | succ k ih =>
        intro a
        constructor
        · intro ha
          have hb : x^(k+1)*(x*a) = 0 := by
            simpa [pow_succ, mul_assoc] using ha
          have hc : x*(x*a) = 0 := (ih (by omega) (x*a)).mp hb
          apply (h a).mp
          simpa [pow_two, mul_assoc] using hc
        · intro ha
          calc
            x^(k+1+1)*a = x^(k+1)*(x*a) := by rw [pow_succ]; simp [mul_assoc]
            _ = 0 := by rw [ha, mul_zero]
    · intro h a
      exact h 2 (by omega) a