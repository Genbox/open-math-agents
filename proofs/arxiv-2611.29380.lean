import OMAStatements.S_arxiv_2611_29380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29380.main := by
  intro a b h ⟨c, hc⟩
  have hpow : a * b = c ^ 2 := by simpa [pow_two] using hc
  obtain ⟨x, hx⟩ := exists_associated_pow_of_mul_eq_pow (by simpa [h.gcd_eq_one]) hpow
  obtain ⟨y, hy⟩ := exists_associated_pow_of_mul_eq_pow (a := b) (b := a) (by simpa [gcd_comm] using (show IsUnit (gcd a b) from by simpa [h.gcd_eq_one])) (by simpa [mul_comm] using hpow)
  constructor
  · exact ⟨x, by simpa [pow_two] using (associated_iff_eq.mp hx).symm⟩
  · exact ⟨y, by simpa [pow_two] using (associated_iff_eq.mp hy).symm⟩