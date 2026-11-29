import OMAStatements.S_mo_180293
import Mathlib

namespace OMA.P180293

theorem schur (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg ha (sq_nonneg (a - b)),
      mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (a - b)),
      mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (b - c)),
      mul_nonneg ha (sq_nonneg (a - c)), mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - c)),
      mul_nonneg ha (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)),
      mul_nonneg hb (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)),
      mul_nonneg hc (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)),
      mul_nonneg hc (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)),
      mul_nonneg ha (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)),
      mul_nonneg hb (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)),
      mul_nonneg ha (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)),
      mul_nonneg hb (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)),
      mul_nonneg hc (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3))]

end OMA.P180293

theorem OMA.solution : type_of% @OMA.S_mo_180293.main := by
  intro a b c ha hb hc h
  have key := OMA.P180293.schur a b c ha.le hb.le hc.le
  have e1 : (1 : ℝ) = (a + b + c) ^ 3 := by rw [h]; norm_num
  have e2 : 5 * (a ^ 2 + b ^ 2 + c ^ 2) = 5 * (a ^ 2 + b ^ 2 + c ^ 2) * (a + b + c) := by rw [h]; ring
  rw [e1, e2]
  nlinarith [key]
