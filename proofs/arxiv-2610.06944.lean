import OMAStatements.S_arxiv_2610_06944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06944.main := by
  intro a b ha i
  have hl (k : ℕ) : OMA.S_arxiv_2610_06944.point a b i -
      OMA.S_arxiv_2610_06944.point a b (i - (k+1)) = a * (k+1) := by
    simp only [OMA.S_arxiv_2610_06944.point, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
    ring
  have hr (k : ℕ) : OMA.S_arxiv_2610_06944.point a b (i + (k+1)) -
      OMA.S_arxiv_2610_06944.point a b i = a * (k+1) := by
    simp only [OMA.S_arxiv_2610_06944.point, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
    ring
  have hs : Summable (fun k : ℕ => (a * (k+1))⁻¹ ^ 2) := by
    have hz : Summable (fun k : ℕ => ((k:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    have hz' := (summable_nat_add_iff 1).2 hz
    have hz'' : Summable (fun k : ℕ => (a⁻¹)^2 * (((k+1 : ℕ):ℝ)^2)⁻¹) := hz'.mul_left ((a⁻¹)^2)
    apply hz''.congr
    intro k
    simp [mul_inv_rev, mul_pow, mul_comm]
  constructor
  · simpa only [hl] using hs
  constructor
  · simpa only [hr] using hs
  · simp only [hl, hr]