import OMAStatements.S_mo_231517

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_231517.main := by
  intro n z
  have hp : ∀ n : ℕ, (∏ j ∈ Finset.range n, (1+z^(2^j))) * (z-1) = z^(2^n)-1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      calc
        _ = ((∏ j ∈ Finset.range n, (1+z^(2^j))) * (z-1)) * (1+z^(2^n)) := by ring
        _ = (z^(2^n)-1) * (1+z^(2^n)) := by rw [ih]
        _ = z^(2^(n+1))-1 := by rw [pow_succ 2, pow_mul]; ring
  by_cases hz : z = 1
  · subst z
    norm_num
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
    rw [hp, geom_sum_mul]