import OMAStatements.S_arxiv_2610_08636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_08636.main := by
  intro p hp
  let n := 2*p-1
  have hn : n+1 = 2*p := by dsimp [n]; omega
  have hs : ((∑ i ∈ Finset.range n, i : ℕ) : ℤ)*2 = (n : ℤ)*((n : ℤ)-1) := by
    have ht := Finset.sum_range_id_mul_two n
    have hnpos : 1 ≤ n := by omega
    exact_mod_cast ht
  change (∑ i ∈ Finset.range n, (((i+2 : ℕ) : ℤ) - (p : ℤ) - 1)) = 0
  simp only [Nat.cast_add, Nat.cast_ofNat, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum]
  have hcast : (∑ i ∈ Finset.range n, (i : ℤ)) = ((∑ i ∈ Finset.range n, i : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  have hpcast : (n : ℤ)+1 = 2*(p : ℤ) := by exact_mod_cast hn
  nlinarith