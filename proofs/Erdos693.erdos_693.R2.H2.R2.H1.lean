import OMAReductions.R_Erdos693_erdos_693_R2_H2_R2

-- Credit: @Genbox
open OMA.R_Erdos693_erdos_693_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R2_H2_R2.H1 := by
  intro n x hn hx
  by_cases ha : x + 1 < 2*n
  · exact ⟨x+1, 1, by omega, ha, by omega, by omega⟩
  by_cases hb : x < 2*(n+1)
  · exact ⟨n+1, 2, by omega, by omega, by omega, by omega⟩
  let q := x / (n+1)
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < n+1)).2 (by omega)
  have hmin : n+1 ≤ x/q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
    (Nat.mul_div_le x (n+1))
  have hmax : x/q < 2*n-1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2
    have hu : x < (q+1)*(n+1) := (roundUp x (n+1) (by omega)).1
    have h := Nat.mul_le_mul_left q (show n+1+(n-2) ≤ 2*n-1 by omega)
    have h' := Nat.mul_le_mul_right (n-2) hq
    rw [Nat.mul_add] at h
    rw [Nat.add_mul, Nat.one_mul] at hu
    rw [Nat.mul_comm (2*n-1)]
    omega
  obtain ⟨h1,h2⟩ := roundUp x q (by omega)
  refine ⟨x/q+1, q, by omega, by omega, h1, ?_⟩
  rw [h2]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) (Nat.le_max_right 3 q)) x
