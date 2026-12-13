import OMAReductions.R_Erdos693_erdos_693_R2

-- Credit: @Genbox
namespace OMA.R_Erdos693_erdos_693_R2_H2_R2

/-- Elementary small-cofactor regime, with a bound valid at every scale. -/
def H1 : Prop :=
  ∀ n x : ℕ, 8 ≤ n → n ≤ x →
    ∃ d q : ℕ, n < d ∧ d < 2*n ∧ x < d*q ∧ d*q ≤ x + max 3 (x/(n+1))

/-- Below the square, search over small cofactors q. The quotient determines
the divisor, and the distance to the next multiple is q minus the residue. -/
def H2 : Prop :=
  ∃ A N : ℕ, ∀ n ≥ N, ∀ x : ℕ, (Nat.log 2 n)^2 < x/(n+1) → x < n^2 →
    ∃ q : ℕ, 0 < q ∧ n ≤ x/q ∧ x/q + 1 < 2*n ∧ q - x%q ≤ (Nat.log 2 n)^A

/-- From the square onwards search over the divisors themselves. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ k ≥ 2, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℕ, n^2 ≤ x → x < n^k →
    ∃ d : ℕ, n < d ∧ d < 2*n ∧ d - x%d ≤ (Nat.log 2 n)^B

theorem roundUp (x q : Nat) (hq : 0 < q) :
    x < (x / q + 1) * q ∧ (x / q + 1) * q = x + (q - x % q) := by
  have hm := Nat.mod_lt x hq
  have he := Nat.mod_add_div x q
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / q) q]
  omega


theorem main : H1 → H2 → H3 → OMA.R_Erdos693_erdos_693_R2.H2 := by
  rintro hlow ⟨A, M, hmid⟩ ⟨B, hhigh⟩
  let C := max 2 (max A B)
  refine ⟨C, ?_⟩
  intro k hk
  obtain ⟨N, hN⟩ := hhigh k hk
  refine ⟨max 8 (max M N), ?_⟩
  intro n hn x y h
  obtain ⟨hx, hy, hxy, gap⟩ := h
  have nx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have yn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
  have l : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    (show 2^3 ≤ n by omega)
  have grow : ∀ i : ℕ, i ≤ C → (Nat.log 2 n)^i ≤ (Nat.log 2 n)^C :=
    fun _ hi => Nat.pow_le_pow_right (by omega) hi
  have close : ∀ d q : ℕ, n < d → d < 2*n → x < d*q →
      d*q ≤ x + (Nat.log 2 n)^C → y-x ≤ (Nat.log 2 n)^C := by
    intro d q hd hu hp hb
    by_cases hz : d*q < y
    · exfalso
      apply gap (d*q) _ hp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd, hu⟩, ⟨q, rfl⟩⟩⟩⟩
    · omega
  by_cases small : x/(n+1) ≤ (Nat.log 2 n)^2
  · obtain ⟨d,q,hd,hu,hp,hb⟩ := hlow n x (by omega) nx
    apply close d q hd hu hp
    have h1 := grow 1 (by unfold C; omega)
    rw [pow_one] at h1
    have h2 := grow 2 (by unfold C; omega)
    omega
  by_cases mid : x < n^2
  · obtain ⟨q,hq,hl,hu,hr⟩ := hmid n (by omega) x (by omega) mid
    obtain ⟨hp,he⟩ := roundUp x q hq
    apply close (x/q+1) q (by omega) hu hp
    have ha := grow A (by unfold C; omega)
    omega
  · obtain ⟨d,hd,hu,hr⟩ := hN n (by omega) x (by omega) (by omega)
    obtain ⟨hp,he⟩ := roundUp x d (by omega)
    apply close d (x/d+1) hd hu
    · rw [Nat.mul_comm d]; exact hp
    · rw [Nat.mul_comm d]
      have hb := grow B (by unfold C; omega)
      omega

end OMA.R_Erdos693_erdos_693_R2_H2_R2
