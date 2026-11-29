import OMAStatements.S_arxiv_2611_34386

open OMA.S_arxiv_2611_34386

namespace OMA.P_arxiv_2611_34386

private lemma of_interval (a p r : ℕ) (hr : r ≤ 3 * p) :
    Represented a ((a * p + r : ℕ) : ℤ) := by
  let q := r / 3
  let s := r % 3
  have hs : s < 3 := Nat.mod_lt _ (by decide)
  have hdecomp : r = 3 * q + s := by dsimp [q, s]; omega
  have hq : q ≤ p := by omega
  let b := if s = 1 then 1 else 0
  let c := if s = 2 then 1 else 0
  have hbc : s = b + 2 * c ∧ q + b + c ≤ p := by
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hcases with h | h | h <;> simp [b, c, h] <;> omega
  let d := p - q - b - c
  have hd : d + b + c + q = p := by dsimp [d]; omega
  refine ⟨d, b, c, q, ?_⟩
  congr 1
  calc
    a * p + r = a * (d + b + c + q) + (b + 2 * c + 3 * q) := by
      rw [hd]
      omega
    _ = d * a + b * (a + 1) + c * (a + 2) + q * (a + 3) := by ring

lemma greatest (a : ℕ) (ha : 1 ≤ a) :
    IsGreatest {x : ℤ | ¬ Represented a x} (((a * ((a + 1) / 3) : ℕ) : ℤ) - 1) := by
  let p₀ := (a + 1) / 3
  change ¬ Represented a ((a * p₀ : ℕ) - 1 : ℤ) ∧
    ∀ ⦃x : ℤ⦄, ¬ Represented a x → x ≤ (a * p₀ : ℕ) - 1
  constructor
  · rintro ⟨d, b, c, q, h⟩
    let p := d + b + c + q
    let r := b + 2 * c + 3 * q
    have hr : r ≤ 3 * p := by dsimp [r, p]; omega
    have hrepr : ((a * p₀ : ℕ) : ℤ) - 1 = ((a * p + r : ℕ) : ℤ) := by
      rw [h]
      congr 1
      dsimp [p, r]
      ring
    have hlo : a * p ≤ a * p₀ := by omega
    by_cases hp : p₀ ≤ p
    · have hmul := Nat.mul_le_mul_left a hp
      omega
    · have hp' : p + 1 ≤ p₀ := by omega
      have hmul := Nat.mul_le_mul_left (a + 3) hp'
      have hceil : 3 * p₀ ≤ a + 1 := by dsimp [p₀]; omega
      push_cast at hrepr
      nlinarith
  · intro x hx
    by_contra! h
    have hx0 : 0 ≤ x := by omega
    have hxcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    let p := x.toNat / a
    let r := x.toNat % a
    have hpa : a * p + r = x.toNat := Nat.div_add_mod _ _
    have hp : p₀ ≤ p := (Nat.le_div_iff_mul_le (by omega : 0 < a)).2 (by
      rw [mul_comm]
      omega)
    have hra : r < a := Nat.mod_lt _ (by omega)
    have hfloor : a ≤ 3 * p₀ + 1 := by dsimp [p₀]; omega
    have hr : r ≤ 3 * p := by omega
    exact hx (by simpa only [hpa, hxcast] using of_interval a p r hr)

end OMA.P_arxiv_2611_34386

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34386.main :=
  OMA.P_arxiv_2611_34386.greatest