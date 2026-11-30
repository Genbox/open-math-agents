import Mathlib

namespace OMA.S_mo_202128

/-- https://mathoverflow.net/questions/202128
For tetration of positive height, when the base is coprime to the modulus
m>1, reduce the exponent tower modulo φ(m) before modular exponentiation.
The recursive height-zero convention here is 1. This gives one exact
reduction step, without claiming a runtime bound or handling non-coprime
bases. -/
theorem main : ∀ (a m h : ℕ) (hm : 1 < m) (ha : a.Coprime m),
    let tower : ℕ → ℕ := Nat.rec 1 (fun _ t => a^t)
    tower (h+1) % m = a ^ (tower h % m.totient) % m := by
  sorry

end OMA.S_mo_202128
