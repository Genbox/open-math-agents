import Mathlib

/-!
# Cyclic shift operators

Source: https://arxiv.org/abs/2611.33216, Lemma 3.6.

Left and right shifts on configurations indexed by a finite cyclic group are inverse,
and shifting by the cycle length is the identity.
-/

namespace OMA.S_arxiv_2611_33216

def leftShift (n : ℕ) (v : ZMod n → ZMod 2) : ZMod n → ZMod 2 :=
  fun i => v (i - 1)

def rightShift (n : ℕ) (v : ZMod n → ZMod 2) : ZMod n → ZMod 2 :=
  fun i => v (i + 1)

theorem main : ∀ n : ℕ, 0 < n → ∀ v : ZMod n → ZMod 2,
    leftShift n (rightShift n v) = v ∧ rightShift n (leftShift n v) = v ∧
    (leftShift n)^[n] v = v ∧ (rightShift n)^[n] v = v := by
  sorry

end OMA.S_arxiv_2611_33216