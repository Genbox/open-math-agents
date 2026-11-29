import Mathlib

/-!
# Representations by a ternary form and a restricted sum of squares

Source: https://arxiv.org/abs/2611.14161, Lemma 4.5, Shilun Wang.

The ternary form g is equivalent to the sum of three squares on the
index-five sublattice specified by X + Y + 2Z divisible by five.
The bijection restricts to each set of representations of n.
-/

namespace OMA.S_arxiv_2611_14161

def form (v : ℤ × ℤ × ℤ) : ℤ :=
  2*v.1^2 + 3*v.2.1^2 + 5*v.2.2^2 + 2*v.2.1*v.2.2 + 2*v.1*v.2.2

def squareSum (v : ℤ × ℤ × ℤ) : ℤ := v.1^2 + v.2.1^2 + v.2.2^2

def transform (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1+v.2.1, -v.1+v.2.1-v.2.2, -v.2.1-2*v.2.2)

theorem main : ∀ n : ℤ, 0 ≤ n →
    ∃ e : {v : ℤ × ℤ × ℤ // form v = n} ≃
      {v : ℤ × ℤ × ℤ // squareSum v = n ∧ (5 : ℤ) ∣ v.1+v.2.1+2*v.2.2},
      ∀ x, (e x).val = transform x.val := by
  sorry

end OMA.S_arxiv_2611_14161