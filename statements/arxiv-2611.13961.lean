import Mathlib

/-!
# A frequency bound

Source: https://arxiv.org/abs/2611.13961, proof of Lemma 3.1.
Authors: Diane M. Donovan, Mike J. Grannell, and Emine Şule Yazıcı.

For n real frequencies, the sum of fᵢ(n - fᵢ) is at most
n times the total frequency minus the square of the total divided by n.
This is the frequency inequality used in the averaging argument; the
existence and equality statements for partial Latin squares are not included.
-/

namespace OMA.S_arxiv_2611_13961

theorem main : ∀ (n : ℕ), 0 < n → ∀ f : Fin n → ℝ,
    (∑ i, f i * ((n : ℝ) - f i)) ≤
      (n : ℝ) * (∑ i, f i) - (∑ i, f i)^2 / (n : ℝ) := by
  sorry

end OMA.S_arxiv_2611_13961