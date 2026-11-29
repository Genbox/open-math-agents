import Mathlib

/-!
# Perfect powers with small exponents from products of terms in progression

Source: https://arxiv.org/abs/2611.33008, Lemma 3.1, gcd divisibility assertion
Author: Kyle Pratt.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

One assertion of Lemma 3.1 is that gcd(aᵢ,aⱼ) divides j-i when the aᵢ divide
terms of an arithmetic progression whose initial term and common difference
are coprime. The result is stated in a stronger form for arbitrary integer
indices and arbitrary divisors of those terms. The other assertions of the
lemma are not included.
-/
namespace OMA.S_arxiv_2611_33008

theorem main : ∀ n d i j a b : ℤ, IsCoprime n d →
    a ∣ n+i*d → b ∣ n+j*d → (Int.gcd a b : ℤ) ∣ j-i := by
  sorry
end OMA.S_arxiv_2611_33008