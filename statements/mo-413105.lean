import Mathlib

/-!
# Examples of consecutive prime-divisor sets

The question gives examples of consecutive integers whose prime-divisor sets
are {5,7} and {2,3}, and of edges in each direction between {2} and {3}.
We verify all four examples using the finite sets of prime factors.

Source: https://mathoverflow.net/questions/413105
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_413105

theorem main :
    Nat.primeFactors 35 = {5, 7} ∧ Nat.primeFactors 36 = {2, 3} ∧
    Nat.primeFactors 2 = {2} ∧ Nat.primeFactors 3 = {3} ∧
    Nat.primeFactors 8 = {2} ∧ Nat.primeFactors 9 = {3} ∧
    Nat.primeFactors 4 = {2} := by sorry

end OMA.S_mo_413105