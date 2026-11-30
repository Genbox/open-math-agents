import Mathlib

/-!
# A small sumset of smooth numbers

For k = 2 and n = 10, the positive 2-smooth numbers below n are
1, 2, 4, and 8. Exactly eight numbers in {1,...,10} are sums of two
of them. This is a finite instance of the question, not an asymptotic
formula. Mathlib's `smoothNumbers 3` uses a strict bound on prime factors.

Source: https://mathoverflow.net/questions/359597
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_359597

def terms : Finset ℕ := (Finset.range 10).filter (· ∈ Nat.smoothNumbers 3)

def sums : Finset ℕ := ((terms ×ˢ terms).image (fun p => p.1 + p.2)) ∩ Finset.range 11

theorem main : ∀ _ : Unit, terms = {1, 2, 4, 8} ∧ sums.card = 8 := by sorry

end OMA.S_mo_359597