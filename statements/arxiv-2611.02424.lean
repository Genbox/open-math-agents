import Mathlib

/-!
# Fitch Cheney's card trick works for decks of up to 124 cards

Source: https://arxiv.org/abs/2611.02424 (Around the Clock. New Twists on Fitch Cheney's
Five-Card Trick), the classical bound that a deck of 124 cards is the largest for which the
five-card trick (Fitch Cheney, Berlekamp's arithmetic method) works.

The spectator picks 5 distinct cards out of a deck of `N` cards. The assistant hides one of them
and displays the other four in a chosen order; the magician sees only the ordered display and must
name the hidden card.

Formalization: a deck is `Fin N`. A hand is a 5-element subset of `Fin N` (subtype). A strategy
is an encoder `enc` (hand to ordered 4-tuple of distinct cards of the hand) together with a
decoder `dec` (display to a card) such that for every hand `dec (enc S)` is a card of `S` that is
not displayed, i.e. it is the hidden card. We prove existence for every `N <= 124`
(the paper's optimality claim for 125 and above is NOT covered; neither are the swap-correcting
variants of the paper).
-/

namespace OMA.S_arxiv_2611_02424

theorem main : ∀ N : ℕ, N ≤ 124 →
    ∃ (enc : {S : Finset (Fin N) // S.card = 5} → Fin 4 → Fin N)
      (dec : (Fin 4 → Fin N) → Fin N),
      ∀ S : {S : Finset (Fin N) // S.card = 5},
        Function.Injective (enc S) ∧ (∀ i, enc S i ∈ S.1) ∧
        dec (enc S) ∈ S.1 ∧ ∀ i, dec (enc S) ≠ enc S i := by
  sorry

end OMA.S_arxiv_2611_02424
