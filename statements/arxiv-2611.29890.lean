import Mathlib

/-!
# Every preference list parks under the Monopoly scheme
Alexander Clifton, Pamela E. Harris and Maryam Khaqan, Proposition 1.1,
shows that every list of n valid preferences parks all n cars under the
Monopoly rule, and that there are n^n such lists. Here the occupied spots
are modeled by a finite set; the update parks at the preferred spot if
free, otherwise at the first free spot. The no-free-spot branch leaves the
set unchanged, but is unreachable while fewer than n cars have parked.

Source: https://arxiv.org/abs/2611.29890, Proposition 1.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_29890

noncomputable def step {n : ℕ} (used : Finset (Fin n)) (p : Fin n) : Finset (Fin n) :=
  if p ∉ used then insert p used
  else if h : (Finset.univ \ used).Nonempty then insert ((Finset.univ \ used).min' h) used
  else used

noncomputable def run {n : ℕ} : List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], used => used
  | p::ps, used => run ps (step used p)

theorem main : ∀ (n : ℕ) (prefs : List (Fin n)), prefs.length = n →
    run prefs ∅ = Finset.univ ∧ Fintype.card (Fin n → Fin n) = n^n := by sorry

end OMA.S_arxiv_2611_29890