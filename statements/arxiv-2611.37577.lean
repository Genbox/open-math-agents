import Mathlib

/-!
# Minimum conversion sets of f-reversible processes on paths

Source: https://arxiv.org/abs/2611.37577, Theorem 1 (Volker Turau, 2026).

On the path `P_n` with nodes `0, …, n-1` and a threshold function `f` with values in `{1, 2}`
(the paper's standing assumption), an `f`-reversible process is synchronous: a node flips its
label exactly when at least `f v` of its neighbours carry a different label. A set `S` of nodes is
a conversion set if the configuration with label `1` exactly on `S` reaches the all-`1`
configuration after finitely many rounds. Theorem 1 says that every conversion set has at least
`⌈n/2⌉` elements, whatever `f` is.

`main` formalizes Theorem 1 for every path with at most `4` nodes and every threshold function
`f : Fin n → ℕ` with values in `{1, 2}`, quantifying over all seed sets `S`. The general `n`
statement of the paper is NOT covered.
-/

namespace OMA.S_arxiv_2611_37577

/-- Number of neighbours of `v` on the path `P_n` (nodes `Fin n`, `u ~ v` iff the indices differ
by one) whose label differs from the label of `v`. -/
def disagree {n : ℕ} (c : Fin n → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∧ c u ≠ c v).card

/-- One synchronous round of the `f`-reversible process: `v` flips iff at least `f v` neighbours
disagree with it. -/
def step {n : ℕ} (f : Fin n → ℕ) (c : Fin n → Bool) : Fin n → Bool :=
  fun v => if f v ≤ disagree c v then !c v else c v

/-- `S` is a conversion set for `f`: the process started from the labelling that is `1` exactly on
`S` reaches the all-`1` configuration. -/
def IsConversionSet {n : ℕ} (f : Fin n → ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ t : ℕ, (step f)^[t] (fun v => decide (v ∈ S)) = fun _ => true

/-- Theorem 1 (lower bound `⌈n/2⌉` on conversion sets of paths), checked for all `n ≤ 4`. -/
theorem main :
    ∀ n : ℕ, n ≤ 4 → ∀ f : Fin n → ℕ, (∀ v, f v = 1 ∨ f v = 2) →
      ∀ S : Finset (Fin n), IsConversionSet f S → (n + 1) / 2 ≤ S.card := by
  sorry

end OMA.S_arxiv_2611_37577
