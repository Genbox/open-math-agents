import Mathlib

/-!
# Prime factorisation of stable-matching instances: uniqueness, simultaneous products, and an exact census

Source: https://arxiv.org/abs/2610.05617, Theorem 2.
Author: Yoshiteru Ishida.

Two distinct active proposers commute: executing their next proposals in either order gives the same proposal counts and receiver holdings. Each held proposer is recorded with its priority; receivers keep their lexicographic maximum. Priority zero represents an empty holding, and a proposal has positive priority. The statement proves the transition identity for all states, hence in particular for reachable states with two active proposers.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_05617

noncomputable def step {P R : Type} [DecidableEq P] [DecidableEq R] [LinearOrder P]
    (target : P → ℕ → R) (priority : R → P → ℕ)
    (q : P → ℕ) (held : R → (ℕ ×ₗ P)) (p : P) :
    (P → ℕ) × (R → (ℕ ×ₗ P)) :=
  let r := target p (q p)
  (Function.update q p (q p + 1),
   Function.update held r (max (held r) (toLex (priority r p + 1, p))))

theorem main : ∀ (P R : Type) [DecidableEq P] [DecidableEq R] [LinearOrder P]
    (target : P → ℕ → R) (priority : R → P → ℕ)
    (q : P → ℕ) (held : R → (ℕ ×ₗ P)) (p p' : P), p ≠ p' →
    (let s := step target priority q held p; step target priority s.1 s.2 p') =
    (let s := step target priority q held p'; step target priority s.1 s.2 p) := by
  sorry

end OMA.S_arxiv_2610_05617