import Mathlib

/-!
# Counts and depth of linear lambda terms

Source: https://arxiv.org/abs/2611.31323, Proposition 2.3.
Olivier Bodini relates applications, abstractions, free variables, and leaves
of linear lambda terms and bounds the depth of leaves in a closed term.
This formalizes the counting identities and the upper bound; the proposition's
separate claim that the bound is attained is not included. Anonymous free
occurrences are counted, and each abstraction consumes one such occurrence.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_31323

inductive Term where
  | var : Term
  | app : Term → Term → Term
  | abs : Term → Term

def apps : Term → ℕ
  | .var => 0
  | .app x y => apps x + apps y + 1
  | .abs x => apps x

def abstractions : Term → ℕ
  | .var => 0
  | .app x y => abstractions x + abstractions y
  | .abs x => abstractions x + 1

def leaves : Term → ℕ
  | .var => 1
  | .app x y => leaves x + leaves y
  | .abs x => leaves x

def size : Term → ℕ
  | .var => 1
  | .app x y => size x + size y + 1
  | .abs x => size x + 1

def free : Term → ℕ
  | .var => 1
  | .app x y => free x + free y
  | .abs x => free x - 1

def valid : Term → Prop
  | .var => True
  | .app x y => valid x ∧ valid y
  | .abs x => valid x ∧ 0 < free x

def depth : Term → ℕ
  | .var => 0
  | .app x y => max (depth x) (depth y) + 1
  | .abs x => depth x + 1

theorem main : ∀ t : Term, valid t →
    leaves t = apps t + 1 ∧ size t = 2 * apps t + 1 + abstractions t ∧
    free t + abstractions t = leaves t ∧
    (free t = 0 → size t = 3 * apps t + 2 ∧
      3 * leaves t = size t + 1 ∧ 3 * depth t ≤ 2 * size t - 1) := by
  sorry

end OMA.S_arxiv_2611_31323