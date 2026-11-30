import Mathlib

/-!
# Monotonicity of dead elements in finite ideals

Source: https://arxiv.org/abs/2611.37094, Lemma 2.2(a).
Author: Jobst Heitzig.

An element is dead at rank r if it belongs to every lower set of
cardinality r. The dead elements form a lower set and remain dead at
the next rank. The ambient partial order need not be finite.
-/

namespace OMA.S_arxiv_2611_37094

def lower {P : Type*} [PartialOrder P] (I : Finset P) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ≤ x → y ∈ I

def dead {P : Type*} [PartialOrder P] (r : ℕ) (x : P) : Prop :=
  ∀ I : Finset P, lower I → I.card = r → x ∈ I

theorem main : ∀ {P : Type*} [PartialOrder P] [DecidableEq P] (r : ℕ),
    (∀ x y : P, dead r x → y ≤ x → dead r y) ∧
    (∀ x : P, dead r x → dead (r + 1) x) := by
  sorry

end OMA.S_arxiv_2611_37094