import Mathlib

/-!
# Additive character sums over nonzero elements of a finite field

Source: https://arxiv.org/abs/2611.15026, Lemma 2.1.
Author: Tung T. Nguyen.

The standard complex additive character of the prime field is applied
to the trace of each product. The sum over nonzero scalars is q − 1
at zero and −1 at every nonzero argument.
-/

namespace OMA.S_arxiv_2611_15026

noncomputable def traceCharacter (p : ℕ) [Fact p.Prime] [NeZero p]
    (F : Type) [Field F] [Algebra (ZMod p) F] (u : F) : AddChar F ℂ where
  toFun a := ZMod.stdAddChar (Algebra.trace (ZMod p) F (a * u))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [add_mul, map_add, AddChar.map_add_eq_mul]

theorem main : ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (u : F),
    (∑ a ∈ ({0} : Finset F)ᶜ, traceCharacter p F u a) =
      if u = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  sorry

end OMA.S_arxiv_2611_15026