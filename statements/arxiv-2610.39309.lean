import Mathlib

/-!
# Additive non-atoms remain non-atoms under nonzero multiplication
Timothy Chen, Felix Gotti, and Alan Yao, Additive factorizations in finitely
generated semidomains, Lemma 4.1(3). A monomial multiple of a non-atomic
monomial cannot be an additive atom. We prove the stronger statement for
all nonzero elements of any subsemiring of an integral domain: multiplying
by a nonzero element preserves an additive decomposition into nonzero terms.

Source: https://arxiv.org/abs/2610.39309, Lemma 4.1(3)
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_39309

def atom {R : Type*} [CommRing R] (S : Subsemiring R) (x : R) : Prop :=
  x ≠ 0 ∧ ∀ u v : R, u ∈ S → v ∈ S → x = u+v → u=0 ∨ v=0

theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] (S : Subsemiring R)
    (b c : R), b ∈ S → c ∈ S → b ≠ 0 → c ≠ 0 → ¬ atom S b → ¬ atom S (b*c) := by sorry

end OMA.S_arxiv_2610_39309