import Mathlib

/-!
# A diagonal quotient for Weyl groups of types C and D

Source: https://arxiv.org/abs/2611.29110, Lemma 2.5(b).
Author: Isabelle Steinmann.

Type C is modeled by signed permutations, and type D by the subgroup
with an even number of sign changes. The diagonal identifies the
nonidentity element of the cyclic group of order two with simultaneous
negation of every coordinate.
-/

namespace OMA.S_arxiv_2611_29110

abbrev C₂ := Multiplicative (ZMod 2)

def neg : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

abbrev Signs (n : ℕ) := Multiplicative (Fin n → ZMod 2)

def permuteSigns (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Signs n) where
  toFun p :=
    { toFun := fun a => Multiplicative.ofAdd (fun i => a.toAdd (p.symm i))
      invFun := fun a => Multiplicative.ofAdd (fun i => a.toAdd (p i))
      left_inv := by intro a; apply Multiplicative.toAdd.injective; funext i; simp
      right_inv := by intro a; apply Multiplicative.toAdd.injective; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by apply MulEquiv.ext; intro a; rfl
  map_mul' := by intro p q; apply MulEquiv.ext; intro a; rfl

abbrev WeylC (n : ℕ) := Signs n ⋊[permuteSigns n] Equiv.Perm (Fin n)

def signParity (n : ℕ) : WeylC n →* C₂ where
  toFun w := Multiplicative.ofAdd (∑ i : Fin n, w.left.toAdd i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change (∑ _ : Fin n, (0 : ZMod 2)) = 0
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (∑ i : Fin n, (x.left.toAdd i + y.left.toAdd (x.right.symm i))) =
      (∑ i : Fin n, x.left.toAdd i) + (∑ i : Fin n, y.left.toAdd i)
    rw [Finset.sum_add_distrib, Equiv.sum_comp]

abbrev WeylD (n : ℕ) := (signParity n).ker

def allNegC (n : ℕ) : WeylC n :=
  ⟨Multiplicative.ofAdd (fun _ => 1), 1⟩

def allNegD (n : ℕ) (h : Even n) : WeylD n :=
  ⟨allNegC n, by
    change Multiplicative.ofAdd (∑ _ : Fin n, (1 : ZMod 2)) =
      Multiplicative.ofAdd (0 : ZMod 2)
    congr 1
    simpa using h.natCast_zmod_two⟩

def diagonal {W : Type} [Group W] (z : W) : Subgroup (C₂ × W) :=
  Subgroup.normalClosure { (neg, z) }

instance diagonalNormal {W : Type} [Group W] (z : W) : (diagonal z).Normal := by
  unfold diagonal
  infer_instance

theorem main : ∀ n : ℕ, 3 ≤ n →
    Nonempty (((C₂ × WeylC n) ⧸ diagonal (allNegC n)) ≃* WeylC n) ∧
    ∀ h : Even n, Nonempty (((C₂ × WeylD n) ⧸ diagonal (allNegD n h)) ≃* WeylD n) := by
  sorry

end OMA.S_arxiv_2611_29110