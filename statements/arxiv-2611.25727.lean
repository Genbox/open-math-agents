import Mathlib

/-!
# Affine translates of the norm-one character

Source: https://arxiv.org/abs/2611.25727v1, Lemma 3.1, by Bart De Bruyn,
Sergey Goryainov, Yilin Xie, Weihao Yan and Ferdinando Zullo.

The character of the norm-one subgroup is extended by zero to the
field. Translating this extension by one gives the function used
in the affine change of variables.
-/

namespace OMA.S_arxiv_2611_25727

def normOne (F : Type) [Field F] (q : ℕ) : Subgroup Fˣ where
  carrier := {u | u ^ (q + 1) = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro u v hu hv
    change (u * v) ^ (q + 1) = 1
    change u ^ (q + 1) = 1 at hu
    change v ^ (q + 1) = 1 at hv
    rw [mul_pow, hu, hv, one_mul]
  inv_mem' := by
    intro u hu
    change u⁻¹ ^ (q + 1) = 1
    change u ^ (q + 1) = 1 at hu
    rw [inv_pow, hu, inv_one]

def fieldValue {F : Type} [Field F] {q : ℕ} (u : normOne F q) : F := u.val.val

noncomputable def extended {F : Type} [Field F] {q : ℕ}
    (χ : normOne F q →* ℂ) (y : F) : ℂ := by
  classical
  exact if h : ∃ u : normOne F q, fieldValue u = y then χ h.choose else 0

noncomputable def shifted {F : Type} [Field F] {q : ℕ}
    (χ : normOne F q →* ℂ) (t : F) : ℂ :=
  extended χ (1 + t)

theorem main : ∀ (F : Type) [Field F] (q : ℕ) (χ : normOne F q →* ℂ)
    (a : Fˣ) (b : normOne F q) (x : Fˣ),
    (a : F) ^ q = (a : F) →
      extended χ ((a : F) * (x : F) + fieldValue b) =
        χ b * shifted χ ((x : F) / (fieldValue b / (a : F))) := by
  sorry

end OMA.S_arxiv_2611_25727