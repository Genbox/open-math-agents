import Mathlib

/-!
# Products of signed translations
Source: https://arxiv.org/abs/2611.32557, Lemma 3.1(i)
Author: Aryeh Lev Zabokritskiy (Yohananov)
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The product formula for signed translations in Lemma 3.1(i) is stated
pointwise for functions on the finite vector space over the field of two
elements. The remaining trace and commutation statements are not included.
-/

namespace OMA.S_arxiv_2611_32557

def sign (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

def W {n : ℕ} (a : Fin n → ZMod 2)
    (β : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (f : (Fin n → ZMod 2) → ℚ) (x : Fin n → ZMod 2) : ℚ :=
  sign (β x) * f (x + a)

theorem main :
  ∀ (n : ℕ) (a c : Fin n → ZMod 2)
    (β γ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (f : (Fin n → ZMod 2) → ℚ) (x : Fin n → ZMod 2),
    W a β (W c γ f) x = sign (γ a) * W (a+c) (β+γ) f x := by
  sorry

end OMA.S_arxiv_2611_32557