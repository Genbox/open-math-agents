import Mathlib

/-!
# Properties of a "box": a 3-colored magma with prescribed colors of products
Question: let `f : X → {1, 2, 3}` be surjective and `* : X² → X` with
`f(x) ≠ f(y) ⟹ f(x) ≠ f(xy) ≠ f(y)` and `f(x) = f(y) ⟹ f(x) = f(xy)`. The question asserts that
`*` is not associative, that `x(yy) = (xy)y` and `(yy)x = y(yx)` fail for some `x, y`, and that
there is no absorbing or neutral element, and asks what other properties such a system has.

Formalized here: these stated facts for every box (colors are `Fin 3`): `*` is not associative;
some `x, y` have `x(yy) ≠ (xy)y`; some `x, y` have `(yy)x ≠ y(yx)`; there is no left-neutral
element, no right-neutral element, no left-absorbing element and no right-absorbing element.
(The "other properties" part of the question is not formalized.)

Source: https://mathoverflow.net/questions/397839
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_397839

theorem main : ∀ (X : Type) (f : X → Fin 3) (m : X → X → X), Function.Surjective f →
    (∀ x y, f x ≠ f y → f x ≠ f (m x y) ∧ f (m x y) ≠ f y) →
    (∀ x y, f x = f y → f x = f (m x y)) →
    (¬ ∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∃ x y, m x (m y y) ≠ m (m x y) y) ∧
    (∃ x y, m (m y y) x ≠ m y (m y x)) ∧
    (¬ ∃ e, ∀ y, m e y = y) ∧ (¬ ∃ e, ∀ y, m y e = y) ∧
    (¬ ∃ a, ∀ y, m a y = a) ∧ (¬ ∃ a, ∀ y, m y a = a) := by sorry

end OMA.S_mo_397839
