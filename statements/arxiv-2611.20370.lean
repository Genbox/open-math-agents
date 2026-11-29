import Mathlib

/-!
# Subequivalence and equivalent idempotents
Feroz Siddique, Lemma 1.4: replacing either idempotent by an equivalent
idempotent preserves subequivalence. Corner membership is written as its
left and right identity equations, and subequivalence uses its equivalent
one-sided block-inverse characterization (Definition 1.3).
Source: https://arxiv.org/abs/2611.20370, Lemma 1.4
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2611_20370

def corner {R : Type*} [Ring R] (e f x : R) : Prop := e*x=x ∧ x*f=x

def subeqv {R : Type*} [Ring R] (e f : R) : Prop :=
  ∃ x y, corner e f x ∧ corner f e y ∧ x*y=e

def eqv {R : Type*} [Ring R] (e f : R) : Prop :=
  ∃ x y, corner e f x ∧ corner f e y ∧ x*y=e ∧ y*x=f

theorem main : ∀ (R : Type*) [Ring R] (e f g : R),
    e*e=e → f*f=f → g*g=g →
    (subeqv e f → eqv f g → subeqv e g) ∧
    (eqv g e → subeqv e f → subeqv g f) := by sorry
end OMA.S_arxiv_2611_20370