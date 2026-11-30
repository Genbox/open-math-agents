import Mathlib

/-!
# Adjacent grid cells have distance at most √5
For the random-grid graph question, any two samples from horizontally
adjacent closed unit squares are at squared Euclidean distance at most 5.
The bound is sharp; thus radius √5 guarantees every horizontal and vertical
nearest-neighbour grid edge. This is the geometric edge bound, not a
formalization of graph connectivity or its probability.
Source: https://mathoverflow.net/questions/173347
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_173347

theorem main :
    (∀ x y x' y' : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      1 ≤ x' → x' ≤ 2 → 0 ≤ y' → y' ≤ 1 →
      (x-x')^2 + (y-y')^2 ≤ 5) ∧
    (∃ x y x' y' : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      1 ≤ x' ∧ x' ≤ 2 ∧ 0 ≤ y' ∧ y' ≤ 1 ∧
      (x-x')^2 + (y-y')^2 = 5) := by sorry
end OMA.S_mo_173347